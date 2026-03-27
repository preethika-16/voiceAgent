"""
╔══════════════════════════════════════════════════════════════╗
║   FACULTY + STUDENT MOCK INTERVIEW VOICE AGENT  v14.0        ║
║                                                              ║
║   KEY FEATURES:                                              ║
║   ✅ Faculty availability already in DB (pre-loaded)         ║
║   ✅ Overlapping intervals auto-merged before saving         ║
║   ✅ Merged capacity = sum of all overlapping slot caps      ║
║   ✅ Student time-slot matching with real capacity checks    ║
║   ✅ Per-sub-slot booking (e.g. 2:00, 2:45 within 2–4 PM)   ║
║   ✅ No double-booking / integrity enforced at DB level       ║
║   ✅ Atomic slot reservation with row-level locking          ║
║   ✅ Graceful re-offer when all sub-slots are full           ║
║   ✅ Post-booking faculty↔student roster summary             ║
║   ✅ Live remaining capacity always shown on UI (v14.1 fix)  ║
╚══════════════════════════════════════════════════════════════╝
"""

import contextlib
import json
import math
import os
import queue
import random
import re
import smtplib
import sqlite3
import threading
import time
import xml.sax.saxutils as _saxutils
from datetime import datetime, timedelta
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText

import requests
from dotenv import load_dotenv
from flask import Flask, Response, jsonify, render_template, request, stream_with_context
from twilio.rest import Client
from twilio.twiml.voice_response import VoiceResponse
import io
import pandas as pd

load_dotenv()
app = Flask(__name__)

# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# CONFIG
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
TWILIO_SID   = os.getenv("TWILIO_ACCOUNT_SID",  "").strip()
TWILIO_TOKEN = os.getenv("TWILIO_AUTH_TOKEN",   "").strip()
TWILIO_PHONE = os.getenv("TWILIO_PHONE_NUMBER", "").strip()
NGROK_URL    = os.getenv("NGROK_URL",           "").strip().rstrip("/")
GEMINI_KEY   = os.getenv("GEMINI_API_KEY",      "").strip()
GMAIL_USER   = os.getenv("GMAIL_USER",          "").strip()
GMAIL_PASS   = os.getenv("GMAIL_APP_PASS",      "").strip()

VOICE               = "Polly.Joanna"
MAX_SIL_RETRY       = 3
AGENT_MAX_SLEEP     = 60
CONCURRENT_CALLS    = 1
MORNING_CALL_HOUR   = 9
LOCK_BUFFER         = 45
HANGUP_RETRY_DELAY  = 300
MAX_HANGUPS_TODAY   = 2
CALLBACK_MISS_DELAY = 600

GEMINI_MODELS      = ["gemini-1.5-flash", "gemini-2.0-flash", "gemini-2.0-flash-lite"]
GEMINI_MIN_GAP     = 3.0
GEMINI_SKIP_SHORT  = 60
GEMINI_429_BACKOFF = 5.0
GEMINI_MAX_WAIT    = 5.0
DEEPGRAM_MODEL     = ""

print("\n" + "=" * 60)
for k, v in {
    "TWILIO_ACCOUNT_SID": TWILIO_SID, "TWILIO_AUTH_TOKEN": TWILIO_TOKEN,
    "TWILIO_PHONE_NUMBER": TWILIO_PHONE, "NGROK_URL": NGROK_URL,
    "GEMINI_API_KEY": GEMINI_KEY, "GMAIL_USER": GMAIL_USER, "GMAIL_APP_PASS": GMAIL_PASS,
}.items():
    print(f"  {'✅' if v else '❌'} {k}" + ("" if v else "  ← missing from .env"))
print("=" * 60 + "\n")

_twilio             = Client(TWILIO_SID, TWILIO_TOKEN) if (TWILIO_SID and TWILIO_TOKEN) else None
_gemini_last_call   = 0.0
_gemini_working_model: str = ""
_gemini_q           = queue.Queue()
_log_q              = queue.Queue()
_agent_wake         = threading.Event()
_agent_lock         = threading.Lock()
_agent_running      = False
_stop_lock          = threading.Lock()
_stop_calling       = False
_call_sem           = threading.Semaphore(CONCURRENT_CALLS)
_call_sem_lock      = threading.Lock()   # guards _call_sem replacement
_call_sem_value     = CONCURRENT_CALLS   # tracks current semaphore capacity
_log_buf: list      = []
_log_buf_lock       = threading.Lock()
_recall_fired_lock  = threading.Lock()
_recall_fired_day   = 0
_db_rw_lock         = threading.RLock()

# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# STATUS CONSTANTS
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
TERMINAL     = frozenset({"confirmed", "declined"})
LIVE         = frozenset({"calling", "confirming"})
SKIP         = TERMINAL | LIVE | {"not_free_today_ack", "callback_ack", "not_lifted"}

STU_TERMINAL = frozenset({"assigned", "declined"})
STU_LIVE     = frozenset({"calling", "confirming"})
STU_SKIP     = STU_TERMINAL | STU_LIVE | {"callback_ack", "not_free_today_ack"}

SEED_FACULTY = [
    {"name": "Shaik Sumiya", "phone": "+919346151515", "department": "IT", "email": "shaikchandani1107@gmail.com"},
]
SEED_STUDENTS = [
    {"name": "V Preethika", "phone": "+917396857444", "email": "preethikavema@gmail.com", "department": "CSE"},
    {"name": "Shaik Sumiya", "phone": "+919346151515", "email": "shaikchandani1107@gmail.com", "department": "IT"},
]

# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# DATABASE
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
DB_PATH = "interviews.db"


def _open_db() -> sqlite3.Connection:
    con = sqlite3.connect(DB_PATH, check_same_thread=False)
    con.row_factory = sqlite3.Row
    con.execute("PRAGMA journal_mode=WAL")
    con.execute("PRAGMA busy_timeout=5000")
    con.execute("PRAGMA synchronous=NORMAL")
    return con


def get_db():
    return contextlib.closing(_open_db())


def _safe_query(fn, retries: int = 5, delay: float = 0.25):
    last_err = None
    for attempt in range(retries):
        try:
            with get_db() as con:
                return fn(con)
        except sqlite3.OperationalError as e:
            last_err = e
            time.sleep(delay * (attempt + 1))
    raise last_err


def _log_flusher():
    while True:
        time.sleep(2)
        with _log_buf_lock:
            if not _log_buf:
                continue
            batch, _log_buf[:] = _log_buf[:], []
        try:
            with _open_db() as con:
                con.executemany(
                    "INSERT INTO agent_log (ts,level,message) VALUES (?,?,?)", batch)
        except Exception:
            pass


threading.Thread(target=_log_flusher, daemon=True, name="LogFlusher").start()


def emit(msg: str, level: str = "info"):
    ts = datetime.now().strftime("%H:%M:%S")
    line = f"[{ts}] {msg}"
    print(line)
    _log_q.put({"level": level, "msg": line})
    with _log_buf_lock:
        _log_buf.append((datetime.now().isoformat(), level, msg))


def init_db():
    with _open_db() as con:
        con.executescript("""
        CREATE TABLE IF NOT EXISTS faculty (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL, phone TEXT NOT NULL UNIQUE,
            department TEXT, added_at TEXT
        );
        CREATE TABLE IF NOT EXISTS slots (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            faculty_id INTEGER REFERENCES faculty(id),
            status TEXT DEFAULT 'pending',
            booked_time TEXT,
            callback_time TEXT,
            booked_at TEXT,
            raw_speech TEXT,
            silence_count INTEGER DEFAULT 0,
            next_retry_at TEXT,
            retry_locked_until TEXT,
            call_sid TEXT,
            updated_at TEXT,
            drive_day INTEGER DEFAULT 1,
            hangup_count INTEGER DEFAULT 0,
            callback_attempt INTEGER DEFAULT 0,
            is_urgent_recall INTEGER DEFAULT 0
        );
        CREATE TABLE IF NOT EXISTS faculty_intervals (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            faculty_id INTEGER REFERENCES faculty(id),
            drive_day INTEGER DEFAULT 1,
            start_time TEXT NOT NULL,
            end_time TEXT NOT NULL,
            capacity INTEGER DEFAULT 1,
            remaining INTEGER DEFAULT 1,
            created_at TEXT
        );
        -- Sub-slots: each bookable unit within a faculty interval
        -- e.g. faculty 2-5pm merged, 45min sessions → sub-slots at 14:00, 14:45, 15:30, 16:15
        CREATE TABLE IF NOT EXISTS interview_sub_slots (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            interval_id INTEGER REFERENCES faculty_intervals(id),
            faculty_id INTEGER REFERENCES faculty(id),
            drive_day INTEGER DEFAULT 1,
            start_time TEXT NOT NULL,   -- HH:MM
            end_time TEXT NOT NULL,     -- HH:MM
            is_booked INTEGER DEFAULT 0,
            student_slot_id INTEGER,    -- which student_slot owns this
            created_at TEXT,
            updated_at TEXT
        );
        CREATE TABLE IF NOT EXISTS students (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL,
            phone TEXT NOT NULL UNIQUE,
            email TEXT,
            department TEXT,
            added_at TEXT
        );
        CREATE TABLE IF NOT EXISTS student_slots (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            student_id INTEGER REFERENCES students(id),
            status TEXT DEFAULT 'pending',
            assigned_faculty_id INTEGER REFERENCES faculty(id),
            assigned_interval_id INTEGER REFERENCES faculty_intervals(id),
            assigned_sub_slot_id INTEGER REFERENCES interview_sub_slots(id),
            assigned_time TEXT,
            booked_at TEXT,
            raw_speech TEXT,
            silence_count INTEGER DEFAULT 0,
            next_retry_at TEXT,
            retry_locked_until TEXT,
            call_sid TEXT,
            updated_at TEXT,
            drive_day INTEGER DEFAULT 1,
            hangup_count INTEGER DEFAULT 0,
            callback_attempt INTEGER DEFAULT 0,
            preferred_time TEXT
        );
        CREATE TABLE IF NOT EXISTS conversations (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            slot_id INTEGER,
            slot_type TEXT DEFAULT 'faculty',
            role TEXT, content TEXT, ts TEXT
        );
        CREATE TABLE IF NOT EXISTS campaign_info (key TEXT PRIMARY KEY, value TEXT);
        CREATE TABLE IF NOT EXISTS agent_log (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            ts TEXT, level TEXT, message TEXT
        );
        """)

        # Safe column additions (idempotent)
        _add_cols = [
            ("slots", "booked_at", "TEXT"),
            ("slots", "callback_time", "TEXT"),
            ("slots", "raw_speech", "TEXT"),
            ("faculty", "email", "TEXT"),
            ("slots", "silence_count", "INTEGER DEFAULT 0"),
            ("slots", "next_retry_at", "TEXT"),
            ("slots", "retry_locked_until", "TEXT"),
            ("slots", "drive_day", "INTEGER DEFAULT 1"),
            ("slots", "hangup_count", "INTEGER DEFAULT 0"),
            ("slots", "callback_attempt", "INTEGER DEFAULT 0"),
            ("slots", "is_urgent_recall", "INTEGER DEFAULT 0"),
            ("faculty", "department", "TEXT"),
            ("faculty", "added_at", "TEXT"),
            ("conversations", "slot_type", "TEXT DEFAULT 'faculty'"),
            ("student_slots", "assigned_sub_slot_id", "INTEGER"),
            ("student_slots", "preferred_time", "TEXT"),
            ("faculty_intervals", "remaining", "INTEGER DEFAULT 1"),
            ("interview_sub_slots", "interval_id",      "INTEGER"),
            ("interview_sub_slots", "faculty_id",        "INTEGER"),
            ("interview_sub_slots", "drive_day",         "INTEGER DEFAULT 1"),
            ("interview_sub_slots", "start_time",        "TEXT"),
            ("interview_sub_slots", "end_time",          "TEXT"),
            ("interview_sub_slots", "is_booked",         "INTEGER DEFAULT 0"),
            ("interview_sub_slots", "student_slot_id",   "INTEGER"),
            ("interview_sub_slots", "created_at",        "TEXT"),
            ("interview_sub_slots", "updated_at",        "TEXT"),
            ("slots", "wrong_person_count", "INTEGER DEFAULT 0"),
            ("student_slots", "wrong_person_count", "INTEGER DEFAULT 0")
        ]
        for tbl, col, typedef in _add_cols:
            try:
                con.execute(f"ALTER TABLE {tbl} ADD COLUMN {col} {typedef}")
            except Exception:
                pass

        try:
            con.execute(
                "CREATE UNIQUE INDEX IF NOT EXISTS uq_fi_faculty_day_start "
                "ON faculty_intervals(faculty_id, drive_day, start_time)")
        except Exception:
            pass

        defaults = {
            "college_name":              "our college",
            "purpose":                   "These mock interviews help final year students prepare "
                                         "for campus placement drives by simulating real conditions.",
            "duration":                  "Each session is approximately 45 minutes.",
            "num_days":                  "2",
            "start_time":                "9 AM",
            "end_time":                  "5 PM",
            "num_students":              "Approximately 10 to 15 students per panelist.",
            "num_students_per_panelist": "10",
            "session_duration_minutes":  "45",
            "department":                "Students are from the Computer Science and Engineering department.",
            "panelist_role":             "You will play the role of an interviewer.",
            "contact_person":            "our placement coordinator",
            "extra_note":                "Your participation will make a real difference to the students.",
            "drive_start_date":          datetime.now().strftime("%Y-%m-%d"),
            "drive_status":              "active",
        }
        for k, v in defaults.items():
            con.execute("INSERT OR IGNORE INTO campaign_info (key,value) VALUES (?,?)", (k, v))

        if con.execute("SELECT COUNT(*) FROM faculty").fetchone()[0] == 0:
            for f in SEED_FACULTY:
                try:
                    con.execute(
                        "INSERT INTO faculty (name, phone, department, email, added_at) "
                        "VALUES (?,?,?,?,?)",
                        (f["name"], f["phone"], f.get("department", ""),
                         f.get("email", ""), datetime.now().isoformat()))

                    fid = con.execute(
                        "SELECT id FROM faculty WHERE phone=?", (f["phone"],)).fetchone()[0]

                    con.execute(
                        "INSERT OR IGNORE INTO slots (faculty_id,status,drive_day) VALUES (?,?,?)",
                        (fid, "pending", 1))
                except Exception as e:
                    print(f"[Seed Faculty] {f['name']}: {e}")

        if con.execute("SELECT COUNT(*) FROM students").fetchone()[0] == 0:
            for s in SEED_STUDENTS:
                try:
                    con.execute(
                        "INSERT INTO students (name,phone,email,department,added_at) VALUES (?,?,?,?,?)",
                        (s["name"], s["phone"], s.get("email", ""), s["department"],
                         datetime.now().isoformat()))
                    sid = con.execute(
                        "SELECT id FROM students WHERE phone=?", (s["phone"],)).fetchone()[0]
                    con.execute(
                        "INSERT OR IGNORE INTO student_slots (student_id,status,drive_day) VALUES (?,?,?)",
                        (sid, "pending", 1))
                except Exception as e:
                    print(f"[Seed Student] {s['name']}: {e}")


init_db()


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# DB HELPERS
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def _do_update(table: str, slot_id: int, kw: dict):
    kw["updated_at"] = datetime.now().isoformat()
    sets = ", ".join(f"{k}=?" for k in kw)
    for attempt in range(5):
        try:
            with _open_db() as con:
                con.execute(f"UPDATE {table} SET {sets} WHERE id=?", [*kw.values(), slot_id])
            return
        except sqlite3.OperationalError as e:
            emit(f"_do_update({table}) retry {attempt+1}: {e}", "warn")
            time.sleep(0.2 * (attempt + 1))


def update_slot(slot_id: int, **kw):
    _do_update("slots", slot_id, kw)


def update_student_slot(slot_id: int, **kw):
    _do_update("student_slots", slot_id, kw)


def get_slot(slot_id):
    try:
        row = _safe_query(lambda con: con.execute(
            "SELECT s.*, f.name, f.phone, f.department "
            "FROM slots s JOIN faculty f ON s.faculty_id=f.id WHERE s.id=?",
            (slot_id,)).fetchone())
        return dict(row) if row else None
    except sqlite3.OperationalError:
        return None


def get_student_slot(slot_id):
    try:
        row = _safe_query(lambda con: con.execute(
            "SELECT ss.*, st.name, st.phone, st.email, st.department "
            "FROM student_slots ss JOIN students st ON ss.student_id=st.id WHERE ss.id=?",
            (slot_id,)).fetchone())
        return dict(row) if row else None
    except sqlite3.OperationalError:
        return None


def get_campaign_info() -> dict:
    try:
        rows = _safe_query(lambda con: con.execute(
            "SELECT key,value FROM campaign_info").fetchall())
        return {r["key"]: r["value"] for r in rows}
    except sqlite3.OperationalError:
        return {}


def get_num_days() -> int:
    raw = get_campaign_info().get("num_days", "1")
    m = re.search(r'\d+', raw)
    return int(m.group()) if m else 1


def get_current_drive_day() -> int:
    info = get_campaign_info()
    start_str = info.get("drive_start_date", "")
    if not start_str:
        return 1
    try:
        start = datetime.strptime(start_str, "%Y-%m-%d").date()
        today = datetime.now().date()
        return max(1, (today - start).days + 1)
    except Exception:
        return 1


def add_message(slot_id: int, role: str, content: str, slot_type: str = "faculty"):
    with _open_db() as con:
        con.execute(
            "INSERT INTO conversations (slot_id,slot_type,role,content,ts) VALUES (?,?,?,?,?)",
            (slot_id, slot_type, role, content, datetime.now().isoformat()))


def get_history(slot_id: int, slot_type: str = "faculty") -> list:
    with get_db() as con:
        rows = con.execute(
            "SELECT role,content FROM conversations WHERE slot_id=? AND slot_type=? ORDER BY id",
            (slot_id, slot_type)).fetchall()
    return [{"role": r["role"], "content": r["content"]} for r in rows]


def clear_history(slot_id: int, slot_type: str = "faculty"):
    with _open_db() as con:
        con.execute("DELETE FROM conversations WHERE slot_id=? AND slot_type=?",
                    (slot_id, slot_type))


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# TIME UTILITIES
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def _hhmm_to_display(hhmm: str) -> str:
    try:
        dt = datetime.strptime(hhmm.strip(), "%H:%M")
        h = dt.hour % 12 or 12
        suffix = "AM" if dt.hour < 12 else "PM"
        return f"{h}:{dt.minute:02d} {suffix}"
    except Exception:
        return hhmm


def _parse_hhmm(time_str: str) -> str:
    if not time_str:
        return ""
    t = time_str.strip()

    # IMPROVED: Better normalization for AM/PM with periods or spaces
    t_norm = _normalise_time_text(_words_to_digits(t.lower()))

    # Enhanced regex to catch "10 a.m.", "10:00 a.m.", "10 am", "10:00am" etc.
    m = re.search(r'\d{1,2}(?::\d{2})?\s*(?:a\.?m\.?|p\.?m\.?)', t_norm, re.IGNORECASE)
    if m:
        t = m.group(0).strip()

    # Clean extra text after time
    t = re.sub(r'(\d{1,2}:\d{2}\s*(?:a\.?m\.?|p\.?m\.?))\s+.*', r'\1', t, flags=re.IGNORECASE)
    t = re.sub(r'(\d{1,2}\s*(?:a\.?m\.?|p\.?m\.?))\s+.*', r'\1', t, flags=re.IGNORECASE)

    t = t.upper().strip()

    # Try parsing with improved AM/PM formats
    for fmt in ("%I:%M %p", "%I:%M%p", "%I %p", "%I%p", "%H:%M"):
        try:
            return datetime.strptime(t.replace('.', ''), fmt).strftime("%H:%M")
        except ValueError:
            pass

    return ""


def get_campaign_hours() -> tuple:
    info = get_campaign_info()
    start = _parse_hhmm(info.get("start_time", "9 AM")) or "09:00"
    end = _parse_hhmm(info.get("end_time", "5 PM")) or "17:00"
    return start, end


def get_session_duration() -> int:
    info = get_campaign_info()
    try:
        return max(1, int(re.search(r'\d+', info.get("session_duration_minutes", "45")).group()))
    except Exception:
        return 45


def interval_minutes(start_hhmm: str, end_hhmm: str) -> int:
    try:
        st = datetime.strptime(start_hhmm, "%H:%M")
        en = datetime.strptime(end_hhmm, "%H:%M")
        return max(0, int((en - st).total_seconds() / 60))
    except Exception:
        return 0


def calc_max_capacity(start_hhmm: str, end_hhmm: str) -> int:
    session_min = get_session_duration()
    avail = interval_minutes(start_hhmm, end_hhmm)
    return max(1, avail // session_min)


def add_minutes_to_hhmm(hhmm: str, minutes: int) -> str:
    try:
        dt = datetime.strptime(hhmm, "%H:%M") + timedelta(minutes=minutes)
        return dt.strftime("%H:%M")
    except Exception:
        return hhmm


def interval_within_campaign(start_hhmm: str, end_hhmm: str) -> bool:
    camp_start, camp_end = get_campaign_hours()
    return camp_start <= start_hhmm and end_hhmm <= camp_end and start_hhmm < end_hhmm


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# ★ INTERVAL MERGING ENGINE
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def merge_intervals(raw_intervals: list) -> list:
    """
    Merge overlapping or adjacent time intervals.
    Each item: {"start": "HH:MM", "end": "HH:MM", "capacity": int}
    """
    if not raw_intervals:
        return []

    session_min = get_session_duration()

    parsed = sorted(raw_intervals, key=lambda x: x["start"])

    merged = []
    for iv in parsed:
        if not merged:
            merged.append({
                "start":    iv["start"],
                "end":      iv["end"],
                "capacity": iv["capacity"],
            })
        else:
            last = merged[-1]
            if last["end"] >= iv["start"]:
                if iv["end"] > last["end"]:
                    last["end"] = iv["end"]
                last["capacity"] += iv["capacity"]
                emit(
                    f"Merge: [{last['start']}–{last['end']}] "
                    f"absorbed [{iv['start']}–{iv['end']}], "
                    f"combined capacity → {last['capacity']}",
                    "info"
                )
            else:
                merged.append({
                    "start":    iv["start"],
                    "end":      iv["end"],
                    "capacity": iv["capacity"],
                })

    for iv in merged:
        window_cap = calc_max_capacity(iv["start"], iv["end"])
        if iv["capacity"] > window_cap:
            emit(
                f"Capacity capped: {iv['start']}–{iv['end']} "
                f"declared={iv['capacity']} → capped={window_cap} "
                f"(window={interval_minutes(iv['start'], iv['end'])}min, "
                f"session={session_min}min)",
                "warn"
            )
            iv["capacity"] = window_cap

    return merged


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# FACULTY INTERVALS  (merge-aware)
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def save_faculty_intervals(faculty_id: int, drive_day: int, intervals: list):
    """
    Save faculty intervals (merging overlaps first) and auto-generate sub-slots.
    """
    now = datetime.now().isoformat()
    session_min = get_session_duration()

    try:
        with _open_db() as con:
            existing_rows = con.execute(
                "SELECT id, start_time, end_time, capacity FROM faculty_intervals "
                "WHERE faculty_id=? AND drive_day=?",
                (faculty_id, drive_day)
            ).fetchall()
            existing = [
                {"start": r["start_time"], "end": r["end_time"], "capacity": r["capacity"]}
                for r in existing_rows
            ]

            booked_ss_by_start = {}
            for old_iv in existing_rows:
                booked_rows = con.execute(
                    "SELECT * FROM interview_sub_slots "
                    "WHERE interval_id=? AND is_booked=1",
                    (old_iv["id"],)
                ).fetchall()
                for bss in booked_rows:
                    booked_ss_by_start[bss["start_time"]] = dict(bss)

            combined = existing + [
                {"start": iv["start"], "end": iv["end"], "capacity": iv["capacity"]}
                for iv in intervals
            ]
            merged = merge_intervals(combined)

            if len(combined) != len(merged):
                emit(
                    f"Intervals merged for faculty_id={faculty_id}: "
                    f"{len(combined)} → {len(merged)} block(s)",
                    "success"
                )

            for old_iv in existing_rows:
                con.execute(
                    "DELETE FROM interview_sub_slots WHERE interval_id=? AND is_booked=0",
                    (old_iv["id"],)
                )
            con.execute(
                "DELETE FROM faculty_intervals WHERE faculty_id=? AND drive_day=?",
                (faculty_id, drive_day)
            )

            for iv in merged:
                already_booked = [
                    bss for bss in booked_ss_by_start.values()
                    if iv["start"] <= bss["start_time"] < iv["end"]
                ]
                booked_count = len(already_booked)
                remaining = max(0, iv["capacity"] - booked_count)

                con.execute(
                    """INSERT INTO faculty_intervals
                       (faculty_id, drive_day, start_time, end_time, capacity, remaining, created_at)
                       VALUES (?,?,?,?,?,?,?)""",
                    (faculty_id, drive_day, iv["start"], iv["end"],
                     iv["capacity"], remaining, now)
                )
                new_interval_id = con.execute(
                    "SELECT id FROM faculty_intervals "
                    "WHERE faculty_id=? AND drive_day=? AND start_time=?",
                    (faculty_id, drive_day, iv["start"])
                ).fetchone()[0]

                for bss in already_booked:
                    con.execute(
                        "UPDATE interview_sub_slots SET interval_id=?, updated_at=? WHERE id=?",
                        (new_interval_id, now, bss["id"])
                    )
                    emit(
                        f"Booked sub-slot {bss['id']} ({bss['start_time']}) "
                        f"re-pointed → interval {new_interval_id}",
                        "info"
                    )

                booked_times = set(booked_ss_by_start.keys())
                cursor = iv["start"]
                slots_generated = 0
                while slots_generated < iv["capacity"]:
                    slot_end = add_minutes_to_hhmm(cursor, session_min)
                    if slot_end > iv["end"]:
                        break
                    if cursor not in booked_times:
                        con.execute(
                            """INSERT INTO interview_sub_slots
                               (interval_id, faculty_id, drive_day, start_time, end_time,
                                is_booked, student_slot_id, created_at, updated_at)
                               VALUES (?,?,?,?,?,0,NULL,?,?)""",
                            (new_interval_id, faculty_id, drive_day, cursor, slot_end, now, now)
                        )
                    cursor = slot_end
                    slots_generated += 1

                emit(
                    f"Interval {new_interval_id} [{iv['start']}–{iv['end']}]: "
                    f"capacity={iv['capacity']}, booked={booked_count}, remaining={remaining}",
                    "info"
                )

            total_cap = sum(iv["capacity"] for iv in merged)
            total_ss = con.execute(
                "SELECT COUNT(*) FROM interview_sub_slots "
                "WHERE faculty_id=? AND drive_day=?",
                (faculty_id, drive_day)
            ).fetchone()[0]
            emit(
                f"Intervals + sub-slots saved for faculty_id={faculty_id}: "
                f"{len(merged)} merged block(s), "
                f"total capacity={total_cap}, sub-slots={total_ss}",
                "success"
            )
    except Exception as e:
        emit(f"save_faculty_intervals error: {e}", "error")


def get_faculty_intervals(faculty_id: int, drive_day: int) -> list:
    try:
        rows = _safe_query(lambda con: con.execute(
            "SELECT * FROM faculty_intervals WHERE faculty_id=? AND drive_day=? ORDER BY start_time",
            (faculty_id, drive_day)).fetchall())
        return [dict(r) for r in rows]
    except Exception:
        return []


def clear_faculty_intervals(faculty_id: int, drive_day: int):
    try:
        with _open_db() as con:
            fac_ivs = con.execute(
                "SELECT id FROM faculty_intervals WHERE faculty_id=? AND drive_day=?",
                (faculty_id, drive_day)).fetchall()
            for row in fac_ivs:
                con.execute(
                    "DELETE FROM interview_sub_slots WHERE interval_id=? AND is_booked=0",
                    (row[0],))
            con.execute(
                "DELETE FROM faculty_intervals WHERE faculty_id=? AND drive_day=?",
                (faculty_id, drive_day))
    except Exception as e:
        emit(f"clear_faculty_intervals error: {e}", "error")


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# ★ FIX 1 — intervals_to_speech always uses LIVE remaining
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def intervals_to_speech(intervals: list) -> str:
    """
    Describe merged intervals in spoken form, always showing LIVE remaining capacity.
    'remaining' is the authoritative figure (decremented on every booking).
    Falls back to 'capacity' only if 'remaining' key is absent (should not happen).
    """
    parts = []
    for iv in intervals:
        st = _hhmm_to_display(iv.get("start") or iv.get("start_time", ""))
        en = _hhmm_to_display(iv.get("end")   or iv.get("end_time",   ""))
        # Always prefer remaining — it is the live, post-booking figure
        cap = iv.get("remaining")
        if cap is None:
            cap = iv.get("capacity", 1)
        parts.append(f"{st} to {en} ({cap} spot{'s' if cap != 1 else ''} left)")
    if not parts:
        return "no slots available"
    if len(parts) == 1:
        return parts[0]
    return ", ".join(parts[:-1]) + f", and {parts[-1]}"


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# SUB-SLOT BOOKING ENGINE  (atomic, integrity-safe)
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def get_available_sub_slots(drive_day: int) -> list:
    """Return all un-booked sub-slots across all faculty, ordered by start_time."""
    try:
        rows = _safe_query(lambda con: con.execute(
            """SELECT ss.*, f.name as faculty_name,
                      fi.start_time as interval_start, fi.end_time as interval_end
               FROM interview_sub_slots ss
               JOIN faculty f ON ss.faculty_id=f.id
               JOIN faculty_intervals fi ON ss.interval_id=fi.id
               WHERE ss.drive_day=? AND ss.is_booked=0
               ORDER BY ss.start_time, f.name""",
            (drive_day,)).fetchall())
        return [dict(r) for r in rows]
    except Exception:
        return []


def get_sub_slots_for_interval(interval_id: int) -> list:
    """Return all sub-slots (booked + free) for a given interval."""
    try:
        rows = _safe_query(lambda con: con.execute(
            "SELECT * FROM interview_sub_slots WHERE interval_id=? ORDER BY start_time",
            (interval_id,)).fetchall())
        return [dict(r) for r in rows]
    except Exception:
        return []


def _get_interval_remaining(interval_id: int) -> int:
    """Return the live remaining count for a faculty_interval row."""
    try:
        row = _safe_query(lambda con: con.execute(
            "SELECT remaining FROM faculty_intervals WHERE id=?",
            (interval_id,)).fetchone())
        return row["remaining"] if row else 0
    except Exception:
        return 0


def find_best_sub_slot(student_hhmm: str, drive_day: int):
    """
    Find the best available sub-slot for a student's preferred time,
    distributing students evenly across parallel faculty slots.

    Selection priority
    ------------------
    1. TIME MATCH  -- sub-slots whose window contains the student's preferred
                      time (start_time <= student_hhmm <= end_time).
    2. NEAREST     -- closest start_time within one session-duration window.
    3. ANY         -- any remaining free sub-slot.

    Within each tier, when multiple faculty have slots at the SAME start time
    (parallel slots), always pick the faculty whose interval still has the
    MOST remaining capacity.  This spreads students evenly across all panels
    instead of filling one faculty completely before moving to the next.

    Tie-break (equal remaining): alphabetical faculty name for determinism.
    """
    available = get_available_sub_slots(drive_day)
    if not available:
        return None

    session_min = get_session_duration()

    def _remaining(ss):
        return _get_interval_remaining(ss["interval_id"])

    # ---- Tier 1: exact time match -----------------------------------------
    exact = [ss for ss in available
             if ss["start_time"] <= student_hhmm <= ss["end_time"]]
    if exact:
        # Pick the most-loaded faculty LAST: highest remaining = least loaded
        return max(exact, key=lambda ss: (_remaining(ss), ss.get("faculty_name", "")))

    try:
        student_dt = datetime.strptime(student_hhmm, "%H:%M")
        threshold_secs = session_min * 60  # within one session window

        # ---- Tier 2: nearest start_time within threshold ------------------
        near = [ss for ss in available
                if abs((datetime.strptime(ss["start_time"], "%H:%M")
                        - student_dt).total_seconds()) <= threshold_secs]
        if near:
            # Primary sort: smallest time distance; secondary: most remaining
            return min(near, key=lambda ss: (
                abs((datetime.strptime(ss["start_time"], "%H:%M")
                     - student_dt).total_seconds()),
                -_remaining(ss),
                ss.get("faculty_name", "")
            ))

        # ---- Tier 3: any free slot — nearest + most remaining -------------
        return min(available, key=lambda ss: (
            abs((datetime.strptime(ss["start_time"], "%H:%M")
                 - student_dt).total_seconds()),
            -_remaining(ss),
            ss.get("faculty_name", "")
        ))

    except Exception:
        return available[0] if available else None


def atomic_book_sub_slot(sub_slot_id: int, student_slot_id: int) -> bool:
    """
    Atomically book a sub-slot AND decrement the parent interval's remaining count.
    Uses BEGIN EXCLUSIVE so no two threads can double-book the same slot.
    Returns True on success, False if already taken.
    """
    now = datetime.now().isoformat()
    con = None
    try:
        con = sqlite3.connect(DB_PATH, check_same_thread=False, timeout=10)
        con.row_factory = sqlite3.Row
        con.execute("PRAGMA journal_mode=WAL")
        con.execute("PRAGMA busy_timeout=5000")
        con.isolation_level = None

        con.execute("BEGIN EXCLUSIVE")

        row = con.execute(
            "SELECT is_booked, interval_id FROM interview_sub_slots WHERE id=?",
            (sub_slot_id,)
        ).fetchone()
        if not row:
            emit(f"atomic_book_sub_slot: sub_slot {sub_slot_id} not found", "error")
            con.execute("ROLLBACK")
            return False
        if row["is_booked"] == 1:
            con.execute("ROLLBACK")
            return False

        interval_id = row["interval_id"]

        iv_row = con.execute(
            "SELECT remaining FROM faculty_intervals WHERE id=?",
            (interval_id,)
        ).fetchone()
        if not iv_row or iv_row["remaining"] <= 0:
            emit(
                f"atomic_book_sub_slot: interval {interval_id} has no remaining capacity",
                "warn"
            )
            con.execute("ROLLBACK")
            return False

        con.execute(
            "UPDATE interview_sub_slots "
            "SET is_booked=1, student_slot_id=?, updated_at=? WHERE id=?",
            (student_slot_id, now, sub_slot_id)
        )

        con.execute(
            "UPDATE faculty_intervals SET remaining=MAX(0, remaining-1) WHERE id=?",
            (interval_id,)
        )

        con.execute("COMMIT")

        new_remaining = con.execute(
            "SELECT remaining, capacity FROM faculty_intervals WHERE id=?",
            (interval_id,)
        ).fetchone()
        if new_remaining:
            emit(
                f"Sub-slot {sub_slot_id} booked for student_slot {student_slot_id}. "
                f"Interval {interval_id}: remaining={new_remaining['remaining']}/"
                f"{new_remaining['capacity']}",
                "success"
            )
        return True

    except Exception as e:
        emit(f"atomic_book_sub_slot error: {e}", "error")
        try:
            if con:
                con.execute("ROLLBACK")
        except Exception:
            pass
        return False
    finally:
        if con:
            try:
                con.close()
            except Exception:
                pass


def release_sub_slot(sub_slot_id: int):
    """
    Release a previously booked sub-slot.
    Increments remaining on the parent interval (capped at capacity).
    """
    now = datetime.now().isoformat()
    try:
        with _open_db() as con:
            row = con.execute(
                "SELECT interval_id FROM interview_sub_slots WHERE id=?",
                (sub_slot_id,)
            ).fetchone()
            interval_id = row["interval_id"] if row else None

            con.execute(
                "UPDATE interview_sub_slots "
                "SET is_booked=0, student_slot_id=NULL, updated_at=? WHERE id=?",
                (now, sub_slot_id)
            )

            if interval_id:
                con.execute(
                    """UPDATE faculty_intervals
                       SET remaining=MIN(capacity, remaining+1)
                       WHERE id=?""",
                    (interval_id,)
                )
                new_remaining = con.execute(
                    "SELECT remaining, capacity FROM faculty_intervals WHERE id=?",
                    (interval_id,)
                ).fetchone()
                if new_remaining:
                    emit(
                        f"Sub-slot {sub_slot_id} released. "
                        f"Interval {interval_id}: remaining={new_remaining['remaining']}/"
                        f"{new_remaining['capacity']}",
                        "info"
                    )
    except Exception as e:
        emit(f"release_sub_slot error: {e}", "error")


def assign_student_confirmed(student_slot_id: int, sub_slot_id: int,
                              faculty_id: int, interval_id: int, assigned_time: str):
    """Finalize student assignment after confirmation."""
    with _open_db() as con:
        con.execute(
            """UPDATE student_slots
               SET status='assigned', assigned_faculty_id=?, assigned_interval_id=?,
                   assigned_sub_slot_id=?, assigned_time=?, booked_at=?, updated_at=?
               WHERE id=?""",
            (faculty_id, interval_id, sub_slot_id, assigned_time,
             datetime.now().isoformat(), datetime.now().isoformat(), student_slot_id))


def get_available_intervals_summary(drive_day: int) -> list:
    """Return faculty intervals that still have remaining capacity."""
    try:
        rows = _safe_query(lambda con: con.execute(
            """SELECT fi.*, f.name as faculty_name
               FROM faculty_intervals fi JOIN faculty f ON fi.faculty_id=f.id
               WHERE fi.drive_day=? AND fi.remaining > 0
               ORDER BY fi.start_time""",
            (drive_day,)).fetchall())
        return [dict(r) for r in rows]
    except Exception:
        return []


def available_sub_slots_display(drive_day: int) -> str:
    """Produce a spoken summary of available sub-slots, grouped by merged interval."""
    avail = get_available_sub_slots(drive_day)
    if not avail:
        return "no slots available at the moment"
    parts = []
    seen_intervals = set()
    for ss in avail:
        key = (ss["interval_start"], ss["interval_end"], ss["faculty_name"])
        if key not in seen_intervals:
            seen_intervals.add(key)
            start_d = _hhmm_to_display(ss["interval_start"])
            end_d = _hhmm_to_display(ss["interval_end"])
            parts.append(f"{start_d} to {end_d} with Professor {ss['faculty_name']}")
    if not parts:
        return "no slots available"
    if len(parts) == 1:
        return parts[0]
    return ", ".join(parts[:-1]) + f", and {parts[-1]}"


def available_sub_slot_times_display(drive_day: int) -> str:
    """
    Spoken summary of available time slots for students — WITHOUT faculty names.
    Only shows times (e.g., "2:00 PM, 2:45 PM, 3:30 PM").
    """
    avail = get_available_sub_slots(drive_day)
    if not avail:
        return "no times available right now"

    # Get unique start times only
    times = sorted(set(ss["start_time"] for ss in avail))

    if not times:
        return "no times available right now"

    disp_times = [_hhmm_to_display(t) for t in times]

    if len(disp_times) == 1:
        return disp_times[0]

    return ", ".join(disp_times[:-1]) + f", and {disp_times[-1]}"


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# ★ FIX 2 — helper: refresh faculty slot's booked_time from live DB
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def _refresh_faculty_slot_display(faculty_id: int, drive_day: int):
    """
    After a student booking/cancellation, rewrite the faculty slot's booked_time
    string from the live faculty_intervals.remaining values so the UI is never stale.
    """
    try:
        fac_slot = _safe_query(lambda con: con.execute(
            "SELECT id FROM slots WHERE faculty_id=? AND drive_day=?",
            (faculty_id, drive_day)).fetchone())
        if not fac_slot:
            return
        ivs = get_faculty_intervals(faculty_id, drive_day)
        if not ivs:
            return
        live_str = intervals_to_speech(ivs)
        update_slot(fac_slot["id"], booked_time=live_str)
        emit(f"Faculty display refreshed (faculty_id={faculty_id}): {live_str}", "info")
    except Exception as e:
        emit(f"_refresh_faculty_slot_display error: {e}", "warn")


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# MINIMUM FACULTY LOGIC
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def get_min_faculty_needed() -> int:
    info = get_campaign_info()
    try:
        total = _safe_query(lambda con: con.execute(
            "SELECT COUNT(*) FROM students").fetchone()[0]) or 30
    except Exception:
        total = 30
    try:
        per = max(1, int(re.search(r'\d+', info.get("num_students_per_panelist", "10")).group()))
    except Exception:
        per = 10
    return math.ceil(total / per)


def count_confirmed_faculty() -> int:
    try:
        return _safe_query(lambda con: con.execute(
            "SELECT COUNT(*) FROM slots WHERE status='confirmed'").fetchone()[0])
    except Exception:
        return 0


def expand_call_semaphore(n: int) -> None:
    """
    Expand the global call semaphore to allow `n` concurrent calls.
    Called once all faculty are confirmed so student calls can run in
    parallel — one call per confirmed faculty panel simultaneously.
    Only ever increases capacity; never shrinks below CONCURRENT_CALLS.
    """
    global _call_sem, _call_sem_value
    target = max(n, CONCURRENT_CALLS)
    with _call_sem_lock:
        if target <= _call_sem_value:
            return  # already wide enough
        added = target - _call_sem_value
        for _ in range(added):
            _call_sem.release()   # increase capacity by releasing unused permits
        _call_sem_value = target
    emit(f"[Semaphore] Expanded to {target} concurrent calls "
         f"(+{added} for {n} confirmed faculty panels)", "info")


def all_faculty_calls_resolved() -> bool:
    active = frozenset({"pending", "retrying", "callback_pending"}) | LIVE
    try:
        return _safe_query(lambda con: con.execute(
            f"SELECT COUNT(*) FROM slots WHERE status IN ({','.join('?'*len(active))})",
            list(active)).fetchone()[0]) == 0
    except Exception:
        return False


def faculty_calls_started() -> bool:
    try:
        pending = _safe_query(lambda con: con.execute(
            "SELECT COUNT(*) FROM slots WHERE status='pending'").fetchone()[0])
        total = _safe_query(lambda con: con.execute(
            "SELECT COUNT(*) FROM slots").fetchone()[0])
        return pending < total
    except Exception:
        return False


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# EMAIL
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def _send_email(to_addr: str, subject: str, body: str):
    if not GMAIL_USER or not GMAIL_PASS:
        emit(f"Email skipped (no creds): {subject} → {to_addr}", "warn")
        return
    try:
        msg = MIMEMultipart("alternative")
        msg["Subject"] = subject
        msg["From"] = GMAIL_USER
        msg["To"] = to_addr
        msg.attach(MIMEText(body, "plain"))
        with smtplib.SMTP_SSL("smtp.gmail.com", 465) as server:
            server.login(GMAIL_USER, GMAIL_PASS)
            server.sendmail(GMAIL_USER, to_addr, msg.as_string())
        emit(f"Email sent → {to_addr}: {subject}", "success")
    except Exception as e:
        emit(f"Email failed → {to_addr}: {e}", "error")


def send_student_assignment_email(student_slot_id: int):
    """Send confirmation email to student after final assignment"""
    slot = get_student_slot(student_slot_id)
    if not slot or not slot.get("email"):
        return
    info = get_campaign_info()
    college = info.get("college_name", "our college")
    fac_name = "the assigned faculty"
    try:
        row = _safe_query(lambda con: con.execute(
            "SELECT name FROM faculty WHERE id=?", (slot["assigned_faculty_id"],)).fetchone())
        if row:
            fac_name = row["name"]
    except Exception:
        pass

    subject = f"Mock Interview Confirmed — {college}"
    body = (
        f"Dear {slot['name']},\n\n"
        f"Your mock interview slot has been confirmed.\n\n"
        f"  Time     : {slot['assigned_time']}\n"
        f"  Venue    : {college}\n\n"
        f"Please arrive 10 minutes before your scheduled time.\n\n"
        f"Best of luck!\n\n"
        f"Regards,\n{info.get('contact_person','Placement Cell')}\n{college}"
    )
    _send_email(slot["email"], subject, body)


# ====================== NEW FUNCTION ======================
# ====================== FIXED FUNCTION ======================
def send_faculty_confirmation_email(slot_id: int):
    """Send confirmation email to FACULTY after they confirm their slot(s)"""
    slot = get_slot(slot_id)
    if not slot:
        emit("send_faculty_confirmation_email: Slot not found", "error")
        return

    # === FIXED: Properly fetch email from faculty table ===
    faculty_email = None
    try:
        row = _safe_query(lambda con: con.execute(
            "SELECT email FROM faculty WHERE id = ?",
            (slot["faculty_id"],)
        ).fetchone())

        if row and row["email"]:
            faculty_email = row["email"].strip()

    except Exception as e:
        emit(f"Error fetching faculty email for slot {slot_id}: {e}", "error")

    if not faculty_email:
        emit(
            f"❌ Faculty email not available or empty for {slot['name']} (ID: {slot.get('faculty_id')}). Skipping email.",
            "warn")
        return

    # Proceed with sending email
    info = get_campaign_info()
    college = info.get("college_name", "our college")

    drive_day = slot.get("drive_day") or 1
    intervals = get_faculty_intervals(slot["faculty_id"], drive_day)

    slot_details = intervals_to_speech(intervals) if intervals else slot.get("booked_time", "Not specified")
    total_students = sum(iv.get("capacity", 0) for iv in intervals) if intervals else 0

    subject = f"Mock Interview Panelist Confirmation — {college}"

    body = (
        f"Dear Professor {slot['name']},\n\n"
        f"Thank you for confirming your availability for the mock interview drive.\n\n"
        f"**Your Confirmed Slot(s):** {slot_details}\n"
        f"**Total Students you will interview:** {total_students}\n\n"
        f"This will greatly help our final year students prepare for campus placements.\n\n"
        f"Please note:\n"
        f"• Each session is approximately 45 minutes.\n"
        f"• Students will be informed of their exact timing.\n"
        f"• Venue: {college}\n\n"
        f"We truly appreciate your valuable time and support.\n\n"
        f"Best regards,\n"
        f"{info.get('contact_person', 'Placement Cell')}\n"
        f"{college}"
    )

    _send_email(faculty_email, subject, body)


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# CALL PLACEMENT
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def _place_call(slot_id: int, phone: str, is_student: bool = False) -> str:
    if not _twilio:
        raise RuntimeError("Twilio not initialised — check .env")
    now_iso = datetime.now().isoformat()
    greet_url = (f"{NGROK_URL}/voice/student_greet?slot_id={slot_id}" if is_student
                 else f"{NGROK_URL}/voice/greet?slot_id={slot_id}")
    status_url = (f"{NGROK_URL}/voice/student_call_status?slot_id={slot_id}" if is_student
                  else f"{NGROK_URL}/voice/call_status?slot_id={slot_id}")
    table = "student_slots" if is_student else "slots"
    with _open_db() as con:
        con.execute(
            f"UPDATE {table} SET status='calling', call_sid='pending', "
            f"silence_count=0, next_retry_at=NULL, retry_locked_until=NULL, updated_at=? "
            f"WHERE id=?", (now_iso, slot_id))
    call = _twilio.calls.create(
        to=phone, from_=TWILIO_PHONE,
        url=greet_url,
        status_callback=status_url,
        status_callback_event=["no-answer", "busy", "failed", "completed"],
    )
    kw = {"call_sid": call.sid, "updated_at": datetime.now().isoformat()}
    if is_student:
        update_student_slot(slot_id, **kw)
    else:
        update_slot(slot_id, **kw)
    return call.sid


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# RETRY LOCK
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def _try_lock(slot_id: int, hold_until: datetime, is_student: bool = False) -> bool:
    now = datetime.now().isoformat()
    table = "student_slots" if is_student else "slots"
    with _open_db() as con:
        cur = con.execute(
            f"UPDATE {table} SET retry_locked_until=?, updated_at=? "
            f"WHERE id=? AND (retry_locked_until IS NULL OR retry_locked_until <= ?)",
            (hold_until.isoformat(), now, slot_id, now))
        return cur.rowcount == 1


def _release_lock(slot_id: int, is_student: bool = False):
    table = "student_slots" if is_student else "slots"
    with _open_db() as con:
        con.execute(f"UPDATE {table} SET retry_locked_until=NULL, updated_at=? WHERE id=?",
                    (datetime.now().isoformat(), slot_id))


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# DEFERRED-CALL THREAD
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
_SEM_WAIT_TIMEOUT = 600


def _deferred_call(slot_id: int, delay: int, label: str, is_student: bool = False):
    if delay > 0:
        time.sleep(delay)
    with _stop_lock:
        stopped = _stop_calling
    if stopped:
        emit(f"[{label}] Drive paused — skipping {slot_id}", "warn")
        _release_lock(slot_id, is_student)
        return
    slot = get_student_slot(slot_id) if is_student else get_slot(slot_id)
    if not slot:
        _release_lock(slot_id, is_student)
        return
    skip_set = STU_SKIP if is_student else SKIP
    if slot["status"] in skip_set:
        emit(f"[{label}] {slot['name']} status={slot['status']} → skip", "warn")
        _release_lock(slot_id, is_student)
        return
    acquired = _call_sem.acquire(timeout=_SEM_WAIT_TIMEOUT)
    if not acquired:
        emit(f"[{label}] Semaphore timeout — skipping {slot_id}", "warn")
        _release_lock(slot_id, is_student)
        return
    try:
        slot = get_student_slot(slot_id) if is_student else get_slot(slot_id)
        live_set = STU_LIVE if is_student else LIVE
        term_set = STU_TERMINAL if is_student else TERMINAL
        if not slot or slot["status"] in (term_set | live_set):
            _release_lock(slot_id, is_student)
            return
        sid = _place_call(slot_id, slot["phone"], is_student=is_student)
        emit(f"[{label}] ✓ {slot['name']} dialled ({sid[:8]}…)", "success")
    except Exception as e:
        emit(f"[{label}] ✗ {slot.get('name','?') if slot else '?'}: {e}", "error")
        _release_lock(slot_id, is_student)
        fresh = get_student_slot(slot_id) if is_student else get_slot(slot_id)
        if fresh:
            handle_student_hangup(slot_id, fresh) if is_student else handle_hangup(slot_id, fresh)
    finally:
        _call_sem.release()


def schedule_call(slot_id: int, delay: int, label: str, is_student: bool = False) -> bool:
    hold_until = datetime.now() + timedelta(seconds=delay + LOCK_BUFFER)
    if not _try_lock(slot_id, hold_until, is_student):
        emit(f"schedule_call: slot {slot_id} already locked — skip {label}", "info")
        return False
    fire_at = datetime.now() + timedelta(seconds=delay)
    if is_student:
        update_student_slot(slot_id, next_retry_at=fire_at.isoformat())
    else:
        update_slot(slot_id, next_retry_at=fire_at.isoformat())
    emit(f"Scheduled [{label}] slot {slot_id} in {delay}s ({fire_at.strftime('%H:%M:%S')})", "info")
    threading.Thread(target=_deferred_call, args=(slot_id, delay, label, is_student),
                     daemon=True, name=f"Call-{slot_id}-{label}").start()
    _agent_wake.set()
    return True


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# NEXT-DAY SCHEDULING
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def seconds_until_next_morning(hour: int = MORNING_CALL_HOUR) -> int:
    now = datetime.now()
    nxt = (now + timedelta(days=1)).replace(hour=hour, minute=0, second=0, microsecond=0)
    return max(60, int((nxt - now).total_seconds()))


def schedule_next_day(slot_id: int, slot, reason: str = "next-day", is_student: bool = False):
    current_day = slot.get("drive_day") or 1
    num_days = get_num_days()
    next_day = current_day + 1
    if next_day > num_days:
        emit(f"{slot['name']} — drive complete. Final: no_answer.", "warn")
        if is_student:
            update_student_slot(slot_id, status="no_answer", retry_locked_until=None)
        else:
            update_slot(slot_id, status="no_answer", retry_locked_until=None)
        return
    delay = seconds_until_next_morning()
    clear_history(slot_id, "student" if is_student else "faculty")
    base_kw = dict(status="retrying", drive_day=next_day, hangup_count=0,
                   callback_attempt=0, silence_count=0, retry_locked_until=None)
    if is_student:
        update_student_slot(slot_id, **base_kw)
    else:
        update_slot(slot_id, booked_time=None, callback_time=None, **base_kw)
    ok = schedule_call(slot_id, delay, label=f"{reason}-day{next_day}", is_student=is_student)
    if ok:
        hh, mm = delay // 3600, (delay % 3600) // 60
        emit(f"{slot['name']} — {reason}. Next call day {next_day}/{num_days} in {hh}h {mm}m", "info")


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# HANGUP / CALLBACK HANDLERS
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def handle_hangup(slot_id: int, slot) -> None:
    hc = (slot.get("hangup_count") or 0) + 1
    _release_lock(slot_id)

    if hc < MAX_HANGUPS_TODAY:          # currently 2 → gives 3 total attempts
        clear_history(slot_id)
        update_slot(slot_id, status="retrying", hangup_count=hc,
                    silence_count=0, retry_locked_until=None,
                    wrong_person_count=0)   # reset wrong-person counter on real hangup
        ok = schedule_call(slot_id, HANGUP_RETRY_DELAY, label=f"hangup-retry-{hc}")
        if ok:
            emit(f"{slot['name']} — hangup #{hc}. Retrying in {HANGUP_RETRY_DELAY//60}m.", "warn")
    else:
        emit(f"{slot['name']} — hung up {hc} times. not_lifted.", "warn")
        update_slot(slot_id, status="not_lifted", hangup_count=hc, retry_locked_until=None)
        schedule_next_day(slot_id, get_slot(slot_id), reason="not_lifted")


def handle_student_hangup(slot_id: int, slot) -> None:
    hc = (slot.get("hangup_count") or 0) + 1
    sub_slot_id = slot.get("assigned_sub_slot_id")
    if sub_slot_id and slot.get("status") != "assigned":
        release_sub_slot(sub_slot_id)
        if slot.get("assigned_faculty_id") and slot.get("drive_day"):
            _refresh_faculty_slot_display(slot["assigned_faculty_id"], slot["drive_day"])
        update_student_slot(slot_id, assigned_sub_slot_id=None,
                            assigned_faculty_id=None, assigned_interval_id=None,
                            assigned_time=None)

    _release_lock(slot_id, is_student=True)

    if hc < MAX_HANGUPS_TODAY:   # 3 total attempts
        clear_history(slot_id, "student")
        update_student_slot(slot_id, status="retrying", hangup_count=hc,
                            silence_count=0, retry_locked_until=None,
                            wrong_person_count=0)   # reset wrong-person on real hangup
        ok = schedule_call(slot_id, HANGUP_RETRY_DELAY, label=f"stu-hangup-{hc}", is_student=True)
        if ok:
            emit(f"[Student] {slot['name']} — hangup #{hc}. Retrying in 5 min.", "warn")
    else:
        emit(f"[Student] {slot['name']} — hung up {hc} times. next-day.", "warn")
        update_student_slot(slot_id, status="not_lifted", hangup_count=hc, retry_locked_until=None)
        schedule_next_day(slot_id, slot, reason="not_lifted", is_student=True)


def schedule_callback(slot_id: int, slot, cb_time_str: str, delay: int):
    fire_at = datetime.now() + timedelta(seconds=delay)
    clear_history(slot_id)
    update_slot(slot_id, status="callback_pending", callback_time=cb_time_str,
                callback_attempt=1, hangup_count=0,
                next_retry_at=fire_at.isoformat(), retry_locked_until=None)
    _release_lock(slot_id)
    ok = schedule_call(slot_id, delay, label="callback-1")
    if ok:
        hh, mm = delay // 3600, (delay % 3600) // 60
        emit(f"{slot['name']} — callback at {cb_time_str} (in {hh}h {mm}m)", "info")


def handle_missed_callback(slot_id: int, slot):
    _release_lock(slot_id)
    schedule_next_day(slot_id, slot, reason="missed-callback")


def route_no_answer(slot_id: int, slot):
    if slot["status"] == "callback_pending":
        handle_missed_callback(slot_id, slot)
    else:
        handle_hangup(slot_id, slot)

def send_cancellation_emails():
    try:
        with get_db() as con:
            students = con.execute(
                "SELECT st.email, st.name FROM students st "
                "JOIN student_slots ss ON ss.student_id=st.id "
                "WHERE st.email IS NOT NULL AND st.email != ''"
            ).fetchall()
        info = get_campaign_info()
        college = info.get("college_name", "our college")
        subject = f"Mock Interview Drive Cancelled — {college}"
        for s in students:
            body = (
                f"Dear {s['name']},\n\n"
                f"We regret to inform you that the mock interview drive at {college} "
                f"has been cancelled due to insufficient panelist availability.\n\n"
                f"We sincerely apologize for the inconvenience.\n\n"
                f"Regards,\n{info.get('contact_person','Placement Cell')}\n{college}"
            )
            _send_email(s["email"], subject, body)
    except Exception as e:
        emit(f"send_cancellation_emails error: {e}", "error")


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# URGENT RECALL + DRIVE CANCEL
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def trigger_urgent_recall_or_cancel():
    global _recall_fired_day
    current_day = get_current_drive_day()
    with _recall_fired_lock:
        if _recall_fired_day >= current_day:
            return
        _recall_fired_day = current_day
    min_needed = get_min_faculty_needed()
    confirmed = count_confirmed_faculty()
    emit(f"Faculty check: {confirmed}/{min_needed} — triggering urgent recall", "warn")
    with get_db() as con:
        rows = con.execute("SELECT s.id FROM slots s WHERE s.status != 'confirmed'").fetchall()
        ids = [r["id"] for r in rows]
        if ids:
            ph = ",".join("?" * len(ids))
            con.execute(
                f"UPDATE slots SET status='pending', is_urgent_recall=1, hangup_count=0, "
                f"silence_count=0, callback_attempt=0, next_retry_at=NULL, "
                f"retry_locked_until=NULL, updated_at=? WHERE id IN ({ph})",
                [datetime.now().isoformat(), *ids])
    emit(f"Urgent recall: {len(ids)} faculty queued.", "warn")
    _agent_wake.set()
    deadline = time.time() + 600
    while time.time() < deadline:
        time.sleep(10)
        if all_faculty_calls_resolved():
            break
    confirmed_after = count_confirmed_faculty()
    if confirmed_after >= min_needed:
        emit(f"Recall succeeded: {confirmed_after} confirmed.", "success")
        with _open_db() as con:
            con.execute("UPDATE slots SET is_urgent_recall=0 WHERE is_urgent_recall=1")
        _agent_wake.set()
    else:
        emit(f"Drive CANCELLED — only {confirmed_after}/{min_needed} after recall.", "error")
        with _open_db() as con:
            con.execute("UPDATE campaign_info SET value='cancelled' WHERE key='drive_status'")
        send_cancellation_emails()


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# MULTI-DAY ROLLOVER
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
_last_rollover_day: int = 0


def multiday_rollover() -> bool:
    global _last_rollover_day, _recall_fired_day
    current_day = get_current_drive_day()
    num_days = get_num_days()
    if current_day > num_days or current_day <= _last_rollover_day:
        return False
    _last_rollover_day = current_day
    _recall_fired_day = 0
    now_iso = datetime.now().isoformat()
    with _open_db() as con:
        fac_ids = [r["id"] for r in con.execute(
            "SELECT id FROM slots WHERE status != 'declined'").fetchall()]
        if fac_ids:
            ph = ",".join("?" * len(fac_ids))
            con.execute(
                f"""UPDATE slots SET status='pending', drive_day=?,
                    hangup_count=0, callback_attempt=0, silence_count=0,
                    booked_time=NULL, callback_time=NULL, next_retry_at=NULL,
                    retry_locked_until=NULL, call_sid=NULL, is_urgent_recall=0,
                    updated_at=? WHERE id IN ({ph})""",
                [current_day, now_iso, *fac_ids])
            con.execute(
                f"DELETE FROM conversations WHERE slot_id IN ({ph}) AND slot_type='faculty'", fac_ids)
        stu_ids = [r["id"] for r in con.execute(
            "SELECT id FROM student_slots WHERE status != 'declined'").fetchall()]
        if stu_ids:
            ph2 = ",".join("?" * len(stu_ids))
            con.execute(
                f"""UPDATE student_slots SET status='pending', drive_day=?,
                    hangup_count=0, callback_attempt=0, silence_count=0,
                    assigned_faculty_id=NULL, assigned_interval_id=NULL,
                    assigned_sub_slot_id=NULL, assigned_time=NULL,
                    next_retry_at=NULL, retry_locked_until=NULL, call_sid=NULL,
                    updated_at=? WHERE id IN ({ph2})""",
                [current_day, now_iso, *stu_ids])
            con.execute(
                f"DELETE FROM conversations WHERE slot_id IN ({ph2}) AND slot_type='student'", stu_ids)
        con.execute("DELETE FROM faculty_intervals WHERE drive_day != ?", (current_day,))
        con.execute("DELETE FROM interview_sub_slots WHERE drive_day != ?", (current_day,))
        con.execute("INSERT INTO campaign_info (key,value) VALUES ('drive_status','active') "
                    "ON CONFLICT(key) DO UPDATE SET value='active'")
    emit(f"Rollover → Day {current_day}/{num_days}: {len(fac_ids)} fac + {len(stu_ids)} stu reset", "success")
    _agent_wake.set()
    return True


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# AUTONOMOUS AGENT LOOP
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def _should_start_student_calls() -> bool:
    info = get_campaign_info()
    if info.get("drive_status") == "cancelled":
        return False
    if not all_faculty_calls_resolved():
        return False
    return count_confirmed_faculty() >= get_min_faculty_needed()

def all_student_calls_resolved() -> bool:
    active = frozenset({"pending", "calling", "confirming", "retrying", "callback_pending"})
    try:
        count = _safe_query(lambda con: con.execute(
            f"SELECT COUNT(*) FROM student_slots WHERE status IN ({','.join('?'*len(active))})",
            list(active)
        ).fetchone()[0])
        return count == 0
    except Exception:
        return False
# ====================== DELAYED FACULTY EMAILS ======================
def send_all_faculty_confirmation_emails():
    """Send confirmation emails to ALL confirmed faculty ONLY after student calls are complete."""
    try:
        with get_db() as con:
            rows = con.execute(
                "SELECT id FROM slots WHERE status='confirmed' AND drive_day=?",
                (get_current_drive_day(),)
            ).fetchall()

        if not rows:
            emit("No confirmed faculty to email.", "info")
            return

        emit(f"Sending confirmation emails to {len(rows)} faculty members...", "success")

        for row in rows:
            try:
                send_faculty_confirmation_email(row["id"])
                time.sleep(0.5)  # Small delay to avoid rate limits
            except Exception as e:
                emit(f"Failed to send email for slot {row['id']}: {e}", "warn")

        emit("All faculty confirmation emails sent successfully.", "success")

    except Exception as e:
        emit(f"Error in send_all_faculty_confirmation_emails: {e}", "error")


def autonomous_agent():
    global _agent_running, _last_rollover_day
    with _agent_lock:
        if _agent_running:
            emit("Agent already running", "warn")
            return
        _agent_running = True
    emit("Autonomous agent started", "success")
    _last_rollover_day = get_current_drive_day()
    _recall_check_done = False

    try:
        while True:
            sleep_for = AGENT_MAX_SLEEP
            try:
                multiday_rollover()
                info = get_campaign_info()
                drive_cancelled = (info.get("drive_status") == "cancelled")

                if not drive_cancelled:
                    # ==================== FACULTY CALLING LOGIC ====================
                    with get_db() as con:
                        fac_rows = con.execute(
                            "SELECT s.*, f.name, f.phone FROM slots s "
                            "JOIN faculty f ON s.faculty_id=f.id").fetchall()

                    now = datetime.now()
                    for row in fac_rows:
                        s = dict(row)
                        if s["status"] in SKIP:
                            continue
                        if s["status"] == "pending":
                            with _stop_lock:
                                if _stop_calling:
                                    continue
                            if not _twilio:
                                emit("No Twilio — check .env", "error")
                                break
                            if schedule_call(s["id"], 0, "initial"):
                                emit(f"Dialling faculty {s['name']}…", "info")
                            time.sleep(5)
                        elif s["status"] in ("retrying", "callback_pending"):
                            sid = s["id"]
                            nra = s.get("next_retry_at")
                            lkd = s.get("retry_locked_until")
                            label = "callback" if s["status"] == "callback_pending" else "retry"
                            if lkd:
                                try:
                                    rem = (datetime.fromisoformat(lkd) - now).total_seconds()
                                    if rem > 0:
                                        sleep_for = min(sleep_for, rem)
                                        continue
                                except Exception:
                                    pass
                            if nra:
                                try:
                                    rem = (datetime.fromisoformat(nra) - now).total_seconds()
                                    if rem > 0:
                                        if schedule_call(sid, int(rem), f"{label}-adopt"):
                                            emit(f"Adopted orphaned {label} for {s['name']}", "info")
                                        sleep_for = min(sleep_for, rem)
                                        continue
                                except Exception:
                                    pass
                            schedule_call(sid, 1, f"{label}-recover")

                    # Faculty recall / student start decision
                    if faculty_calls_started() and all_faculty_calls_resolved() and not _recall_check_done:
                        _recall_check_done = True
                        confirmed = count_confirmed_faculty()
                        min_needed = get_min_faculty_needed()
                        if confirmed < min_needed:
                            emit(f"Only {confirmed}/{min_needed} — urgent recall", "warn")
                            threading.Thread(target=trigger_urgent_recall_or_cancel,
                                             daemon=True, name="UrgentRecall").start()
                        else:
                            emit(f"Faculty done: {confirmed}/{min_needed}. Starting students.", "success")
                            expand_call_semaphore(confirmed)

                # ==================== STUDENT CALLING LOGIC ====================
                if _should_start_student_calls() and not drive_cancelled:
                    with get_db() as con:
                        stu_rows = con.execute(
                            "SELECT ss.*, st.name, st.phone FROM student_slots ss "
                            "JOIN students st ON ss.student_id=st.id").fetchall()

                    now = datetime.now()
                    for row in stu_rows:
                        s = dict(row)
                        if s["status"] in STU_SKIP:
                            continue
                        if s["status"] == "pending":
                            with _stop_lock:
                                if _stop_calling:
                                    continue
                            if not _twilio:
                                break
                            if schedule_call(s["id"], 0, "stu-initial", is_student=True):
                                emit(f"Dialling student {s['name']}…", "info")
                        elif s["status"] in ("retrying", "callback_pending"):
                            sid = s["id"]
                            nra = s.get("next_retry_at")
                            lkd = s.get("retry_locked_until")
                            if lkd:
                                try:
                                    rem = (datetime.fromisoformat(lkd) - now).total_seconds()
                                    if rem > 0:
                                        sleep_for = min(sleep_for, rem)
                                        continue
                                except Exception:
                                    pass
                            if nra:
                                try:
                                    rem = (datetime.fromisoformat(nra) - now).total_seconds()
                                    if rem > 0:
                                        if schedule_call(sid, int(rem), "stu-adopt", is_student=True):
                                            emit(f"Adopted orphaned student retry for {s['name']}", "info")
                                        sleep_for = min(sleep_for, rem)
                                        continue
                                except Exception:
                                    pass
                            schedule_call(sid, 1, "stu-recover", is_student=True)

                    # ====================== DELAYED FACULTY EMAIL LOGIC ======================
                    # This runs after every student loop iteration but sends email ONLY when ALL students are done
                    if all_student_calls_resolved() and all_faculty_calls_resolved():
                        info = get_campaign_info()
                        if info.get("faculty_emails_sent") != "yes":
                            emit("✅ All student calls completed → Sending confirmation emails to all faculty",
                                 "success")
                            threading.Thread(target=send_all_faculty_confirmation_emails,
                                             daemon=True, name="FacultyEmailBatch").start()

                            # Mark as sent to prevent duplicate emails
                            with _open_db() as con:
                                con.execute(
                                    "INSERT OR REPLACE INTO campaign_info (key, value) VALUES (?, ?)",
                                    ("faculty_emails_sent", "yes")
                                )

            except Exception as e:
                emit(f"Agent error: {e}", "error")
                sleep_for = 5.0

            _agent_wake.wait(timeout=max(1.0, sleep_for))
            _agent_wake.clear()

    finally:
        with _agent_lock:
            _agent_running = False
        emit("Agent thread exited", "error")


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# TIME PARSING
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
_TIME_RE = re.compile(r"""(?:
    (?:half\s+past|quarter\s+past|quarter\s+to)\s+\d{1,2}(?:\s*(?:am|pm))?
    |\d{1,2}:\d{2}\s*(?:am|pm)?
    |\d{1,2}\s+\d{2}\s*(?:am|pm)?
    |\d{1,2}\s*(?:am|pm)
    |\d{1,2}\s+o'?clock
    |morning|afternoon|evening|noon|midnight
    |after\s+lunch|before\s+lunch
    |after\s+\d{1,2}|before\s+\d{1,2}
)""", re.VERBOSE | re.IGNORECASE)

_TIME_HINTS = (
    "1 AM, 2 AM, 3 AM, 4 AM, 5 AM, 6 AM, 7 AM, 8 AM, 9 AM, 10 AM, 11 AM, "
    "1 PM, 2 PM, 3 PM, 4 PM, 5 PM, 6 PM, 7 PM, 8 PM, "
    "1:30 PM, 2:30 PM, 3:30 PM, 4:30 PM, 2:45 PM, 3:45 PM, "
    "half past 2, half past 3, quarter past 2, quarter to 5, "
    "morning, afternoon, evening, noon, yes, no, confirm, available"
)


def _has_time(text: str) -> bool:
    return bool(_TIME_RE.search(text.lower()))


def _words_to_digits(text: str) -> str:
    ones = {"one": "1", "two": "2", "three": "3", "four": "4", "five": "5",
            "six": "6", "seven": "7", "eight": "8", "nine": "9", "ten": "10",
            "eleven": "11", "twelve": "12"}
    tens = {"twenty": "20", "thirty": "30", "forty": "40", "fifty": "50"}
    t = text
    for tw, tv in tens.items():
        for ow, ov in ones.items():
            t = t.replace(f"{tw} {ow}", str(int(tv) + int(ov)))
        t = t.replace(tw, tv)
    for w, d in ones.items():
        t = re.sub(rf'\b{w}\b', d, t)
    return t


def _normalise_time_text(text: str) -> str:
    t = text.lower().strip()
    t = re.sub(r'\b(at|ate|around|about|by|from|since|approximately|nearly|almost|like)\b', ' ', t)
    t = re.sub(r'\s+', ' ', t).strip()
    t = re.sub(r'\b(\d{2})(\d{2})\s*(am|pm)\b',
               lambda m: f"{int(m.group(1))}:{m.group(2)} {m.group(3)}", t, flags=re.IGNORECASE)
    t = re.sub(r'\b([1-9])([0-5]\d)\s*(am|pm)\b',
               lambda m: f"{m.group(1)}:{m.group(2)} {m.group(3)}", t, flags=re.IGNORECASE)
    t = re.sub(r'\b(\d{1,2})\s+([0-5]\d)\s*(am|pm)\b',
               lambda m: f"{m.group(1)}:{m.group(2)} {m.group(3)}", t, flags=re.IGNORECASE)
    return t


def extract_time_string(speech: str) -> str:
    t = _words_to_digits(speech.lower().strip())
    t = _normalise_time_text(t)

    # Better regex for single times including "a.m."
    m = re.search(r'\d{1,2}(?::\d{2})?\s*(?:a\.?m\.?|p\.?m\.?)', t, re.IGNORECASE)
    if m:
        raw = m.group(0).strip()
        raw = re.sub(r'(\d)\s*(a\.?m\.?|p\.?m\.?)', lambda x: x.group(1) + ' ' + x.group(2).upper().replace('.', ''),
                     raw)
        raw = re.sub(r'\s+', ' ', raw)
        return raw.strip()
    return speech.strip()

def _clean_time_capture(raw: str) -> str:
    raw = raw.strip()
    raw = re.sub(r'(\d{1,2}:\d{2}\s*(?:am|pm))\s+.*$', r'\1', raw, flags=re.IGNORECASE)
    raw = re.sub(r'(\d{1,2}\s*(?:am|pm))\s+.*$', r'\1', raw, flags=re.IGNORECASE)
    raw = re.sub(r'\s+(to|till|until|and|or|at|the)\s*$', '', raw, flags=re.IGNORECASE)
    return raw.strip()


def extract_interval(speech: str):
    t = _words_to_digits(speech.lower().strip())
    t = _normalise_time_text(t)

    # Normalize a.m./p.m. dots before matching
    t = re.sub(r'a\.m\.?', 'am', t, flags=re.IGNORECASE)
    t = re.sub(r'p\.m\.?', 'pm', t, flags=re.IGNORECASE)
    t = re.sub(r'\s+', ' ', t).strip()

    _SEP = r'(?:to|till|until|tu|tew|toe|ta|too|-|–|2(?=\s*\d))'
    patterns = [
        rf'(\d{{1,2}}(?::\d{{2}})?\s*(?:am|pm)?)\s*{_SEP}\s*(\d{{1,2}}(?::\d{{2}})?\s*(?:am|pm)?)',
        r'between\s+(\d{1,2}(?::\d{2})?\s*(?:am|pm)?)\s+(?:and|to)\s+(\d{1,2}(?::\d{2})?\s*(?:am|pm)?)',
        rf'from\s+(\d{{1,2}}(?::\d{{2}})?\s*(?:am|pm)?)\s+{_SEP}\s+(\d{{1,2}}(?::\d{{2}})?\s*(?:am|pm)?)',
    ]
    for pat in patterns:
        m = re.search(pat, t, re.IGNORECASE)
        if m:
            s = _clean_time_capture(m.group(1))
            e = _clean_time_capture(m.group(2))
            # If start has AM/PM but end doesn't, copy suffix
            if re.search(r'(am|pm)', s, re.IGNORECASE) and not re.search(r'(am|pm)', e, re.IGNORECASE):
                suffix = re.search(r'(am|pm)', s, re.IGNORECASE).group(1)
                e = e + " " + suffix
            # If neither has AM/PM, infer PM for typical working hours (1-8)
            if not re.search(r'(am|pm)', s, re.IGNORECASE) and not re.search(r'(am|pm)', e, re.IGNORECASE):
                try:
                    sh = int(re.search(r'\d+', s).group())
                    if 1 <= sh <= 8:
                        s = s + " pm"
                        e = e + " pm"
                except Exception:
                    pass
            return s, e
    return None, None


def _seconds_to_target(tg: datetime, now: datetime) -> int:
    d = int((tg - now).total_seconds())
    if d > 60:
        return d
    return max(60, int((tg + timedelta(days=1) - now).total_seconds()))


def time_str_to_seconds_from_now(time_str: str) -> int:
    FALLBACK = 300
    try:
        t = time_str.upper().strip()
        now = datetime.now()
        for fmt in ("%I:%M %p", "%I:%M%p"):
            try:
                p = datetime.strptime(t, fmt)
                tg = now.replace(hour=p.hour, minute=p.minute, second=0, microsecond=0)
                return _seconds_to_target(tg, now)
            except ValueError:
                pass
        m24 = re.match(r'^(\d{1,2}):(\d{2})$', t)
        if m24:
            h, mn = int(m24.group(1)), int(m24.group(2))
            if 0 <= h <= 23 and 0 <= mn <= 59:
                tg = now.replace(hour=h, minute=mn, second=0, microsecond=0)
                return _seconds_to_target(tg, now)
        m = re.match(r'^(\d{1,2})\s+(\d{2})\s*(AM|PM)$', t)
        if m:
            h, mn, per = int(m.group(1)), int(m.group(2)), m.group(3)
            if per == "PM" and h != 12:
                h += 12
            elif per == "AM" and h == 12:
                h = 0
            tg = now.replace(hour=h, minute=mn, second=0, microsecond=0)
            return _seconds_to_target(tg, now)
        for fmt in ("%I %p", "%I%p"):
            try:
                p = datetime.strptime(t, fmt)
                tg = now.replace(hour=p.hour, minute=0, second=0, microsecond=0)
                return _seconds_to_target(tg, now)
            except ValueError:
                pass
        for word, hour in {"MORNING": 9, "NOON": 12, "AFTERNOON": 14, "EVENING": 17, "MIDNIGHT": 0}.items():
            if word in t:
                tg = now.replace(hour=hour, minute=0, second=0, microsecond=0)
                return _seconds_to_target(tg, now)
    except Exception:
        pass
    return FALLBACK


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# SPEECH INTENT CLASSIFIER
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def classify_speech(speech: str) -> str:
    if not speech:
        return "unclear"
    t = speech.lower().strip()
    t = re.sub(r'\b(um|uh|hmm|like|you know|actually|so)\b', '', t).strip()
    if not t:
        return "interrupt"

    if re.match(r'^(y|ya|yh|yep|yup|k|kk|acha|accha|thik|thik\s*hai|sahi)[\s.!?]*$', t):
        return "yes"
    if re.match(r'^(n|nah)[\s.!?]*$', t):
        return "no"

    interrupt_phrases = [
        "hold on", "one second", "one sec", "a second", "a moment", "just a moment", "just a sec",
        "i have a doubt", "i have a question", "i have a query", "have a doubt", "have a question",
        "have a query", "i want to ask", "can i ask", "let me ask", "something to ask",
        "want to know", "need to know", "before that", "before you continue", "before we proceed",
        "actually wait", "actually hold", "sorry interrupt", "sorry to interrupt", "quick question",
        "quick doubt", "one doubt", "tell me one thing", "ek second", "excuse me", "pardon me",
    ]
    if any(w in t for w in interrupt_phrases):
        return "interrupt"
    if re.search(r'\b(wait|hold|stop|pause|hey|hello)\b', t):
        return "interrupt"

    if any(w in t for w in ["can't hear", "cannot hear", "cant hear", "not able to hear",
                             "bad connection", "breaking up", "speak up", "louder",
                             "not clear", "say again", "repeat that"]):
        return "cant_hear"
    if any(w in t for w in ["who is this", "who's calling", "who are you", "which college",
                             "where are you calling from", "what is this about"]):
        return "who_is_calling"
    if any(w in t for w in ["automated", "robot", "bot", "recorded", "machine",
                             "real person", "is this a person", "artificial", "ai call"]):
        return "is_automated"
    if any(w in t for w in ["why", "what is the purpose", "what is the reason",
                             "why are you conducting", "why mock", "what is the benefit"]):
        return "q_purpose"
    if any(w in t for w in ["how long", "duration", "how many hours", "how many minutes",
                             "how much time", "length of"]):
        return "q_duration"
    if any(w in t for w in ["how many days", "which days", "which date", "what date",
                             "when is it", "schedule", "start time", "when does it start"]):
        return "q_days"
    if any(w in t for w in ["end time", "last session", "closing time", "latest time",
                             "how late", "when does it end", "until what time"]):
        return "q_end_time"
    if any(w in t for w in ["how many students", "number of students", "how many candidates",
                             "how many people", "student count", "batch size"]):
        return "q_students"
    if any(w in t for w in ["which department", "what department", "which branch",
                             "which stream", "what branch", "which course"]):
        return "q_department"
    if any(w in t for w in ["what is my role", "what do i do", "what should i do",
                             "my responsibility", "panelist", "interviewer role"]):
        return "q_role"
    if any(w in t for w in ["who should i contact", "contact person", "coordinator",
                             "who to call", "point of contact"]):
        return "q_contact"
    if any(w in t for w in ["slow down", "slowly", "speak slowly", "too fast", "more slowly",
                             "dhire", "dhire bolo", "thoda dhire", "aaram se",
                             "samajh nahi", "dobara bolo", "phir bolo", "ek baar aur"]):
        return "speak_slower"
    if any(w in t for w in ["not free today", "not available today", "busy today", "not today",
                             "i am not free", "i'm not free", "i am not available",
                             "cannot today", "can't today", "not possible today",
                             "no time today", "aaj nahi", "aaj free nahi", "aaj busy"]):
        return "not_free_today"
    if any(w in t for w in ["tomorrow", "next week", "another day", "maybe tomorrow",
                             "call tomorrow", "call me tomorrow", "call back tomorrow"]):
        return "tomorrow"

    _cb_words = ["call me later", "call me back", "call back", "call after", "call again",
                 "call at", "call mi", "call me", "in a meeting", "in meeting",
                 "busy right now", "in class", "teaching", "lecturing",
                 "not a good time", "bad time", "in the middle", "can you call",
                 "call later", "later", "busy"]
    _has_cb = any(w in t for w in _cb_words)
    t_digit = _words_to_digits(t)
    t_norm = _normalise_time_text(t_digit)
    if _has_cb and (_has_time(t_norm) or _has_time(t_digit)):
        return "time_given"
    if _has_cb:
        return "call_back_later"

    if any(w in t for w in ["not interested", "don't want", "do not want", "refuse",
                             "no thank you", "no thanks", "please don't call",
                             "remove my number", "don't call again", "not willing"]):
        return "not_interested"
    if any(w in t for w in ["all day", "any time", "anytime", "flexible", "free all day",
                             "available all day", "whole day", "entire day", "free today",
                             "no specific", "whenever", "you decide", "up to you"]):
        return "available_all_day"
    if _has_time(t_norm):
        return "time_given"
    if any(w in t for w in ["not available", "can't make it", "cannot make it",
                             "unavailable", "not free", "not possible", "negative",
                             "won't be", "will not be"]):
        return "no"
    if re.match(r'^(no[,\s.!]*)+[\s.!]*$', t):
        return "no"
    if re.match(r'^(nope|nah)[\s.!]*$', t):
        return "no"
    if any(w in t for w in ["yes", "yeah", "sure", "okay", "ok", "correct", "right",
                             "confirm", "absolutely", "definitely", "of course", "yep",
                             "speaking", "this is", "i am", "myself", "that's me",
                             "han", "haan", "ha", "ji", "bilkul", "theek hai", "acha", "accha"]):
        return "yes"
    if any(w in t for w in ["nahi", "nahin", "nhi", "na", "naa", "nope", "matt", "mat",
                             "bilkul nahi"]):
        return "no"
    if any(w in t for w in ["abhi nahi", "abhi busy", "free nahi", "baad mein",
                             "baad me", "phir bulao", "kal bulao", "kal call"]):
        return "call_back_later"
    if any(w in t for w in ["kal", "kal baat", "kal free", "parso"]):
        return "tomorrow"
    return "unclear"


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# CAMPAIGN FAQ
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def build_campaign_answer(intent: str, info: dict) -> str:
    answers = {
        "q_purpose":    f"{info.get('purpose','')} {info.get('extra_note','')}",
        "q_duration":   info.get("duration", "Each session is about 45 minutes."),
        "q_days":       f"{info.get('num_days','')} days. Sessions from "
                        f"{info.get('start_time','9 AM')} to {info.get('end_time','5 PM')}.",
        "q_end_time":   f"Sessions are scheduled up to {info.get('end_time','5 PM')}.",
        "q_students":   f"{info.get('num_students','Around 10 to 15 students')} per panelist. "
                        f"{info.get('department','')}",
        "q_department": info.get("department", "Students are from the engineering department."),
        "q_role":       info.get("panelist_role", "You will be the interviewer."),
        "q_contact":    f"You can reach {info.get('contact_person','our coordinator')} for queries.",
    }
    return answers.get(intent, "")


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# GEMINI AI ENHANCEMENT
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
GEMINI_SYSTEM = """
You are a voice assistant for a college placement cell on a LIVE PHONE CALL.
Rewrite the given script to sound warm and natural — as a real coordinator would speak.
Rules: max 3 sentences, same meaning, warm tone, return ONLY spoken text, no JSON.
""".strip()


def _gemini_worker():
    global _gemini_last_call, _gemini_working_model
    while True:
        try:
            item = _gemini_q.get(timeout=60)
        except queue.Empty:
            continue
        if item is None:
            break
        scripted_text, slot_name, payload, result_event, result_box = item
        if result_event.is_set():
            _gemini_q.task_done()
            continue
        models_to_try = ([_gemini_working_model] + GEMINI_MODELS if _gemini_working_model else GEMINI_MODELS)
        gap = time.time() - _gemini_last_call
        sleep_for = min(max(0.0, GEMINI_MIN_GAP - gap), max(0.0, GEMINI_MAX_WAIT - 3.0))
        if sleep_for > 0:
            time.sleep(sleep_for)
        if result_event.is_set():
            _gemini_q.task_done()
            continue
        _gemini_last_call = time.time()
        result = scripted_text
        for model in models_to_try:
            url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
            try:
                r = requests.post(f"{url}?key={GEMINI_KEY}", json=payload, timeout=8)
                if r.status_code == 429:
                    if not result_event.is_set():
                        result_box.append(scripted_text)
                        result_event.set()
                    time.sleep(GEMINI_429_BACKOFF)
                    _gemini_last_call = time.time()
                    break
                if r.status_code == 404:
                    continue
                r.raise_for_status()
                enhanced = r.json()["candidates"][0]["content"]["parts"][0]["text"].strip()
                if not enhanced.startswith("{") and len(enhanced) <= 500:
                    if _gemini_working_model != model:
                        _gemini_working_model = model
                        emit(f"Gemini model locked: {model}", "success")
                    result = enhanced
                break
            except Exception as e:
                emit(f"Gemini [{model}]: {e}", "warn")
        if not result_event.is_set():
            result_box.append(result)
            result_event.set()
        _gemini_q.task_done()


threading.Thread(target=_gemini_worker, daemon=True, name="GeminiWorker").start()


def gemini_enhance(scripted_text: str, slot: dict, history: list) -> str:
    if not GEMINI_KEY or len(scripted_text.strip()) < GEMINI_SKIP_SHORT:
        return scripted_text
    if _gemini_q.qsize() > 3:
        return scripted_text
    context = (f"Name: {slot['name']}\nHistory: {json.dumps(history[-4:])}\n\nScript:\n{scripted_text}")
    payload = {
        "contents": [{"parts": [{"text": GEMINI_SYSTEM + "\n\n" + context}]}],
        "generationConfig": {"temperature": 0.4, "maxOutputTokens": 200},
    }
    result_event = threading.Event()
    result_box = []
    _gemini_q.put((scripted_text, slot["name"], payload, result_event, result_box))
    if result_event.wait(timeout=GEMINI_MAX_WAIT):
        return result_box[0] if result_box else scripted_text
    result_event.set()
    return scripted_text


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# TWIML HELPERS
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
PAUSE_SEP = "|||PAUSE|||"


def _escape(s: str) -> str:
    return _saxutils.escape(str(s))


def _build_say_inner(text: str, slow: bool = False) -> str:
    if PAUSE_SEP in text:
        parts = text.split(PAUSE_SEP, 1)
        return (f'<Say voice="{_escape(VOICE)}">{_escape(parts[0].strip())}</Say>'
                f'<Pause length="1"/>'
                f'<Say voice="{_escape(VOICE)}">{_escape(parts[1].strip())}</Say>')
    if slow:
        words = text.strip().split()
        ssml_body = '<break time="300ms"/>'.join(_escape(w) for w in words)
        return f'<Say voice="{_escape(VOICE)}" language="en-IN">{ssml_body}</Say>'
    return f'<Say voice="{_escape(VOICE)}">{_escape(text)}</Say>'


def say_then_listen(vr, text: str, action_url: str, silence_url: str,
                    timeout: int = 7, for_time: bool = False, slow: bool = False) -> None:
    inner = _build_say_inner(text, slow=slow)
    spt = "3" if for_time else "auto"
    hints = f' hints="{_escape(_TIME_HINTS)}"' if for_time else ""
    smodel = f' speechModel="{DEEPGRAM_MODEL}"' if DEEPGRAM_MODEL else ""
    gather = (f'<Gather input="speech" action="{_escape(action_url)}" method="POST"'
              f' timeout="{timeout}" speechTimeout="{spt}" language="en-IN"'
              f'{smodel} interrupt="true"{hints}>{inner}</Gather>')
    vr._interrupt_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>'
        f'<Response>{gather}<Redirect>{_escape(silence_url)}</Redirect></Response>'
    )


def xml_response(vr) -> Response:
    raw = getattr(vr, "_interrupt_xml", None)
    if raw and isinstance(raw, str):
        return Response(raw, mimetype="text/xml")
    xml = str(vr)
    if not xml.strip():
        xml = '<?xml version="1.0" encoding="UTF-8"?><Response><Hangup/></Response>'
    return Response(xml, mimetype="text/xml")


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# SHARED VOICE HELPERS
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def _say_enhanced(vr, scripted: str, slot, slot_id: int,
                  action_url: str, silence_url: str,
                  for_time: bool = False, timeout: int = 8,
                  hangup: bool = False, use_gemini: bool = True,
                  slow: bool = False, slot_type: str = "faculty"):
    history = get_history(slot_id, slot_type)
    enhanced = gemini_enhance(scripted, slot, history) if (use_gemini and not hangup) else scripted
    add_message(slot_id, "assistant", enhanced, slot_type)
    if hangup:
        vr.say(enhanced, voice=VOICE)
        vr.hangup()
    else:
        say_then_listen(vr, enhanced, action_url, silence_url,
                        timeout=timeout, for_time=for_time, slow=slow)


def _handle_faq(vr, intent: str, slot, slot_id: int,
                return_action: str, return_silence: str, return_prompt: str,
                for_time: bool = False, timeout: int = 9) -> bool:
    answer = build_campaign_answer(intent, get_campaign_info())
    if not answer:
        return False
    _say_enhanced(vr, f"{answer}{PAUSE_SEP}{return_prompt}", slot, slot_id,
                  return_action, return_silence, for_time=for_time, timeout=timeout)
    return True


def _handle_interrupt(vr, slot, slot_id: int, return_action: str, return_silence: str,
                      for_time: bool = False, timeout: int = 10, slot_type: str = "faculty"):
    _say_enhanced(vr, random.choice([
        "Of course! Please go ahead, I am listening.",
        "Sure, please go ahead.",
        "Absolutely, feel free to ask.",
        "Of course, what would you like to know?",
        "Yes, please go ahead.",
    ]), slot, slot_id, return_action, return_silence,
        for_time=for_time, timeout=timeout, slot_type=slot_type)


def _handle_call_back_later(vr, slot_id: int, slot, speech: str):
    t_digit = _words_to_digits(speech.lower())
    t_norm = _normalise_time_text(t_digit)
    time_in_speech = extract_time_string(speech) if (_has_time(t_norm) or _has_time(t_digit)) else None
    if time_in_speech and time_in_speech.lower().startswith("after "):
        am = re.match(r'after\s+(\d{1,2})(?:\s*(am|pm))?', time_in_speech, re.IGNORECASE)
        if am:
            h = int(am.group(1))
            per = (am.group(2) or "").upper()
            if per == "PM" and h != 12:
                h += 12
            elif per == "AM" and h == 12:
                h = 0
            elif not per and h < 8:
                h += 12
            target = datetime.now().replace(hour=h, minute=30, second=0, microsecond=0)
            time_in_speech = _hhmm_to_display(target.strftime("%H:%M"))
    if time_in_speech:
        delay = max(time_str_to_seconds_from_now(time_in_speech), 60)
        update_slot(slot_id, status="callback_ack")
        _release_lock(slot_id)
        scripted = (f"Absolutely, Professor {slot['name']}! "
                    f"We will call you back at {time_in_speech}. "
                    "Looking forward to speaking with you. Goodbye!")
        add_message(slot_id, "assistant", scripted)
        vr.say(scripted, voice=VOICE)
        vr.hangup()
        schedule_callback(slot_id, slot, time_in_speech, delay)
    else:
        CB = f"{NGROK_URL}/voice/handle_callback_time?slot_id={slot_id}"
        SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=callback_time"
        _say_enhanced(vr,
                      f"Of course, Professor {slot['name']}, no problem! "
                      "What time today would be convenient for us to call you back? "
                      "You can say something like 3 PM, 4:30 PM, or after lunch.",
                      slot, slot_id, CB, SI, for_time=True, timeout=12)


def _handle_not_free_today(vr, slot_id: int, slot):
    update_slot(slot_id, status="not_free_today_ack")
    _release_lock(slot_id)
    schedule_next_day(slot_id, slot, reason="not-free-today")
    scripted = (f"No problem at all, Professor {slot['name']}. "
                "We will call you again tomorrow morning. "
                "Thank you and have a wonderful day!")
    add_message(slot_id, "assistant", scripted)
    vr.say(scripted, voice=VOICE)
    vr.hangup()


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# FACULTY SILENCE HANDLER
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
_SIL_ACTION = {
    "identity":         "/voice/verify_identity",
    "interval":         "/voice/handle_interval",
    "capacity":         "/voice/handle_capacity",
    "confirm_interval": "/voice/confirm_interval",
    "time_warning":     "/voice/handle_time_warning",
    "time":             "/voice/handle_time",
    "callback_time":    "/voice/handle_callback_time",
    "confirm":          "/voice/confirm",
}


@app.route("/voice/silence", methods=["GET", "POST"])
def silence_handler():
    slot_id = request.args.get("slot_id")
    step = request.args.get("step", "identity")
    slot = get_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("Thank you.", voice=VOICE)
        return xml_response(vr)
    sc = (slot["silence_count"] or 0) + 1
    update_slot(slot_id, silence_count=sc)
    if sc <= MAX_SIL_RETRY:
        booked = slot["booked_time"] or "the time you mentioned"
        prompts = {
            "identity":         f"I'm sorry, I didn't hear you. Am I speaking with Professor {slot['name']}?",
            "interval":         "I didn't catch that. What time are you available today? "
                                "For example, 3 PM to 5 PM.",
            "capacity":         "I missed that. How many students can you interview in that slot?",
            "confirm_interval": "I didn't catch that. Do you have another available slot today? Say YES or NO.",
            "time_warning":     "I didn't catch that. Please say EXTEND or PROCEED.",
            "time":             "I didn't catch that. What time are you free today?",
            "callback_time":    "I missed that. What time today should we call you back?",
            "confirm":          f"I missed that. Your slot is {booked}. Say YES or NO.",
        }
        prompt = prompts.get(step, f"I didn't hear you. Am I speaking with Professor {slot['name']}?")
        action = f"{NGROK_URL}{_SIL_ACTION.get(step, '/voice/verify_identity')}?slot_id={slot_id}"
        sil = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step={step}"
        is_t = step in ("time", "callback_time", "interval")
        say_then_listen(vr, prompt, action, sil, timeout=12 if is_t else 8, for_time=is_t)
    else:
        vr.say("We couldn't hear you. We will try again shortly. Thank you.", voice=VOICE)
        vr.hangup()
        update_slot(slot_id, silence_count=0)
        handle_hangup(slot_id, get_slot(slot_id))
    return xml_response(vr)


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# STUDENT SILENCE HANDLER
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
@app.route("/voice/student_silence", methods=["GET", "POST"])
def student_silence_handler():
    slot_id = request.args.get("slot_id")
    step = request.args.get("step", "identity")
    slot = get_student_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("Thank you.", voice=VOICE)
        return xml_response(vr)
    sc = (slot["silence_count"] or 0) + 1
    update_student_slot(slot_id, silence_count=sc)
    if sc <= MAX_SIL_RETRY:
        prompts = {
            "identity":  f"I didn't hear you. Am I speaking with {slot['name']}?",
            "time":      "I didn't catch that. What time are you available for your interview today?",
            "confirm":   "I missed that. Please say YES to confirm your slot or NO to change.",
            "pick_slot": "I didn't catch that. Which time slot works best for you?",
        }
        actions = {
            "identity":  f"{NGROK_URL}/voice/student_verify?slot_id={slot_id}",
            "time":      f"{NGROK_URL}/voice/student_handle_time?slot_id={slot_id}",
            "confirm":   f"{NGROK_URL}/voice/student_confirm?slot_id={slot_id}",
            "pick_slot": f"{NGROK_URL}/voice/student_pick_slot?slot_id={slot_id}",
        }
        prompt = prompts.get(step, f"I didn't hear you. Am I speaking with {slot['name']}?")
        action = actions.get(step, f"{NGROK_URL}/voice/student_verify?slot_id={slot_id}")
        sil = f"{NGROK_URL}/voice/student_silence?slot_id={slot_id}&step={step}"
        is_t = step in ("time", "pick_slot")
        say_then_listen(vr, prompt, action, sil, timeout=12 if is_t else 8, for_time=is_t)
    else:
        vr.say("We couldn't hear you. We will try again shortly. Thank you.", voice=VOICE)
        vr.hangup()
        update_student_slot(slot_id, silence_count=0)
        handle_student_hangup(slot_id, get_student_slot(slot_id))
    return xml_response(vr)


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# FACULTY VOICE FLOW
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
@app.route("/voice/greet", methods=["GET", "POST"])
def voice_greet():
    slot_id = request.args.get("slot_id")
    slot = get_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("Sorry, something went wrong.", voice=VOICE)
        return xml_response(vr)
    update_slot(slot_id, silence_count=0)
    greeting = f"Hello! Good day. Am I speaking with Professor {slot['name']}? Please say YES or NO."
    add_message(slot_id, "assistant", greeting)
    say_then_listen(vr, greeting,
                    action_url=f"{NGROK_URL}/voice/verify_identity?slot_id={slot_id}",
                    silence_url=f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=identity",
                    timeout=8)
    return xml_response(vr)


@app.route("/voice/verify_identity", methods=["POST"])
def verify_identity():
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        return xml_response(vr)
    add_message(slot_id, "user", speech or "(silence)")
    update_slot(slot_id, raw_speech=speech or "(no speech)")
    intent = classify_speech(speech)
    is_recall = slot.get("is_urgent_recall", 0)
    emit(f"[{slot['name']}] '{speech}' → {intent} [identity]", "info")

    URL = f"{NGROK_URL}/voice/verify_identity?slot_id={slot_id}"
    SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=identity"
    INT_URL = f"{NGROK_URL}/voice/handle_interval?slot_id={slot_id}"
    INT_SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=interval"

    if intent == "interrupt":
        _handle_interrupt(vr, slot, slot_id, URL, SI)
    elif intent.startswith("q_"):
        _handle_faq(vr, intent, slot, slot_id, URL, SI,
                    return_prompt=f"Am I speaking with Professor {slot['name']}? Please say YES or NO.")
    elif intent == "cant_hear":
        msg = (f"I apologize. This is the placement cell calling. "
               f"Am I speaking with Professor {slot['name']}? Please say YES or NO.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, URL, SI, timeout=8)
    elif intent == "who_is_calling":
        info = get_campaign_info()
        msg = (f"We are calling from {info.get('college_name','our college')} placement cell "
               f"about mock interviews for our students. "
               f"Am I speaking with Professor {slot['name']}?")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, URL, SI, timeout=8)
    elif intent == "is_automated":
        msg = (f"Yes, this is an automated assistant from the placement cell. "
               f"Am I speaking with Professor {slot['name']}?")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, URL, SI, timeout=8)
    elif intent == "speak_slower":
        msg = f"Of course. Am I speaking with Professor {slot['name']}?"
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, URL, SI, timeout=9, slow=True)
    elif intent in ("not_free_today", "tomorrow"):
        _handle_not_free_today(vr, slot_id, slot)
    elif intent == "call_back_later":
        _handle_call_back_later(vr, slot_id, slot, speech)
    elif intent == "not_interested":
        update_slot(slot_id, status="declined")
        msg = "We sincerely apologize for the disturbance. We will not call again. Have a wonderful day."
        add_message(slot_id, "assistant", msg)
        vr.say(msg, voice=VOICE)
        vr.hangup()
    elif intent == "yes":
        update_slot(slot_id, silence_count=0)
        info = get_campaign_info()
        college = info.get("college_name", "our college")
        camp_start = info.get("start_time", "9 AM")
        camp_end = info.get("end_time", "5 PM")
        if is_recall:
            msg = (f"Thank you, Professor {slot['name']}! "
                   f"We urgently need panelists for today's mock interviews. "
                   f"Our sessions run from {camp_start} to {camp_end}. "
                   f"Could you tell us your available time interval? "
                   f"For example, 3 PM to 5 PM.")
        else:
            msg = (f"Thank you, Professor {slot['name']}! "
                   f"This is the placement cell from {college} "
                   f"calling about mock interviews for our final year students. "
                   f"Sessions are from {camp_start} to {camp_end}. "
                   f"Could you tell us your available time interval today? "
                   f"For example, 3 PM to 5 PM.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, INT_URL, INT_SI, for_time=True, timeout=14)
    elif intent == "no":
        # === NEW LOGIC: Wrong person → only 1 retry after 5 min ===
        wpc = (slot.get("wrong_person_count") or 0) + 1
        update_slot(slot_id, wrong_person_count=wpc)

        if wpc == 1:
            # First "No" → retry once after 5 minutes, do NOT mark no_answer yet
            _release_lock(slot_id)
            update_slot(slot_id, status="retrying", silence_count=0, retry_locked_until=None)
            ok = schedule_call(slot_id, 300, label="wrong-person-retry-1")  # 5 minutes
            if ok:
                emit(f"{slot['name']} said NO (wrong person). Scheduling 1 retry in 5 minutes.", "warn")
            msg = "We are sorry to have disturbed you. We will try again shortly. Have a good day."
        else:
            # Second "No" → treat as final no_answer
            update_slot(slot_id, status="no_answer", wrong_person_count=wpc)
            msg = "We are sorry to have disturbed you. Have a good day."
            emit(f"{slot['name']} said NO twice → marked as no_answer.", "warn")

        add_message(slot_id, "assistant", msg)
        vr.say(msg, voice=VOICE)
        vr.hangup()
    else:
        msg = (f"I'm sorry, I didn't catch that. "
               f"Am I speaking with Professor {slot['name']}? "
               f"Please say YES or NO.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, URL, SI, timeout=9)
    return xml_response(vr)


@app.route("/voice/handle_interval", methods=["POST"])
def handle_interval():
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        return xml_response(vr)
    add_message(slot_id, "user", speech or "(silence)")
    update_slot(slot_id, raw_speech=speech or "(no speech)")
    intent = classify_speech(speech)
    emit(f"[{slot['name']}] '{speech}' → {intent} [interval]", "info")

    URL = f"{NGROK_URL}/voice/handle_interval?slot_id={slot_id}"
    SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=interval"
    CAP_URL = f"{NGROK_URL}/voice/handle_capacity?slot_id={slot_id}"
    CAP_SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=capacity"
    info = get_campaign_info()
    camp_start = info.get("start_time", "9 AM")
    camp_end = info.get("end_time", "5 PM")
    RE_ASK = f"Could you tell us your available time interval today, Professor {slot['name']}? E.g. 3 PM to 5 PM."

    if intent == "interrupt":
        _handle_interrupt(vr, slot, slot_id, URL, SI, for_time=True, timeout=12)
    elif intent.startswith("q_"):
        _handle_faq(vr, intent, slot, slot_id, URL, SI, return_prompt=RE_ASK, for_time=True, timeout=12)
    elif intent in ("not_free_today", "tomorrow"):
        _handle_not_free_today(vr, slot_id, slot)
    elif intent == "call_back_later":
        _handle_call_back_later(vr, slot_id, slot, speech)
    elif intent == "not_interested":
        update_slot(slot_id, status="declined")
        _say_enhanced(vr, "We understand. Thank you and have a wonderful day.", slot, slot_id, URL, SI, hangup=True)
    elif intent == "speak_slower":
        msg = (f"Of course. What time interval are you available today, Professor {slot['name']}? "
               f"Please say a start and end time.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, URL, SI, for_time=True, timeout=14, slow=True)
    else:
        start_raw, end_raw = extract_interval(speech)
        if not start_raw or not end_raw:
            msg = (f"I need a start and end time, Professor {slot['name']}. "
                   f"For example, '3 PM to 5 PM'. Sessions run from {camp_start} to {camp_end}.")
            add_message(slot_id, "assistant", msg)
            say_then_listen(vr, msg, URL, SI, for_time=True, timeout=14)
            return xml_response(vr)
        start_hhmm = _parse_hhmm(start_raw)
        end_hhmm = _parse_hhmm(end_raw)
        if not start_hhmm or not end_hhmm:
            msg = (f"I didn't catch those times clearly, Professor {slot['name']}. "
                   f"Could you say your start and end time? E.g. 2 PM to 4 PM.")
            add_message(slot_id, "assistant", msg)
            say_then_listen(vr, msg, URL, SI, for_time=True, timeout=14)
            return xml_response(vr)
        if start_hhmm >= end_hhmm:
            msg = (f"The start time {_hhmm_to_display(start_hhmm)} should be before "
                   f"the end time {_hhmm_to_display(end_hhmm)}. Could you give a valid interval?")
            add_message(slot_id, "assistant", msg)
            say_then_listen(vr, msg, URL, SI, for_time=True, timeout=14)
            return xml_response(vr)
        if not interval_within_campaign(start_hhmm, end_hhmm):
            msg = (f"Our mock interviews are scheduled from {camp_start} to {camp_end} today. "
                   f"Could you give a time within that window?")
            add_message(slot_id, "assistant", msg)
            say_then_listen(vr, msg, URL, SI, for_time=True, timeout=14)
            return xml_response(vr)
        max_cap = calc_max_capacity(start_hhmm, end_hhmm)
        start_disp = _hhmm_to_display(start_hhmm)
        end_disp = _hhmm_to_display(end_hhmm)
        update_slot(slot_id, booked_time=json.dumps({"start": start_hhmm, "end": end_hhmm}),
                    silence_count=0)
        session_min = get_session_duration()
        msg = (f"Got it — {start_disp} to {end_disp}! "
               f"Each student takes about {session_min} minutes. "
               f"Roughly how many students are you comfortable taking? "
               f"You can fit up to {max_cap}.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, CAP_URL, CAP_SI, timeout=10)
    return xml_response(vr)


@app.route("/voice/handle_capacity", methods=["POST"])
def handle_capacity():
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        return xml_response(vr)
    add_message(slot_id, "user", speech or "(silence)")
    intent = classify_speech(speech)
    emit(f"[{slot['name']}] '{speech}' → {intent} [capacity]", "info")

    CAP_URL = f"{NGROK_URL}/voice/handle_capacity?slot_id={slot_id}"
    CAP_SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=capacity"
    INT_URL = f"{NGROK_URL}/voice/handle_interval?slot_id={slot_id}"
    INT_SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=interval"

    try:
        iv_data = json.loads(slot.get("booked_time") or "{}")
        start_hhmm = iv_data.get("start", "")
        end_hhmm = iv_data.get("end", "")
    except Exception:
        start_hhmm = end_hhmm = ""
    if not start_hhmm:
        msg = "I need your time interval again. What time are you available today?"
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, INT_URL, INT_SI, for_time=True, timeout=14)
        return xml_response(vr)

    max_cap = calc_max_capacity(start_hhmm, end_hhmm)
    if intent == "interrupt":
        _handle_interrupt(vr, slot, slot_id, CAP_URL, CAP_SI, timeout=10)
        return xml_response(vr)
    if intent.startswith("q_"):
        _handle_faq(vr, intent, slot, slot_id, CAP_URL, CAP_SI,
                    return_prompt=f"How many students can you interview, Professor {slot['name']}?",
                    timeout=10)
        return xml_response(vr)

    t_digit = _words_to_digits(speech.lower())
    num_match = re.search(r'\b(\d+)\b', t_digit)
    capacity = int(num_match.group(1)) if num_match else None

    if capacity is None:
        if intent in ("yes", "available_all_day") or any(
                w in speech.lower() for w in ["all", "maximum", "as many", "everyone", "whatever"]):
            capacity = max_cap
        elif intent in ("not_free_today", "tomorrow"):
            _handle_not_free_today(vr, slot_id, slot)
            return xml_response(vr)
        elif intent == "not_interested":
            update_slot(slot_id, status="declined")
            _say_enhanced(vr, "We understand. Thank you and have a great day.",
                          slot, slot_id, CAP_URL, CAP_SI, hangup=True)
            return xml_response(vr)
        elif intent == "call_back_later":
            _handle_call_back_later(vr, slot_id, slot, speech)
            return xml_response(vr)
        else:
            session_min = get_session_duration()
            msg = (f"Sorry, I didn't catch that. Each student is about {session_min} minutes — "
                   f"how many students would you like to take?")
            add_message(slot_id, "assistant", msg)
            say_then_listen(vr, msg, CAP_URL, CAP_SI, timeout=10)
            return xml_response(vr)

    capacity = min(max(1, capacity), 20)
    session_min = get_session_duration()
    avail_min = interval_minutes(start_hhmm, end_hhmm)
    needed_min = capacity * session_min
    start_disp = _hhmm_to_display(start_hhmm)
    end_disp = _hhmm_to_display(end_hhmm)

    if needed_min > avail_min:
        fits = max_cap
        needed_end = add_minutes_to_hhmm(start_hhmm, needed_min)
        needed_end_dp = _hhmm_to_display(needed_end)
        update_slot(slot_id, booked_time=json.dumps({
            "start": start_hhmm, "end": end_hhmm,
            "req_cap": capacity, "fits_cap": fits}), silence_count=0)
        warn_msg = (
            f"Just a note, Professor {slot['name']} — "
            f"your slot from {start_disp} to {end_disp} is {avail_min} minutes, "
            f"which fits {fits} student{'s' if fits != 1 else ''} at {session_min} minutes each. "
            f"For {capacity} students, we'd need until {needed_end_dp}. "
            f"Say EXTEND to go until {needed_end_dp}, or PROCEED for {fits} students."
        )
        add_message(slot_id, "assistant", warn_msg)
        say_then_listen(vr, warn_msg,
                        f"{NGROK_URL}/voice/handle_time_warning?slot_id={slot_id}",
                        f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=time_warning",
                        timeout=12)
        return xml_response(vr)

    _save_and_confirm_capacity(vr, slot_id, slot, start_hhmm, end_hhmm,
                               capacity, start_disp, end_disp)
    return xml_response(vr)


def _save_and_confirm_capacity(vr, slot_id: int, slot: dict,
                                start_hhmm: str, end_hhmm: str, capacity: int,
                                start_disp: str, end_disp: str):
    """
    Save this interval (merging with any previously confirmed intervals for this
    faculty+day) and ask if they have additional slots.
    """
    drive_day = slot.get("drive_day") or 1
    faculty_id = slot["faculty_id"]

    save_faculty_intervals(faculty_id, drive_day,
                           [{"start": start_hhmm, "end": end_hhmm, "capacity": capacity}])

    # Reload merged intervals to report back accurately using LIVE remaining
    merged_ivs = get_faculty_intervals(faculty_id, drive_day)
    iv_speech = intervals_to_speech(merged_ivs) if merged_ivs else f"{start_disp} to {end_disp}"
    total_capacity = sum(iv["capacity"] for iv in merged_ivs)

    update_slot(slot_id, status="confirming", silence_count=0,
                booked_time=iv_speech)
    session_min = get_session_duration()
    emit(f"[{slot['name']}] Interval saved+merged: {iv_speech}, total cap={total_capacity}", "success")

    conf_msg = (f"Perfect! So you're available {iv_speech}. "
                f"Do you have any other available time slot today? Say YES or NO.")
    add_message(slot_id, "assistant", conf_msg)
    say_then_listen(vr, conf_msg,
                    f"{NGROK_URL}/voice/confirm_interval?slot_id={slot_id}",
                    f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=confirm_interval",
                    timeout=9)


@app.route("/voice/handle_time_warning", methods=["POST"])
def handle_time_warning():
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        vr.hangup()
        return xml_response(vr)
    add_message(slot_id, "user", speech or "(silence)")
    intent = classify_speech(speech)
    emit(f"[{slot['name']}] '{speech}' → {intent} [time_warning]", "info")

    WRN_URL = f"{NGROK_URL}/voice/handle_time_warning?slot_id={slot_id}"
    WRN_SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=time_warning"
    INT_URL = f"{NGROK_URL}/voice/handle_interval?slot_id={slot_id}"
    INT_SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=interval"

    try:
        iv_data = json.loads(slot.get("booked_time") or "{}")
        start_hhmm = iv_data.get("start", "")
        end_hhmm = iv_data.get("end", "")
        req_cap = iv_data.get("req_cap", 1)
        fits_cap = iv_data.get("fits_cap", 1)
    except Exception:
        start_hhmm = end_hhmm = ""
        req_cap = fits_cap = 1
    if not start_hhmm:
        msg = "I need your time interval again. What time are you available today?"
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, INT_URL, INT_SI, for_time=True, timeout=14)
        return xml_response(vr)

    session_min = get_session_duration()
    needed_end = add_minutes_to_hhmm(start_hhmm, req_cap * session_min)
    needed_end_dp = _hhmm_to_display(needed_end)
    start_disp = _hhmm_to_display(start_hhmm)
    end_disp = _hhmm_to_display(end_hhmm)
    t_lower = speech.lower().strip()

    if intent == "interrupt":
        _handle_interrupt(vr, slot, slot_id, WRN_URL, WRN_SI, timeout=12)
        return xml_response(vr)
    if intent.startswith("q_"):
        re_ask = (f"Please say EXTEND to stretch your slot to {needed_end_dp}, "
                  f"or PROCEED to continue with {fits_cap} student{'s' if fits_cap != 1 else ''}.")
        _handle_faq(vr, intent, slot, slot_id, WRN_URL, WRN_SI, return_prompt=re_ask, timeout=12)
        return xml_response(vr)

    extend_words = ["extend", "stretch", "push", "later", "further", "more time",
                    "sure", "yes", "ok", "okay", "fine", "alright",
                    "haan", "ha", "bilkul", "theek hai", "acha"]
    proceed_words = ["proceed", "fewer", "less", "only", "that's fine", "that's ok",
                     "go ahead", "continue", "no extend", "don't extend", "same"]

    is_extend = any(w in t_lower for w in extend_words)
    is_proceed = any(w in t_lower for w in proceed_words)
    if intent == "no":
        is_extend, is_proceed = False, True
    if intent == "yes" and not is_proceed:
        is_extend = True

    if extract_interval(speech) != (None, None):
        msg = (f"Let me re-check your new time, Professor {slot['name']}. "
               f"Please say your interval again, e.g. 2 PM to 5 PM.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, INT_URL, INT_SI, for_time=True, timeout=14)
        return xml_response(vr)

    if is_extend:
        camp_start, camp_end = get_campaign_hours()
        if needed_end > camp_end:
            camp_end_dp = _hhmm_to_display(camp_end)
            max_fits = calc_max_capacity(start_hhmm, camp_end)
            if max_fits < req_cap:
                msg = (f"Our sessions wrap up at {camp_end_dp}, Professor {slot['name']}. "
                       f"From {start_disp} we can fit {max_fits} student{'s' if max_fits != 1 else ''}. "
                       f"Should we go ahead with {max_fits}? Say YES or NO.")
                add_message(slot_id, "assistant", msg)
                update_slot(slot_id, booked_time=json.dumps({
                    "start": start_hhmm, "end": camp_end,
                    "req_cap": max_fits, "fits_cap": max_fits}))
                say_then_listen(vr, msg, WRN_URL, WRN_SI, timeout=9)
                return xml_response(vr)
            needed_end = camp_end
            needed_end_dp = camp_end_dp
        _save_and_confirm_capacity(vr, slot_id, slot, start_hhmm, needed_end, req_cap,
                                   start_disp, needed_end_dp)
    elif is_proceed:
        _save_and_confirm_capacity(vr, slot_id, slot, start_hhmm, end_hhmm, fits_cap,
                                   start_disp, end_disp)
    elif intent in ("not_free_today", "tomorrow"):
        _handle_not_free_today(vr, slot_id, slot)
    elif intent == "not_interested":
        update_slot(slot_id, status="declined")
        _say_enhanced(vr, "We understand. Thank you and have a wonderful day.",
                      slot, slot_id, WRN_URL, WRN_SI, hangup=True)
    elif intent == "call_back_later":
        _handle_call_back_later(vr, slot_id, slot, speech)
    else:
        msg = (f"Sorry, I didn't catch that. "
               f"Your slot from {start_disp} to {end_disp} fits {fits_cap} student{'s' if fits_cap != 1 else ''}. "
               f"For {req_cap} students you'd need until {needed_end_dp}. "
               f"Say EXTEND or PROCEED.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, WRN_URL, WRN_SI, timeout=12)
    return xml_response(vr)


@app.route("/voice/confirm_interval", methods=["POST"])
def confirm_interval():
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("I'm sorry, a technical issue occurred. We will call you back shortly.", voice=VOICE)
        vr.hangup()
        return xml_response(vr)

    add_message(slot_id, "user", speech or "(silence)")
    intent = classify_speech(speech)
    drive_day = slot.get("drive_day") or 1
    faculty_id = slot["faculty_id"]

    try:
        saved_ivs = get_faculty_intervals(faculty_id, drive_day)
    except Exception:
        saved_ivs = []

    emit(f"[{slot['name']}] '{speech}' → {intent} [confirm_interval]", "info")

    URL = f"{NGROK_URL}/voice/confirm_interval?slot_id={slot_id}"
    SC = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=confirm_interval"
    INT_URL = f"{NGROK_URL}/voice/handle_interval?slot_id={slot_id}"
    INT_SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=interval"

    iv_speech = intervals_to_speech(saved_ivs) if saved_ivs else (
        slot.get("booked_time") or "no slots yet")

    if intent == "yes":
        msg = (f"Sure, Professor {slot['name']}! Please tell me your next available time interval. "
               f"For example, 2 PM to 3 PM.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, INT_URL, INT_SI, for_time=True, timeout=14)

    elif intent == "no":
        if not saved_ivs:
            msg = (f"I don't have any time slots recorded yet, Professor {slot['name']}. "
                   f"Could you please tell me your available time interval?")
            add_message(slot_id, "assistant", msg)
            say_then_listen(vr, msg, INT_URL, INT_SI, for_time=True, timeout=14)
            return xml_response(vr)

        total_cap = sum(iv["capacity"] for iv in saved_ivs)
        update_slot(slot_id, status="confirmed", booked_at=datetime.now().isoformat(),
                    booked_time=iv_speech, retry_locked_until=None)
        _release_lock(slot_id)

        emit(f"✅ CONFIRMED: {slot['name']} — {iv_speech} (total cap={total_cap})", "success")

        # ←←←← REMOVED: No immediate email here anymore ←←←←

        farewell = (f"Wonderful, Professor {slot['name']}! "
                    f"Your slot{'s have' if len(saved_ivs) > 1 else ' has'} been confirmed: {iv_speech}. "
                    f"We can accommodate up to {total_cap} student{'s' if total_cap != 1 else ''} in total. "
                    f"Thank you so much for supporting our students. Have a great day!")

        add_message(slot_id, "assistant", farewell)
        vr.say(farewell, voice=VOICE)
        vr.hangup()

    elif intent == "interrupt":
        _handle_interrupt(vr, slot, slot_id, URL, SC)

    elif intent in ("not_free_today", "tomorrow", "not_interested"):
        if saved_ivs:
            total_cap = sum(iv["capacity"] for iv in saved_ivs)
            update_slot(slot_id, status="confirmed", booked_at=datetime.now().isoformat(),
                        booked_time=iv_speech, retry_locked_until=None)
            _release_lock(slot_id)
            emit(f"✅ CONFIRMED: {slot['name']} — {iv_speech} (total cap={total_cap})", "success")
            farewell = (f"Understood, Professor {slot['name']}. "
                        f"I've confirmed your slot as {iv_speech}. "
                        f"Thank you for your time. Have a wonderful day!")
        else:
            update_slot(slot_id, status="declined")
            _release_lock(slot_id)
            farewell = (f"We understand, Professor {slot['name']}. "
                        f"We will not disturb you further. Have a wonderful day!")

        add_message(slot_id, "assistant", farewell)
        vr.say(farewell, voice=VOICE)
        vr.hangup()

    elif intent in ("available_all_day", "time_given"):
        msg = (f"Let me note that down, Professor {slot['name']}. "
               f"Please tell me your time interval clearly, e.g. 2 PM to 4 PM.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, INT_URL, INT_SI, for_time=True, timeout=14)

    elif intent == "call_back_later":
        _handle_call_back_later(vr, slot_id, slot, speech)

    else:
        if saved_ivs:
            msg = (f"I didn't catch that, Professor {slot['name']}. "
                   f"So far I have: {iv_speech}. "
                   f"Do you have another slot today? Say YES or NO.")
        else:
            msg = (f"I didn't catch that, Professor {slot['name']}. "
                   f"Could you tell me your available time interval? E.g. 2 PM to 4 PM.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, URL if saved_ivs else INT_URL,
                        SC if saved_ivs else INT_SI,
                        for_time=not bool(saved_ivs), timeout=9 if saved_ivs else 14)

    return xml_response(vr)


@app.route("/voice/handle_callback_time", methods=["POST"])
def handle_callback_time():
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        return xml_response(vr)
    add_message(slot_id, "user", speech or "(silence)")
    intent = classify_speech(speech)
    emit(f"[{slot['name']}] '{speech}' → {intent} [callback_time]", "info")
    CB = f"{NGROK_URL}/voice/handle_callback_time?slot_id={slot_id}"
    SI = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=callback_time"
    if intent == "interrupt":
        _handle_interrupt(vr, slot, slot_id, CB, SI, for_time=True, timeout=10)
    elif intent.startswith("q_"):
        _handle_faq(vr, intent, slot, slot_id, CB, SI,
                    return_prompt="What time today should we call you back?", for_time=True, timeout=10)
    elif intent == "time_given":
        cb_time = extract_time_string(speech)
        delay = time_str_to_seconds_from_now(cb_time)
        if delay == 300:
            msg = (f"I didn't catch that time. "
                   f"What time today should we call you back? E.g. 2 PM or 4:30 PM.")
            add_message(slot_id, "assistant", msg)
            say_then_listen(vr, msg, CB, SI, for_time=True, timeout=12)
        else:
            delay = max(delay, 60)
            update_slot(slot_id, status="callback_ack")
            _release_lock(slot_id)
            scripted = (f"Perfect, Professor {slot['name']}. "
                        f"We will call you back at {cb_time}. "
                        "Thank you and we look forward to speaking with you!")
            add_message(slot_id, "assistant", scripted)
            vr.say(scripted, voice=VOICE)
            vr.hangup()
            schedule_callback(slot_id, slot, cb_time, delay)
    elif intent in ("not_free_today", "tomorrow"):
        _handle_not_free_today(vr, slot_id, slot)
    elif intent == "not_interested":
        update_slot(slot_id, status="declined")
        _say_enhanced(vr, "We completely understand. We will not call again. Thank you.",
                      slot, slot_id, CB, SI, hangup=True)
    else:
        msg = (f"I didn't quite catch that. "
               f"What time today should we call you back, Professor {slot['name']}? "
               f"E.g. 2 PM, 3:30 PM, or after lunch.")
        add_message(slot_id, "assistant", msg)
        say_then_listen(vr, msg, CB, SI, for_time=True, timeout=12)
    return xml_response(vr)


@app.route("/voice/confirm", methods=["POST"])
def voice_confirm():
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        return xml_response(vr)
    add_message(slot_id, "user", speech or "(silence)")
    intent = classify_speech(speech)
    booked = slot["booked_time"] or "the time you mentioned"
    emit(f"[{slot['name']}] '{speech}' → {intent} [confirm]", "info")
    URL = f"{NGROK_URL}/voice/confirm?slot_id={slot_id}"
    SC = f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=confirm"
    if intent == "yes":
        update_slot(slot_id, status="confirmed", booked_at=datetime.now().isoformat(),
                    retry_locked_until=None)
        _release_lock(slot_id)
        emit(f"✅ CONFIRMED: {slot['name']} @ {booked}", "success")
        _say_enhanced(vr,
                      f"Wonderful! Your slot is confirmed at {booked} today. "
                      "We truly appreciate your support. Have a great day!",
                      slot, slot_id, URL, SC, hangup=True)
    elif intent == "no":
        update_slot(slot_id, status="calling", booked_time=None, silence_count=0)
        _say_enhanced(vr, "No problem! Could you tell me what time works for you?",
                      slot, slot_id,
                      f"{NGROK_URL}/voice/handle_interval?slot_id={slot_id}",
                      f"{NGROK_URL}/voice/silence?slot_id={slot_id}&step=interval",
                      for_time=True, timeout=14)
    elif intent in ("not_free_today", "tomorrow"):
        _handle_not_free_today(vr, slot_id, slot)
    else:
        _say_enhanced(vr, f"I didn't catch that. Your slot is {booked}. Say YES to confirm or NO to change.",
                      slot, slot_id, URL, SC)
    return xml_response(vr)


@app.route("/voice/call_status", methods=["POST"])
def call_status():
    slot_id = request.args.get("slot_id")
    cs = request.form.get("CallStatus", "")
    incoming_sid = request.form.get("CallSid", "")
    slot = get_slot(slot_id)
    if not slot:
        return Response("", status=204)
    stored_sid = slot["call_sid"] or ""
    if (incoming_sid and stored_sid and stored_sid != "pending"
            and incoming_sid != stored_sid):
        emit(f"[{slot['name']}] Stale webhook ignored", "warn")
        return Response("", status=204)
    emit(f"[{slot['name']}] Twilio status: {cs}", "info")
    current_status = slot["status"]
    if cs in ("no-answer", "busy", "failed"):
        _release_lock(slot_id)
        route_no_answer(slot_id, slot)
    elif cs == "completed":
        if current_status in ("confirmed", "callback_ack", "not_free_today_ack",
                              "declined", "no_answer", "not_lifted"):
            emit(f"[{slot['name']}] Completed cleanly ({current_status})", "info")
        elif current_status == "calling":
            _release_lock(slot_id)
            route_no_answer(slot_id, slot)
        elif current_status in LIVE:
            _release_lock(slot_id)
            handle_hangup(slot_id, slot)
        else:
            emit(f"[{slot['name']}] Completed ({current_status})", "info")
    return Response("", status=204)


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# STUDENT VOICE FLOW  (booking-aware)
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
@app.route("/voice/student_greet", methods=["GET", "POST"])
def student_greet():
    slot_id = request.args.get("slot_id")
    slot = get_student_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("Sorry, something went wrong.", voice=VOICE)
        return xml_response(vr)
    update_student_slot(slot_id, silence_count=0)
    info = get_campaign_info()
    college = info.get("college_name", "our college")
    greeting = (f"Hello! Am I speaking with {slot['name']}? "
                f"This is the placement cell from {college} "
                f"calling about your mock interview. Please say YES or NO.")
    add_message(slot_id, "assistant", greeting, "student")
    say_then_listen(vr, greeting,
                    action_url=f"{NGROK_URL}/voice/student_verify?slot_id={slot_id}",
                    silence_url=f"{NGROK_URL}/voice/student_silence?slot_id={slot_id}&step=identity",
                    timeout=8)
    return xml_response(vr)


@app.route("/voice/student_verify", methods=["POST"])
def student_verify():
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_student_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        return xml_response(vr)
    add_message(slot_id, "user", speech or "(silence)", "student")
    intent = classify_speech(speech)
    emit(f"[Student:{slot['name']}] '{speech}' → {intent} [identity]", "info")

    URL = f"{NGROK_URL}/voice/student_verify?slot_id={slot_id}"
    SI = f"{NGROK_URL}/voice/student_silence?slot_id={slot_id}&step=identity"
    TIME_URL = f"{NGROK_URL}/voice/student_handle_time?slot_id={slot_id}"
    TIME_SI = f"{NGROK_URL}/voice/student_silence?slot_id={slot_id}&step=time"

    if intent == "yes":
        update_student_slot(slot_id, silence_count=0)
        drive_day = slot.get("drive_day") or 1
        avail_times = available_sub_slot_times_display(drive_day)
        msg = (f"Great, {slot['name']}! "
               f"Your mock interview is scheduled for today. "
               f"The available time slots are: {avail_times}. "
               f"What **start time** works best for you? "
               f"For example, you can say 12:15 PM or 2:30 PM.")
        add_message(slot_id, "assistant", msg, "student")
        say_then_listen(vr, msg, TIME_URL, TIME_SI, for_time=True, timeout=14)

    elif intent == "no":
        # === FIXED: Wrong person → only 1 retry after 5 min ===
        wpc = (slot.get("wrong_person_count") or 0) + 1
        update_student_slot(slot_id, wrong_person_count=wpc)

        if wpc == 1:
            _release_lock(slot_id, is_student=True)
            update_student_slot(slot_id, status="retrying", silence_count=0, retry_locked_until=None)
            ok = schedule_call(slot_id, 300, label="stu-wrong-person-retry-1", is_student=True)
            if ok:
                emit(f"[Student] {slot['name']} said NO (wrong person). Retrying in 5 minutes.", "warn")
            msg = f"Sorry about that. We'll call you back in a few minutes."
        else:
            update_student_slot(slot_id, status="no_answer", wrong_person_count=wpc)
            msg = "We're sorry to disturb you. We will try to reach the correct person. Goodbye."
            emit(f"[Student] {slot['name']} said NO twice → marked as no_answer.", "warn")

        add_message(slot_id, "assistant", msg, "student")
        vr.say(msg, voice=VOICE)
        vr.hangup()

    elif intent in ("not_free_today", "tomorrow", "call_back_later"):
        update_student_slot(slot_id, status="not_free_today_ack")
        _release_lock(slot_id, is_student=True)
        schedule_next_day(slot_id, slot, reason="not-free-today", is_student=True)
        msg = f"No problem, {slot['name']}. We will call you again tomorrow. Have a great day!"
        add_message(slot_id, "assistant", msg, "student")
        vr.say(msg, voice=VOICE)
        vr.hangup()

    elif intent == "not_interested":
        update_student_slot(slot_id, status="declined")
        msg = "We understand. We will not call again. Good luck with your placement!"
        add_message(slot_id, "assistant", msg, "student")
        vr.say(msg, voice=VOICE)
        vr.hangup()

    else:
        msg = f"I didn't catch that. Am I speaking with {slot['name']}? Please say YES or NO."
        add_message(slot_id, "assistant", msg, "student")
        say_then_listen(vr, msg, URL, SI, timeout=9)

    return xml_response(vr)


@app.route("/voice/student_handle_time", methods=["POST"])
def student_handle_time():
    """
    Improved student booking logic:
    - Never mentions faculty names to students
    - If requested time is taken → politely say not available + show remaining slots
    - If student says end time of a slot → treat it as new start time (next slot)
    """
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_student_slot(slot_id)
    vr = VoiceResponse()

    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        return xml_response(vr)

    add_message(slot_id, "user", speech or "(silence)", "student")
    intent = classify_speech(speech)
    emit(f"[Student:{slot['name']}] '{speech}' → {intent} [time]", "info")

    URL = f"{NGROK_URL}/voice/student_handle_time?slot_id={slot_id}"
    SI = f"{NGROK_URL}/voice/student_silence?slot_id={slot_id}&step=time"
    CONF_URL = f"{NGROK_URL}/voice/student_confirm?slot_id={slot_id}"
    CONF_SI = f"{NGROK_URL}/voice/student_silence?slot_id={slot_id}&step=confirm"

    drive_day = slot.get("drive_day") or 1

    # Release any previous tentative hold
    prev_sub = slot.get("assigned_sub_slot_id")
    if prev_sub and slot.get("status") != "assigned":
        release_sub_slot(prev_sub)
        if slot.get("assigned_faculty_id") and slot.get("drive_day"):
            _refresh_faculty_slot_display(slot["assigned_faculty_id"], slot["drive_day"])
        update_student_slot(slot_id, assigned_sub_slot_id=None,
                            assigned_faculty_id=None, assigned_interval_id=None,
                            assigned_time=None)
        slot = get_student_slot(slot_id)

    if intent in ("not_free_today", "tomorrow"):
        update_student_slot(slot_id, status="not_free_today_ack")
        _release_lock(slot_id, is_student=True)
        schedule_next_day(slot_id, slot, reason="not-free-today", is_student=True)
        msg = f"No problem, {slot['name']}. We will call you again tomorrow. Thank you!"
        add_message(slot_id, "assistant", msg, "student")
        vr.say(msg, voice=VOICE)
        vr.hangup()
        return xml_response(vr)

    if intent == "not_interested":
        update_student_slot(slot_id, status="declined")
        msg = "We understand. Good luck with your placement!"
        add_message(slot_id, "assistant", msg, "student")
        vr.say(msg, voice=VOICE)
        vr.hangup()
        return xml_response(vr)

    # --- Time given logic ---
    if intent in ("time_given", "yes") or _has_time(_normalise_time_text(_words_to_digits(speech.lower()))):
        clean_time = extract_time_string(speech)
        preferred_start = _parse_hhmm(clean_time)

        if not preferred_start:
            avail = available_sub_slot_times_display(drive_day)
            msg = (f"Sorry {slot['name']}, I didn't understand that time. "
                   f"Available slots are: {avail}. "
                   f"Please tell me your preferred start time, like 2:00 PM or 2:45 PM.")
            add_message(slot_id, "assistant", msg, "student")
            say_then_listen(vr, msg, URL, SI, for_time=True, timeout=14)
            return xml_response(vr)

        # NEW LOGIC: If student says an end time of a slot, treat it as start of next slot
        best_ss = find_best_sub_slot(preferred_start, drive_day)

        # If no exact match, check if they said an end time of any existing slot
        if not best_ss:
            avail_slots = get_available_sub_slots(drive_day)
            for ss in avail_slots:
                if ss["end_time"] == preferred_start:  # Student said end time → want next slot
                    next_start = preferred_start
                    best_ss = find_best_sub_slot(next_start, drive_day)
                    if best_ss:
                        emit(f"Student said end time {preferred_start} → treated as start of next slot", "info")
                        break

        if not best_ss:
            avail = available_sub_slot_times_display(drive_day)
            msg = (f"Sorry {slot['name']}, that time is not available right now. "
                   f"Currently available slots are: {avail}. "
                   f"Which time would you like?")
            add_message(slot_id, "assistant", msg, "student")
            say_then_listen(vr, msg, URL, SI, for_time=True, timeout=14)
            return xml_response(vr)

        # Try to book
        held = atomic_book_sub_slot(best_ss["id"], int(slot_id))
        if not held:
            # Race condition — try again
            best_ss = find_best_sub_slot(preferred_start, drive_day)
            if best_ss:
                held = atomic_book_sub_slot(best_ss["id"], int(slot_id))

        if not held or not best_ss:
            avail = available_sub_slot_times_display(drive_day)
            msg = (f"That slot was just taken, {slot['name']}. "
                   f"Available times now: {avail}. "
                   f"Please choose another time.")
            add_message(slot_id, "assistant", msg, "student")
            say_then_listen(vr, msg, URL, SI, for_time=True, timeout=14)
            return xml_response(vr)

        # Success - prepare confirmation
        ss_start_disp = _hhmm_to_display(best_ss["start_time"])
        ss_end_disp = _hhmm_to_display(best_ss["end_time"])
        assigned_time_display = f"{ss_start_disp} to {ss_end_disp}"

        update_student_slot(slot_id,
                            assigned_faculty_id=best_ss["faculty_id"],
                            assigned_interval_id=best_ss["interval_id"],
                            assigned_sub_slot_id=best_ss["id"],
                            assigned_time=assigned_time_display,
                            preferred_time=clean_time,
                            status="confirming",
                            silence_count=0)

        _refresh_faculty_slot_display(best_ss["faculty_id"], drive_day)

        msg = (f"Great {slot['name']}! I have a slot for you from "
               f"{assigned_time_display}. Does that work? Please say YES or NO.")
        add_message(slot_id, "assistant", msg, "student")
        say_then_listen(vr, msg, CONF_URL, CONF_SI, timeout=12)
        return xml_response(vr)

    # Fallback
    avail = available_sub_slot_times_display(drive_day)
    msg = (f"I didn't catch that, {slot['name']}. "
           f"Available times are: {avail}. "
           f"Please tell me your preferred start time.")
    add_message(slot_id, "assistant", msg, "student")
    say_then_listen(vr, msg, URL, SI, for_time=True, timeout=14)
    return xml_response(vr)


@app.route("/voice/student_pick_slot", methods=["POST"])
def student_pick_slot():
    """Fallback when student picks from offered list."""
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_student_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        return xml_response(vr)
    add_message(slot_id, "user", speech or "(silence)", "student")
    intent = classify_speech(speech)
    emit(f"[Student:{slot['name']}] '{speech}' → {intent} [pick_slot]", "info")

    TIME_URL = f"{NGROK_URL}/voice/student_handle_time?slot_id={slot_id}"

    drive_day = slot.get("drive_day") or 1

    if intent in ("not_free_today", "tomorrow", "not_interested"):
        update_student_slot(slot_id, status="not_free_today_ack")
        _release_lock(slot_id, is_student=True)
        schedule_next_day(slot_id, slot, reason="not-free-today", is_student=True)
        msg = "No problem. We will call you again tomorrow. Good luck!"
        add_message(slot_id, "assistant", msg, "student")
        vr.say(msg, voice=VOICE)
        vr.hangup()
        return xml_response(vr)

    if intent == "time_given" or _has_time(_normalise_time_text(_words_to_digits(speech.lower()))):
        from flask import redirect
        return redirect(f"{NGROK_URL}/voice/student_handle_time?slot_id={slot_id}", code=307)

    avail_times = available_sub_slot_times_display(drive_day)
    msg = (f"I didn't catch that clearly, {slot['name']}. "
           f"Available times are: {avail_times}. Which time works for you?")
    add_message(slot_id, "assistant", msg, "student")
    say_then_listen(vr, msg, TIME_URL,
                    f"{NGROK_URL}/voice/student_silence?slot_id={slot_id}&step=time",
                    for_time=True, timeout=14)
    return xml_response(vr)


@app.route("/voice/student_confirm", methods=["POST"])
def student_confirm():
    slot_id = request.args.get("slot_id")
    speech = request.form.get("SpeechResult", "").strip()
    slot = get_student_slot(slot_id)
    vr = VoiceResponse()
    if not slot:
        vr.say("An error occurred.", voice=VOICE)
        return xml_response(vr)
    add_message(slot_id, "user", speech or "(silence)", "student")
    intent = classify_speech(speech)
    assigned_time = slot.get("assigned_time") or "your scheduled time"
    sub_slot_id = slot.get("assigned_sub_slot_id")
    emit(f"[Student:{slot['name']}] '{speech}' → {intent} [confirm]", "info")

    URL = f"{NGROK_URL}/voice/student_confirm?slot_id={slot_id}"
    SC = f"{NGROK_URL}/voice/student_silence?slot_id={slot_id}&step=confirm"
    TIME_URL = f"{NGROK_URL}/voice/student_handle_time?slot_id={slot_id}"
    TIME_SI = f"{NGROK_URL}/voice/student_silence?slot_id={slot_id}&step=time"

    if intent == "yes":
        iv_id = slot.get("assigned_interval_id")
        faculty_id = slot.get("assigned_faculty_id")
        if not sub_slot_id or not iv_id or not faculty_id:
            msg = f"I'm sorry, there was a booking issue. Let me re-check — what time works for you, {slot['name']}?"
            add_message(slot_id, "assistant", msg, "student")
            say_then_listen(vr, msg, TIME_URL, TIME_SI, for_time=True, timeout=12)
            return xml_response(vr)

        # Final assignment
        assign_student_confirmed(int(slot_id), sub_slot_id, faculty_id, iv_id, assigned_time)
        emit(f"✅ Student {slot['name']} assigned @ {assigned_time}", "success")

        # ── FIX: refresh faculty slot display with live remaining after confirmed booking ──
        drive_day = slot.get("drive_day") or 1
        _refresh_faculty_slot_display(faculty_id, drive_day)

        threading.Thread(target=send_student_assignment_email, args=(slot_id,), daemon=True).start()

        fac_name = "the assigned faculty"
        try:
            row = _safe_query(lambda con: con.execute(
                "SELECT name FROM faculty WHERE id=?", (faculty_id,)).fetchone())
            if row:
                fac_name = row["name"]
        except Exception:
            pass

        try:
            iv_row = _safe_query(lambda con: con.execute(
                "SELECT remaining, capacity FROM faculty_intervals WHERE id=?",
                (iv_id,)).fetchone())
            if iv_row:
                emit(
                    f"Interval {iv_id} after booking: "
                    f"remaining={iv_row['remaining']}/{iv_row['capacity']}",
                    "info"
                )
        except Exception:
            pass

        msg = (f"Wonderful, {slot['name']}! "
               f"Your mock interview is confirmed from {assigned_time} today "
               f"Please arrive 10 minutes early. Best of luck!")
        add_message(slot_id, "assistant", msg, "student")
        vr.say(msg, voice=VOICE)
        vr.hangup()

    elif intent == "no":
        # Release the tentative hold — increments remaining back
        if sub_slot_id:
            release_sub_slot(sub_slot_id)
            # ── FIX: refresh faculty display after releasing tentative hold ──
            drive_day = slot.get("drive_day") or 1
            if slot.get("assigned_faculty_id"):
                _refresh_faculty_slot_display(slot["assigned_faculty_id"], drive_day)
        update_student_slot(slot_id, status="calling",
                            assigned_faculty_id=None, assigned_interval_id=None,
                            assigned_sub_slot_id=None, assigned_time=None,
                            silence_count=0)
        drive_day = slot.get("drive_day") or 1
        avail_times = available_sub_slot_times_display(drive_day)
        msg = (f"No problem! Let me find another time for you. "
               f"Available slots are: {avail_times}. "
               f"Which time works for you, {slot['name']}?")
        add_message(slot_id, "assistant", msg, "student")
        say_then_listen(vr, msg, TIME_URL, TIME_SI, for_time=True, timeout=14)

    elif intent in ("not_free_today", "tomorrow"):
        if sub_slot_id:
            release_sub_slot(sub_slot_id)
            drive_day = slot.get("drive_day") or 1
            if slot.get("assigned_faculty_id"):
                _refresh_faculty_slot_display(slot["assigned_faculty_id"], drive_day)
        update_student_slot(slot_id, status="not_free_today_ack",
                            assigned_faculty_id=None, assigned_interval_id=None,
                            assigned_sub_slot_id=None, assigned_time=None)
        _release_lock(slot_id, is_student=True)
        schedule_next_day(slot_id, slot, reason="not-free-today", is_student=True)
        msg = f"No problem, {slot['name']}. We will call you again tomorrow. Thank you!"
        add_message(slot_id, "assistant", msg, "student")
        vr.say(msg, voice=VOICE)
        vr.hangup()

    elif intent == "interrupt":
        _handle_interrupt(vr, slot, slot_id, URL, SC, slot_type="student")

    else:
        msg = (f"I didn't catch that. "
               f"Your interview is from {assigned_time}. "
               f"Say YES to confirm or NO to choose a different time.")
        add_message(slot_id, "assistant", msg, "student")
        say_then_listen(vr, msg, URL, SC, timeout=10)

    return xml_response(vr)


@app.route("/voice/student_call_status", methods=["POST"])
def student_call_status():
    slot_id = request.args.get("slot_id")
    cs = request.form.get("CallStatus", "")
    incoming_sid = request.form.get("CallSid", "")
    slot = get_student_slot(slot_id)
    if not slot:
        return Response("", status=204)
    stored_sid = slot["call_sid"] or ""
    if (incoming_sid and stored_sid and stored_sid != "pending"
            and incoming_sid != stored_sid):
        return Response("", status=204)
    emit(f"[Student:{slot['name']}] Twilio: {cs}", "info")
    current_status = slot["status"]
    if cs in ("no-answer", "busy", "failed"):
        _release_lock(slot_id, is_student=True)
        handle_student_hangup(slot_id, slot)
    elif cs == "completed":
        if current_status in ("assigned", "declined", "not_free_today_ack",
                              "callback_ack", "no_answer", "not_lifted", "confirming"):
            emit(f"[Student:{slot['name']}] Completed cleanly ({current_status})", "info")
        elif current_status == "calling":
            _release_lock(slot_id, is_student=True)
            handle_student_hangup(slot_id, slot)
        elif current_status in STU_LIVE:
            emit(f"[Student:{slot['name']}] Hung up mid-flow", "warn")
            _release_lock(slot_id, is_student=True)
            handle_student_hangup(slot_id, slot)
        else:
            emit(f"[Student:{slot['name']}] Completed ({current_status})", "info")
    return Response("", status=204)


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# SSE LOG STREAM
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
@app.route("/stream/logs")
def stream_logs():
    def generate():
        yield 'data: {"msg":"Connected to agent stream.","level":"success"}\n\n'
        while True:
            try:
                item = _log_q.get(timeout=20)
                yield f"data: {json.dumps(item)}\n\n"
            except queue.Empty:
                yield 'data: {"msg":"ping","level":"ping"}\n\n'
    return Response(stream_with_context(generate()), mimetype="text/event-stream",
                    headers={"Cache-Control": "no-cache", "X-Accel-Buffering": "no"})


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# REST API
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
@app.route("/")
def dashboard():
    return render_template("dashboard.html")


@app.route("/api/config")
def api_config():
    return jsonify({
        "hangup_retry_delay": HANGUP_RETRY_DELAY,
        "max_hangups_today": MAX_HANGUPS_TODAY,
        "callback_miss_delay": CALLBACK_MISS_DELAY,
        "concurrent_calls": CONCURRENT_CALLS,
    })


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# ★ FIX 3 — /api/status always returns LIVE remaining in booked_time
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
@app.route("/api/status")
def api_status():
    rows = _safe_query(lambda con: con.execute(
        """SELECT s.id, s.faculty_id, s.status, s.booked_time, s.callback_time,
                  s.booked_at, s.silence_count, s.updated_at,
                  s.next_retry_at, s.retry_locked_until, s.drive_day,
                  s.hangup_count, s.callback_attempt, s.is_urgent_recall,
                  f.name, f.phone, f.department,
                  COALESCE(SUM(fi.capacity),  0) AS total_capacity,
                  COALESCE(SUM(fi.remaining), 0) AS total_remaining
           FROM slots s
           JOIN faculty f ON s.faculty_id = f.id
           LEFT JOIN faculty_intervals fi
                  ON fi.faculty_id = s.faculty_id
                 AND fi.drive_day  = s.drive_day
           GROUP BY s.id
           ORDER BY f.name""").fetchall())
    result = []
    for r in rows:
        row = dict(r)
        # For confirmed faculty, always rebuild booked_time from live remaining figures
        if row["status"] == "confirmed" and row["total_capacity"] > 0:
            drive_day = row.get("drive_day") or 1
            ivs = get_faculty_intervals(row["faculty_id"], drive_day)
            if ivs:
                row["booked_time"] = intervals_to_speech(ivs)
        result.append(row)
    return jsonify(result)


@app.route("/api/student_status")
def api_student_status():
    rows = _safe_query(lambda con: con.execute(
        """SELECT ss.id, ss.student_id, ss.status, ss.assigned_time,
                  ss.booked_at, ss.silence_count, ss.updated_at,
                  ss.next_retry_at, ss.drive_day, ss.hangup_count,
                  ss.assigned_faculty_id, ss.assigned_sub_slot_id,
                  st.name, st.phone, st.email, st.department,
                  f.name as faculty_name
           FROM student_slots ss
           JOIN students st ON ss.student_id=st.id
           LEFT JOIN faculty f ON ss.assigned_faculty_id=f.id
           ORDER BY st.name""").fetchall())
    return jsonify([dict(r) for r in rows])


@app.route("/api/student_status_live")
def api_student_status_live():
    rows = _safe_query(lambda con: con.execute(
        """SELECT ss.id, ss.student_id, ss.status, ss.assigned_time,
                  ss.booked_at, ss.silence_count, ss.updated_at,
                  ss.next_retry_at, ss.drive_day, ss.hangup_count,
                  ss.assigned_faculty_id, ss.assigned_sub_slot_id,
                  st.name, st.phone, st.email, st.department,
                  f.name as faculty_name,
                  ss.retry_locked_until
           FROM student_slots ss
           JOIN students st ON ss.student_id = st.id
           LEFT JOIN faculty f ON ss.assigned_faculty_id = f.id
           ORDER BY st.name""").fetchall())

    result = []
    now = datetime.now()

    for r in rows:
        row = dict(r)
        next_call_str = "--"

        if row.get("next_retry_at"):
            try:
                nra = datetime.fromisoformat(row["next_retry_at"])
                if nra > now:
                    mins = int((nra - now).total_seconds() // 60)
                    next_call_str = f"in {mins} min" if mins < 60 else f"in {mins//60}h {mins%60}m"
                else:
                    next_call_str = "soon"
            except:
                next_call_str = "soon"

        row["next_call"] = next_call_str
        row["status_class"] = {
            "pending": "warning",
            "calling": "info",
            "confirming": "primary",
            "assigned": "success",
            "declined": "danger",
            "retrying": "warning",
            "not_lifted": "secondary",
            "no_answer": "dark"
        }.get(row.get("status"), "secondary")

        result.append(row)

    return jsonify(result)

@app.route("/api/faculty_intervals")
def api_faculty_intervals():
    drive_day = get_current_drive_day()
    rows = _safe_query(lambda con: con.execute(
        """SELECT fi.*, f.name as faculty_name
           FROM faculty_intervals fi JOIN faculty f ON fi.faculty_id=f.id
           WHERE fi.drive_day=? ORDER BY fi.start_time""", (drive_day,)).fetchall())
    return jsonify([dict(r) for r in rows])


@app.route("/api/sub_slots")
def api_sub_slots():
    """Return all sub-slots with booking status — useful for the dashboard."""
    drive_day = get_current_drive_day()
    rows = _safe_query(lambda con: con.execute(
        """SELECT ss.*, f.name as faculty_name,
                  fi.start_time as interval_start, fi.end_time as interval_end,
                  fi.remaining as interval_remaining, fi.capacity as interval_capacity,
                  st.name as student_name
           FROM interview_sub_slots ss
           JOIN faculty f ON ss.faculty_id=f.id
           JOIN faculty_intervals fi ON ss.interval_id=fi.id
           LEFT JOIN student_slots sl ON ss.student_slot_id=sl.id
           LEFT JOIN students st ON sl.student_id=st.id
           WHERE ss.drive_day=?
           ORDER BY ss.start_time, f.name""", (drive_day,)).fetchall())
    return jsonify([dict(r) for r in rows])


@app.route("/api/conversation/<int:slot_id>")
def api_conversation(slot_id):
    slot_type = request.args.get("type", "faculty")
    return jsonify(get_history(slot_id, slot_type))


@app.route("/api/logs")
def api_logs():
    rows = _safe_query(lambda con: con.execute(
        "SELECT * FROM agent_log ORDER BY id DESC LIMIT 200").fetchall())
    return jsonify([dict(r) for r in rows])


@app.route("/api/faculty", methods=["GET"])
def get_faculty():
    rows = _safe_query(lambda con: con.execute("SELECT * FROM faculty ORDER BY name").fetchall())
    return jsonify([dict(r) for r in rows])


@app.route("/api/faculty", methods=["POST"])
def add_faculty():
    d = request.json or {}
    try:
        with _open_db() as con:
            con.execute(
                "INSERT INTO faculty (name,phone,department,email,added_at) VALUES (?,?,?,?,?)",
                (d["name"], d["phone"], d.get("department", ""), d.get("email", ""), datetime.now().isoformat()))
            fid = con.execute(
                "SELECT id FROM faculty WHERE phone=?", (d["phone"],)).fetchone()[0]
            con.execute(
                "INSERT OR IGNORE INTO slots (faculty_id,status,drive_day) VALUES (?,?,?)",
                (fid, "pending", 1))
        emit(f"{d['name']} added — agent will call shortly", "info")
        _agent_wake.set()
        return jsonify({"message": f"{d['name']} added."})
    except Exception as e:
        return jsonify({"error": str(e)}), 400


@app.route("/api/faculty/<int:fid>", methods=["DELETE"])
def delete_faculty(fid):
    with _open_db() as con:
        con.execute("DELETE FROM conversations WHERE slot_id IN "
                    "(SELECT id FROM slots WHERE faculty_id=?) AND slot_type='faculty'", (fid,))
        con.execute("DELETE FROM interview_sub_slots WHERE faculty_id=?", (fid,))
        con.execute("DELETE FROM faculty_intervals WHERE faculty_id=?", (fid,))
        con.execute("DELETE FROM slots WHERE faculty_id=?", (fid,))
        con.execute("DELETE FROM faculty WHERE id=?", (fid,))
    return jsonify({"message": "Removed"})


@app.route("/api/students", methods=["GET"])
def get_students():
    rows = _safe_query(lambda con: con.execute("SELECT * FROM students ORDER BY name").fetchall())
    return jsonify([dict(r) for r in rows])


@app.route("/api/students", methods=["POST"])
def add_student():
    d = request.json or {}
    try:
        with _open_db() as con:
            con.execute(
                "INSERT INTO students (name,phone,email,department,added_at) VALUES (?,?,?,?,?)",
                (d["name"], d["phone"], d.get("email", ""), d.get("department", ""),
                 datetime.now().isoformat()))
            sid = con.execute(
                "SELECT id FROM students WHERE phone=?", (d["phone"],)).fetchone()[0]
            con.execute(
                "INSERT OR IGNORE INTO student_slots (student_id,status,drive_day) VALUES (?,?,?)",
                (sid, "pending", 1))
        emit(f"Student {d['name']} added", "info")
        _agent_wake.set()
        return jsonify({"message": f"{d['name']} added."})
    except Exception as e:
        return jsonify({"error": str(e)}), 400


@app.route("/api/students/<int:sid>", methods=["DELETE"])
def delete_student(sid):
    """
    Remove a student and correctly free up every sub-slot they held.

    Steps:
    1. Find all sub-slots booked by this student's slot_ids.
    2. For each booked sub-slot, call release_sub_slot() so that
       faculty_intervals.remaining is incremented (capped at capacity).
    3. After all releases, refresh the faculty slot display strings
       for every affected faculty so the UI shows the updated count.
    4. Delete conversations, student_slots, and the student row.
    """
    now_iso = datetime.now().isoformat()
    affected_faculty: set = set()   # (faculty_id, drive_day) pairs to refresh

    try:
        with _open_db() as con:
            # ── Collect every sub-slot this student has booked ────────────
            booked_rows = con.execute(
                """SELECT iss.id        AS sub_slot_id,
                          iss.interval_id,
                          iss.faculty_id,
                          iss.drive_day
                   FROM interview_sub_slots iss
                   JOIN student_slots ss ON iss.student_slot_id = ss.id
                   WHERE ss.student_id = ? AND iss.is_booked = 1""",
                (sid,)
            ).fetchall()

            for row in booked_rows:
                sub_slot_id = row["sub_slot_id"]
                interval_id = row["interval_id"]
                faculty_id  = row["faculty_id"]
                drive_day   = row["drive_day"]

                # Mark sub-slot free
                con.execute(
                    "UPDATE interview_sub_slots "
                    "SET is_booked=0, student_slot_id=NULL, updated_at=? WHERE id=?",
                    (now_iso, sub_slot_id)
                )

                # Increment remaining on the parent interval (capped at capacity)
                con.execute(
                    "UPDATE faculty_intervals "
                    "SET remaining = MIN(capacity, remaining + 1) WHERE id=?",
                    (interval_id,)
                )

                affected_faculty.add((faculty_id, drive_day))
                emit(
                    f"[delete_student] Released sub-slot {sub_slot_id} "
                    f"(interval {interval_id}, faculty {faculty_id})",
                    "info"
                )

            # ── Clean up student data ─────────────────────────────────────
            con.execute(
                "DELETE FROM conversations WHERE slot_id IN "
                "(SELECT id FROM student_slots WHERE student_id=?) AND slot_type='student'",
                (sid,)
            )
            con.execute("DELETE FROM student_slots WHERE student_id=?", (sid,))
            con.execute("DELETE FROM students WHERE id=?", (sid,))

    except Exception as e:
        emit(f"delete_student error: {e}", "error")
        return jsonify({"error": str(e)}), 500

    # ── Refresh faculty display strings outside the main transaction ──────
    for faculty_id, drive_day in affected_faculty:
        _refresh_faculty_slot_display(faculty_id, drive_day)

    emit(
        f"Student {sid} deleted. "
        f"Released sub-slots for {len(affected_faculty)} faculty interval(s).",
        "success"
    )
    return jsonify({"message": "Removed"})


@app.route("/api/stop", methods=["POST"])
def api_stop():
    global _stop_calling
    with _stop_lock:
        _stop_calling = True
    emit("Drive paused", "warn")
    return jsonify({"message": "Drive paused."})


@app.route("/api/resume", methods=["POST"])
def api_resume():
    global _stop_calling
    with _stop_lock:
        _stop_calling = False
    _agent_wake.set()
    emit("Drive resumed", "success")
    return jsonify({"message": "Drive resumed."})


@app.route("/api/call/<int:slot_id>", methods=["POST"])
def api_call_now(slot_id):
    slot = get_slot(slot_id)
    if not slot:
        return jsonify({"error": "Slot not found"}), 404
    if slot["status"] in TERMINAL:
        return jsonify({"error": f"Slot is {slot['status']}"}), 400
    if slot["status"] in LIVE:
        return jsonify({"error": "Call in progress"}), 400
    try:
        sid = _place_call(slot_id, slot["phone"])
        emit(f"Manual call for {slot['name']} ({sid[:8]}…)", "success")
        return jsonify({"message": f"Calling {slot['name']}. SID: {sid}"})
    except Exception as e:
        return jsonify({"error": str(e)}), 500

@app.route("/api/call_student/<int:slot_id>", methods=["POST"])
def api_call_student_now(slot_id):
    """Manual 'Call Now' for a specific student — exactly like faculty"""
    slot = get_student_slot(slot_id)
    if not slot:
        return jsonify({"error": "Student slot not found"}), 404

    if slot["status"] in STU_TERMINAL:
        return jsonify({"error": f"Student is already {slot['status']}"}), 400

    if slot["status"] in STU_LIVE:
        return jsonify({"error": "Call already in progress"}), 400

    try:
        sid = _place_call(slot_id, slot["phone"], is_student=True)
        emit(f"Manual call initiated for student {slot['name']} ({sid[:8]}…)", "success")
        return jsonify({
            "message": f"Calling {slot['name']} now...",
            "call_sid": sid
        })
    except Exception as e:
        emit(f"Manual student call failed for slot {slot_id}: {e}", "error")
        return jsonify({"error": str(e)}), 500


@app.route("/api/export_assignments", methods=["GET"])
def export_assignments():
    """Export all assigned students faculty-wise as Excel"""
    try:
        rows = _safe_query(lambda con: con.execute("""
            SELECT
                f.name AS faculty_name,
                f.department AS faculty_dept,
                st.name AS student_name,
                st.phone AS student_phone,
                st.email AS student_email,
                st.department AS student_dept,
                ss.assigned_time,
                ss.booked_at,
                ss.status,
                ss.drive_day
            FROM student_slots ss
            JOIN students st ON ss.student_id = st.id
            JOIN faculty f ON ss.assigned_faculty_id = f.id
            WHERE ss.status = 'assigned'
            ORDER BY f.name, ss.assigned_time
        """).fetchall())

        if not rows:
            return jsonify({"error": "No assignments found yet."}), 404

        df = pd.DataFrame([dict(r) for r in rows])

        df.columns = [
            "Faculty Name", "Faculty Department",
            "Student Name", "Student Phone", "Student Email", "Student Department",
            "Assigned Time", "Booked At", "Status", "Drive Day"
        ]

        # Create Excel file in memory
        output = io.BytesIO()
        with pd.ExcelWriter(output, engine='openpyxl') as writer:
            # Main summary sheet
            df.to_excel(writer, index=False, sheet_name="All Assignments")

            # One sheet per faculty (very useful)
            for faculty in df["Faculty Name"].unique():
                faculty_df = df[df["Faculty Name"] == faculty].copy()
                sheet_name = str(faculty)[:31]   # Excel limits sheet name to 31 chars
                faculty_df.to_excel(writer, index=False, sheet_name=sheet_name)

        output.seek(0)

        emit("Assignments exported successfully as Excel", "success")

        return Response(
            output.getvalue(),
            mimetype="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
            headers={"Content-Disposition": "attachment; filename=interview_assignments.xlsx"}
        )

    except Exception as e:
        emit(f"Export error: {e}", "error")
        return jsonify({"error": str(e)}), 500
@app.route("/api/campaign_info", methods=["GET"])
def get_campaign_info_api():
    return jsonify(get_campaign_info())


@app.route("/api/campaign_info", methods=["POST"])
def set_campaign_info():
    d = request.json or {}
    with _open_db() as con:
        for k, v in d.items():
            con.execute(
                "INSERT INTO campaign_info (key,value) VALUES (?,?) "
                "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (k, v))
    return jsonify({"message": "Drive info updated."})


@app.route("/api/reset", methods=["POST"])
def reset_slots():
    today = datetime.now().strftime("%Y-%m-%d")
    with _open_db() as con:
        con.execute("DELETE FROM conversations")
        con.execute("DELETE FROM agent_log")
        con.execute("DELETE FROM faculty_intervals")
        con.execute("DELETE FROM interview_sub_slots")
        con.execute(
            """UPDATE slots SET status='pending', silence_count=0,
               booked_time=NULL, callback_time=NULL, booked_at=NULL, raw_speech=NULL,
               next_retry_at=NULL, call_sid=NULL, retry_locked_until=NULL,
               drive_day=1, hangup_count=0, callback_attempt=0, is_urgent_recall=0,
               updated_at=?""", (datetime.now().isoformat(),))
        con.execute(
            """UPDATE student_slots SET status='pending', silence_count=0,
               assigned_faculty_id=NULL, assigned_interval_id=NULL,
               assigned_sub_slot_id=NULL, assigned_time=NULL, booked_at=NULL,
               raw_speech=NULL, next_retry_at=NULL, call_sid=NULL,
               retry_locked_until=NULL, drive_day=1, hangup_count=0,
               callback_attempt=0, preferred_time=NULL, updated_at=?""",
            (datetime.now().isoformat(),))
        con.execute("INSERT INTO campaign_info (key,value) VALUES (?,?) "
                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                    ("drive_start_date", today))
        con.execute("INSERT INTO campaign_info (key,value) VALUES (?,?) "
                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                    ("drive_status", "active"))
    _agent_wake.set()
    emit("ALL slots reset to pending", "warn")
    return jsonify({"message": "All slots reset."})


@app.route("/api/reset_all", methods=["POST"])
def reset_all():
    global _stop_calling
    with _stop_lock:
        _stop_calling = True
    with _db_rw_lock:
        try:
            with _open_db() as con:
                con.executescript(
                    "DROP TABLE IF EXISTS interview_sub_slots;"
                    "DROP TABLE IF EXISTS student_slots; DROP TABLE IF EXISTS students;"
                    "DROP TABLE IF EXISTS slots; DROP TABLE IF EXISTS faculty;"
                    "DROP TABLE IF EXISTS faculty_intervals;"
                    "DROP TABLE IF EXISTS conversations; DROP TABLE IF EXISTS campaign_info;"
                    "DROP TABLE IF EXISTS agent_log;")
            init_db()
        finally:
            with _stop_lock:
                _stop_calling = False
            _agent_wake.set()
    emit("Full reset — database restored to defaults", "warn")
    return jsonify({"message": "All data cleared."})


# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# STARTUP
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
with app.app_context():
    threading.Thread(target=autonomous_agent, daemon=True, name="AutonomousAgent").start()

if __name__ == "__main__":
    app.run(debug=False, port=5000, threaded=True)

# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
# EMAIL
# ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
def _send_email(to_addr: str, subject: str, body: str):
    if not GMAIL_USER or not GMAIL_PASS:
        emit(f"Email skipped — Missing GMAIL_USER or GMAIL_APP_PASS in .env → {to_addr}", "error")
        return

    if not to_addr or "@" not in to_addr:
        emit(f"Invalid email address: {to_addr}", "warn")
        return

    try:
        msg = MIMEMultipart("alternative")
        msg["Subject"] = subject
        msg["From"] = GMAIL_USER
        msg["To"] = to_addr
        msg.attach(MIMEText(body, "plain"))

        with smtplib.SMTP_SSL("smtp.gmail.com", 465) as server:
            server.login(GMAIL_USER, GMAIL_PASS)
            server.sendmail(GMAIL_USER, to_addr, msg.as_string())

        emit(f"✅ Faculty confirmation email SENT successfully → {to_addr}", "success")

    except Exception as e:
        emit(f"❌ Failed to send faculty email to {to_addr}: {e}", "error")


def send_student_assignment_email(student_slot_id: int):
    """Send confirmation email to student after final assignment"""
    slot = get_student_slot(student_slot_id)
    if not slot or not slot.get("email"):
        return
    info = get_campaign_info()
    college = info.get("college_name", "our college")
    fac_name = "the assigned faculty"
    try:
        row = _safe_query(lambda con: con.execute(
            "SELECT name FROM faculty WHERE id=?", (slot["assigned_faculty_id"],)).fetchone())
        if row:
            fac_name = row["name"]
    except Exception:
        pass

    subject = f"Mock Interview Confirmed — {college}"
    body = (
        f"Dear {slot['name']},\n\n"
        f"Your mock interview slot has been confirmed.\n\n"
        f"  Time     : {slot['assigned_time']}\n"
        f"  Venue    : {college}\n\n"
        f"Please arrive 10 minutes before your scheduled time.\n\n"
        f"Best of luck!\n\n"
        f"Regards,\n{info.get('contact_person','Placement Cell')}\n{college}"
    )
    _send_email(slot["email"], subject, body)


# ====================== NEW FUNCTION ======================
# ====================== FIXED FUNCTION ======================
def send_faculty_confirmation_email(slot_id: int):
    """Send confirmation email to FACULTY after they confirm their slot(s)"""
    slot = get_slot(slot_id)
    if not slot:
        emit("send_faculty_confirmation_email: Slot not found", "error")
        return

    # === Properly fetch email from faculty table ===
    faculty_email = None
    try:
        row = _safe_query(lambda con: con.execute(
            "SELECT email FROM faculty WHERE id = ?",
            (slot["faculty_id"],)
        ).fetchone())

        if row and row["email"]:
            faculty_email = row["email"].strip()

    except Exception as e:
        emit(f"Error fetching faculty email for slot {slot_id}: {e}", "error")

    if not faculty_email:
        emit(
            f"❌ Faculty email not available or empty for {slot['name']} (ID: {slot.get('faculty_id')}). Skipping email.",
            "warn")
        return

    # Proceed with sending email
    info = get_campaign_info()
    college = info.get("college_name", "our college")

    drive_day = slot.get("drive_day") or 1
    intervals = get_faculty_intervals(slot["faculty_id"], drive_day)

    slot_details = intervals_to_speech(intervals) if intervals else slot.get("booked_time", "Not specified")
    total_students = sum(iv.get("capacity", 0) for iv in intervals) if intervals else 0

    subject = f"Mock Interview Panelist Confirmation — {college}"

    body = (
        f"Dear Professor {slot['name']},\n\n"
        f"Thank you for confirming your availability for the mock interview drive.\n\n"
        f"**Your Confirmed Slot(s):** {slot_details}\n"
        f"**Total Students you will interview:** {total_students}\n\n"
        f"This will greatly help our final year students prepare for campus placements.\n\n"
        f"Please note:\n"
        f"• Each session is approximately 45 minutes.\n"
        f"• Students will be informed of their exact timing.\n"
        f"• Venue: {college}\n\n"
        f"We truly appreciate your valuable time and support.\n\n"
        f"Best regards,\n"
        f"{info.get('contact_person', 'Placement Cell')}\n"
        f"{college}"
    )

    _send_email(faculty_email, subject, body)