"""Production PC status agent for CFMapp.exe.

Tails cfmlog*.txt files, checks whether CFMapp.exe is running, reads R/F CFM
waveform/detection files in data01, and pushes real-time status, production
count, runtime, and R/F CFM values & error counts to the LAN server.
Uses only Python standard library modules (no pip packages required).
"""

from __future__ import annotations

import argparse
import csv
import ctypes
import getpass
import glob
import io
import json
import logging
from logging.handlers import RotatingFileHandler
import os
import random
import re
import signal
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from collections import deque
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any

VERSION = "1.0.0"
BASE_DIR = Path(__file__).resolve().parent
LOGS_DIR = BASE_DIR / "logs"
DATA_DIR = BASE_DIR / "data"
LOG_FILE = LOGS_DIR / "agent.log"
HEARTBEAT_FILE = DATA_DIR / "heartbeat.txt"
LAST_EXIT_FILE = DATA_DIR / "last_exit.txt"
LOCK_FILE = DATA_DIR / "agent.lock"

HEARTBEAT_FILE_INTERVAL_SEC = 60.0
DEFAULT_WATCHDOG_MINUTES = 5.0
BACKOFF_MIN_SEC = 2.0
BACKOFF_MAX_SEC = 60.0

stop_event = threading.Event()

# Mapping from RemoteTranceObject.TcmState in CFMapp.exe
# 3 UI states: POWER_OFF (Gray), IDLE (Red), RUNNING (Green)
TCM_STATES: dict[int, tuple[str, str]] = {
    0: ("ApplStartState", "POWER_OFF"),
    1: ("OffLineState", "POWER_OFF"),
    2: ("OnLineState", "IDLE"),
    3: ("PreloadState", "IDLE"),
    4: ("JudgeOperationState", "IDLE"),
    5: ("TeachOperationState", "RUNNING"),
    6: ("GoodTeachOperationState", "RUNNING"),
    7: ("BypassOperationState", "RUNNING"),
}

WAVE_RECORD_SIZE = 4074
WAVE_DATA_TAG = b"[wavedata]"

RE_TIMESTAMP = re.compile(r"^(\d{4}[-/]\d{2}[-/]\d{2}\s+\d{2}:\d{2}:\d{2}(?:\.\d{1,3})?)\s*:\s*(.*)$")
RE_STATE = re.compile(r"AuthorityOperationSet:.*\bstate=(\d+)")
RE_WAVE_FILE = re.compile(r"Writing Wave File\s*:\s*(.+)", re.IGNORECASE)
RE_TREND_FILE = re.compile(r"Writing Trend File\s*:\s*(.+)", re.IGNORECASE)
RE_TREND_TIME = re.compile(r"^(\d{2}):(\d{2}):(\d{2})$")
RE_CHANNEL_ENABLE = re.compile(r"F(\d)\s+R(\d)\s*$")
ACTIVE_CRIMP_GAP_MAX_SEC = 15.0


def now_str() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def has_console() -> bool:
    try:
        return bool(ctypes.windll.kernel32.GetConsoleWindow())
    except Exception:
        return False


def open_shared_read(path: Path):
    """Open a file for binary reading with FILE_SHARE_READ|WRITE|DELETE on Windows."""
    if os.name == "nt":
        try:
            import msvcrt
            GENERIC_READ = 0x80000000
            FILE_SHARE_ALL = 0x00000001 | 0x00000002 | 0x00000004
            OPEN_EXISTING = 3
            FILE_ATTRIBUTE_NORMAL = 0x00000080
            INVALID_HANDLE_VALUE = ctypes.c_void_p(-1).value
            kernel32 = ctypes.windll.kernel32
            kernel32.CreateFileW.restype = ctypes.c_void_p
            handle = kernel32.CreateFileW(
                str(path),
                GENERIC_READ,
                FILE_SHARE_ALL,
                None,
                OPEN_EXISTING,
                FILE_ATTRIBUTE_NORMAL,
                None,
            )
            if handle is not None and handle != INVALID_HANDLE_VALUE:
                fd = msvcrt.open_osfhandle(handle, os.O_RDONLY)
                return os.fdopen(fd, "rb")
        except OSError:
            pass
    return path.open("rb")


def shared_read_bytes(path: Path) -> bytes:
    with open_shared_read(path) as fh:
        return fh.read()


def is_pid_alive(pid: int) -> bool:
    """Check whether a Windows process with the given PID is currently running."""
    if pid <= 0 or pid == os.getpid():
        return False
    kernel32 = ctypes.windll.kernel32
    handle = kernel32.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
    if not handle:
        return ctypes.GetLastError() == 5
    try:
        exit_code = ctypes.c_ulong()
        if kernel32.GetExitCodeProcess(handle, ctypes.byref(exit_code)):
            return exit_code.value == 259  # STILL_ACTIVE
        return False
    finally:
        kernel32.CloseHandle(handle)


def setup_logging() -> logging.Logger:
    LOGS_DIR.mkdir(parents=True, exist_ok=True)
    DATA_DIR.mkdir(parents=True, exist_ok=True)

    logger = logging.getLogger("trd_411f_agent")
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    handler = RotatingFileHandler(
        LOG_FILE, maxBytes=5 * 1024 * 1024, backupCount=5, encoding="utf-8"
    )
    formatter = logging.Formatter(
        fmt="%(asctime)s | %(levelname)s | %(message)s",
        datefmt="%Y-%m-%d %H:%M:%S",
    )
    handler.setFormatter(formatter)
    logger.addHandler(handler)

    def handle_exception(exc_type, exc_value, exc_tb):
        if issubclass(exc_type, KeyboardInterrupt):
            sys.__excepthook__(exc_type, exc_value, exc_tb)
            return
        logger.critical("Uncaught exception", exc_info=(exc_type, exc_value, exc_tb))

    def handle_thread_exception(args: threading.ExceptHookArgs):
        if args.exc_type is SystemExit:
            return
        logger.critical(
            "Uncaught thread exception in %s",
            args.thread.name if args.thread else "unknown",
            exc_info=(args.exc_type, args.exc_value, args.exc_traceback),
        )

    sys.excepthook = handle_exception
    threading.excepthook = handle_thread_exception
    return logger


def acquire_lock(logger: logging.Logger) -> bool:
    """Create data/agent.lock with current PID, or fail if another live instance owns it."""
    if LOCK_FILE.exists():
        try:
            old_pid = int(LOCK_FILE.read_text(encoding="utf-8").strip())
        except (ValueError, OSError):
            old_pid = -1
        if is_pid_alive(old_pid):
            logger.error("Another instance is already running (PID %d). Exiting.", old_pid)
            return False
        logger.warning("Taking over stale lock file (old PID %d).", old_pid)
    LOCK_FILE.write_text(str(os.getpid()), encoding="utf-8")
    return True


def check_previous_run(logger: logging.Logger) -> None:
    if HEARTBEAT_FILE.exists():
        try:
            last_hb = HEARTBEAT_FILE.read_text(encoding="utf-8").strip()
            logger.info("Previous run last heartbeat: %s", last_hb)
        except OSError as exc:
            logger.warning("Could not read heartbeat.txt: %s", exc)

    clean = False
    if LAST_EXIT_FILE.exists():
        try:
            content = LAST_EXIT_FILE.read_text(encoding="utf-8").strip()
            clean = content.startswith("clean_shutdown")
        except OSError:
            clean = False
        try:
            LAST_EXIT_FILE.unlink()
        except OSError as exc:
            logger.warning("Could not delete last_exit.txt: %s", exc)

    if not clean:
        logger.warning("Previous run did not shut down cleanly (crash, kill or power loss)")


def register_signals() -> None:
    def on_signal(_signum, _frame):
        stop_event.set()

    for sig_name in ("SIGINT", "SIGTERM", "SIGBREAK"):
        sig = getattr(signal, sig_name, None)
        if sig is not None:
            signal.signal(sig, on_signal)


def check_dependencies(logger: logging.Logger) -> bool:
    """Verify required modules are importable."""
    required = ("json", "urllib.request", "logging.handlers", "ctypes", "subprocess")
    for mod in required:
        try:
            __import__(mod)
        except ImportError as exc:
            logger.critical("Missing required Python module '%s': %s", mod, exc)
            return False
    return True


def load_config(config_path: Path) -> dict[str, Any]:
    """Load and validate agent configuration from JSON file."""
    resolved = config_path if config_path.is_absolute() else (BASE_DIR / config_path)
    if not resolved.exists():
        raise FileNotFoundError(f"Config file not found: {resolved}")
    with resolved.open("r", encoding="utf-8") as fh:
        cfg = json.load(fh)
    if not isinstance(cfg, dict):
        raise ValueError(f"Config must be a JSON object: {resolved}")
    missing = [k for k in ("machine_id", "server_url", "log_dir") if not str(cfg.get(k) or "").strip()]
    if missing:
        raise ValueError(f"Missing required config key(s): {', '.join(missing)}")
    return cfg


def is_process_running(process_name: str) -> bool:
    """Return True if the given Windows process name is currently running."""
    if not process_name:
        return True
    try:
        result = subprocess.run(
            ["tasklist", "/FI", f"IMAGENAME eq {process_name}", "/FO", "CSV", "/NH"],
            capture_output=True,
            text=True,
            timeout=3,
            check=False,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
        output = result.stdout.strip().lower()
        return process_name.lower() in output and "no tasks" not in output
    except OSError:
        return False


def find_latest_log(log_dir: Path) -> Path | None:
    """Return the most recently modified cfmlog*.txt file in log_dir."""
    candidates = glob.glob(str(log_dir / "cfmlog*.txt"))
    if not candidates:
        return None
    return Path(max(candidates, key=os.path.getmtime))


def find_logs_for_date(log_dir: Path, date_str: str) -> list[Path]:
    """Return all cfmlog<YYYYMMDD>*.txt files sorted chronologically."""
    candidates = glob.glob(str(log_dir / f"cfmlog{date_str}*.txt"))
    return sorted(Path(p) for p in candidates)


def find_logs_for_prod_day(log_dir: Path, prod_date_str: str) -> list[Path]:
    """Return all cfmlog*.txt files that may contain events for prod_date_str (06:00->06:00).

    Includes any cfmlog*.txt whose mtime is on or after (prod_day_start - 2 hours),
    sorted chronologically by filename so multiple log files on the same day are
    all read in order.
    """
    base = datetime.strptime(prod_date_str, "%Y%m%d")
    window_start = base.replace(hour=6, minute=0, second=0, microsecond=0) - timedelta(hours=2)
    window_end = (base + timedelta(days=1)).replace(hour=6, minute=5, second=0, microsecond=0)
    cutoff_ts = window_start.timestamp()
    end_ts = window_end.timestamp()

    candidates = [Path(p) for p in glob.glob(str(log_dir / "cfmlog*.txt"))]
    matched: list[Path] = []
    for p in candidates:
        try:
            mtime = p.stat().st_mtime
            if mtime >= cutoff_ts:
                # Also include files whose name starts with prod_date or next_date even if mtime is later
                matched.append(p)
        except OSError:
            continue

    # Ensure explicit date-named files are always included
    next_date_str = (base + timedelta(days=1)).strftime("%Y%m%d")
    explicit = set(find_logs_for_date(log_dir, prod_date_str)) | set(find_logs_for_date(log_dir, next_date_str))
    combined = set(matched) | explicit
    return sorted(combined, key=lambda p: (p.name, p.stat().st_mtime if p.exists() else 0))


def format_duration(seconds: float) -> str:
    """Format seconds as HH:MM:SS."""
    total = max(0, int(seconds))
    h, rem = divmod(total, 3600)
    m, s = divmod(rem, 60)
    return f"{h:02d}:{m:02d}:{s:02d}"


def get_prod_date_and_shift(dt: datetime) -> tuple[str, str]:
    """Return (YYYYMMDD prod_date, shift_id) for 06:00->06:00 production day."""
    mins = dt.hour * 60 + dt.minute
    if 360 <= mins < 870:
        return dt.strftime("%Y%m%d"), "A"
    if 870 <= mins < 1380:
        return dt.strftime("%Y%m%d"), "B"
    if mins >= 1380:
        return dt.strftime("%Y%m%d"), "C"
    prev = dt - timedelta(days=1)
    return prev.strftime("%Y%m%d"), "C"


def _add_runtime_interval(
    shift_totals: dict[str, dict[str, Any]],
    target_prod_date: str,
    start_dt: datetime,
    end_dt: datetime,
) -> None:
    """Split [start_dt, end_dt] across shift boundaries into target_prod_date."""
    if end_dt <= start_dt:
        return

    base = datetime.strptime(target_prod_date, "%Y%m%d")
    windows = [
        ("A", base.replace(hour=6, minute=0, second=0, microsecond=0), base.replace(hour=14, minute=30, second=0, microsecond=0)),
        ("B", base.replace(hour=14, minute=30, second=0, microsecond=0), base.replace(hour=23, minute=0, second=0, microsecond=0)),
        ("C", base.replace(hour=23, minute=0, second=0, microsecond=0), (base + timedelta(days=1)).replace(hour=6, minute=0, second=0, microsecond=0)),
    ]
    for sid, w_start, w_end in windows:
        s = max(start_dt, w_start)
        e = min(end_dt, w_end)
        if e > s:
            shift_totals[sid]["runtime_seconds"] += (e - s).total_seconds()


class CfmDataReader:
    """Reads R-side and F-side CFM error counts and latest values from data01."""

    def __init__(self, data_dir: Path) -> None:
        self.data_dir = data_dir
        self._cache: dict[str, tuple[tuple[int, int] | None, dict[str, Any]]] = {}

    def _file_sig(self, path: Path) -> tuple[int, int] | None:
        try:
            st = path.stat()
            return (st.st_size, st.st_mtime_ns)
        except OSError:
            return None

    def _read_wave_stats(self, wav_path: Path) -> dict[str, Any]:
        stats: dict[str, Any] = {
            "wave_records": 0,
            "error_count": 0,
            "last_error_code": 0,
            "last_peak_force": None,
            "last_press_time": None,
        }
        if not wav_path.exists():
            return stats

        try:
            data = shared_read_bytes(wav_path)
        except OSError:
            return stats

        n_records = len(data) // WAVE_RECORD_SIZE
        for i in range(n_records):
            rec = data[i * WAVE_RECORD_SIZE : (i + 1) * WAVE_RECORD_SIZE]
            if rec[0:10] != WAVE_DATA_TAG:
                continue
            stats["wave_records"] += 1
            err_no = rec[19]
            if err_no != 0:
                stats["error_count"] += 1
            stats["last_error_code"] = err_no
            stats["last_peak_force"] = struct.unpack_from("<H", rec, 20)[0]
            stats["last_press_time"] = struct.unpack_from("<H", rec, 22)[0]
        return stats

    def _read_wave_shift_errors(self, wav_path: Path, file_date_str: str) -> dict[str, dict[str, dict[str, int]]]:
        """Count non-zero CFM errors per (prod_date, shift_id) using record ts_ms."""
        counts: dict[str, dict[str, dict[str, int]]] = {}
        if not wav_path.exists():
            return counts

        try:
            data = shared_read_bytes(wav_path)
            file_dt = datetime.strptime(file_date_str, "%Y%m%d")
        except (OSError, ValueError):
            return counts

        n_records = len(data) // WAVE_RECORD_SIZE
        for i in range(n_records):
            rec = data[i * WAVE_RECORD_SIZE : (i + 1) * WAVE_RECORD_SIZE]
            if rec[0:10] != WAVE_DATA_TAG:
                continue
            err_no = rec[19]
            if err_no == 0:
                continue
            ts_ms = struct.unpack_from("<I", rec, 14)[0]
            ev_dt = file_dt + timedelta(milliseconds=ts_ms)
            prod_date, shift_id = get_prod_date_and_shift(ev_dt)
            if prod_date not in counts:
                counts[prod_date] = {"A": 0, "B": 0, "C": 0}
            counts[prod_date][shift_id] += 1
        return counts

    def get_shift_error_counts(
        self,
        side: str,
        prod_date_str: str,
        exclude_predicate: Any = None,
    ) -> dict[str, int]:
        """Return shift-wise error counts {'A': n, 'B': n, 'C': n} for 06:00->06:00 prod_date_str."""
        totals = {"A": 0, "B": 0, "C": 0}
        try:
            base_dt = datetime.strptime(prod_date_str, "%Y%m%d")
        except ValueError:
            return totals
        next_date_str = (base_dt + timedelta(days=1)).strftime("%Y%m%d")

        for file_date_str in (prod_date_str, next_date_str):
            wav_path = self.data_dir / f"{side}Wav_{file_date_str}.dat"
            key = f"err_ts_{side}_{file_date_str}"
            sig = self._file_sig(wav_path)
            if key not in self._cache or self._cache[key][0] != sig:
                self._cache[key] = (sig, self._read_wave_error_timestamps(wav_path, file_date_str))
            for ev_dt in self._cache[key][1]:
                ev_prod, ev_shift = get_prod_date_and_shift(ev_dt)
                if ev_prod != prod_date_str:
                    continue
                if exclude_predicate is not None and exclude_predicate(ev_dt):
                    continue
                totals[ev_shift] += 1
        return totals

    def _read_wave_error_timestamps(self, wav_path: Path, file_date_str: str) -> list[datetime]:
        """Return list of error event datetimes from a wave file."""
        events: list[datetime] = []
        if not wav_path.exists():
            return events
        try:
            data = shared_read_bytes(wav_path)
            file_dt = datetime.strptime(file_date_str, "%Y%m%d")
        except (OSError, ValueError):
            return events

        n_records = len(data) // WAVE_RECORD_SIZE
        for i in range(n_records):
            rec = data[i * WAVE_RECORD_SIZE : (i + 1) * WAVE_RECORD_SIZE]
            if rec[0:10] != WAVE_DATA_TAG:
                continue
            if rec[19] == 0:
                continue
            ts_ms = struct.unpack_from("<I", rec, 14)[0]
            events.append(file_dt + timedelta(milliseconds=ts_ms))
        return events

    def get_shift_unique_error_wires(
        self,
        prod_date_str: str,
        exclude_predicate: Any = None,
    ) -> dict[str, int]:
        """Count unique NG wire cycles per shift, deduplicating R+F errors within 300ms."""
        totals = {"A": 0, "B": 0, "C": 0}
        try:
            base_dt = datetime.strptime(prod_date_str, "%Y%m%d")
        except ValueError:
            return totals
        next_date_str = (base_dt + timedelta(days=1)).strftime("%Y%m%d")

        sigs = []
        raw_events: list[datetime] = []
        for side in ("R", "F"):
            for fdate in (prod_date_str, next_date_str):
                wav_path = self.data_dir / f"{side}Wav_{fdate}.dat"
                sig = self._file_sig(wav_path)
                sigs.append(sig)
                cache_key = f"err_ts_{side}_{fdate}"
                if cache_key not in self._cache or self._cache[cache_key][0] != sig:
                    self._cache[cache_key] = (sig, self._read_wave_error_timestamps(wav_path, fdate))
                raw_events.extend(self._cache[cache_key][1])

        prod_events: list[tuple[datetime, str]] = []
        for ev_dt in sorted(raw_events):
            ev_prod, ev_shift = get_prod_date_and_shift(ev_dt)
            if ev_prod != prod_date_str:
                continue
            if exclude_predicate is not None and exclude_predicate(ev_dt):
                continue
            prod_events.append((ev_dt, ev_shift))

        last_ng_dt: datetime | None = None
        for ev_dt, ev_shift in prod_events:
            if last_ng_dt is not None and 0 <= (ev_dt - last_ng_dt).total_seconds() < 0.30:
                continue
            last_ng_dt = ev_dt
            totals[ev_shift] += 1

        return totals

    def _read_txt_stats(self, txt_path: Path) -> dict[str, Any]:
        stats: dict[str, Any] = {
            "reference": None,
            "tolerance_plus": None,
            "tolerance_minus": None,
            "last_detection": None,
            "detection_count": 0,
        }
        if not txt_path.exists():
            return stats

        try:
            text = txt_path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            return stats

        for line in text.splitlines():
            line = line.strip()
            if line.startswith("Tolerance+ ="):
                try:
                    stats["tolerance_plus"] = float(line.split("=", 1)[1].strip())
                except ValueError:
                    pass
            elif line.startswith("Tolerance- ="):
                try:
                    stats["tolerance_minus"] = float(line.split("=", 1)[1].strip())
                except ValueError:
                    pass
            elif line.startswith("Reference ="):
                try:
                    stats["reference"] = int(line.split("=", 1)[1].strip())
                except ValueError:
                    pass
            elif line.startswith("Detection ="):
                raw_vals = [v.strip() for v in line.split("=", 1)[1].split(",") if v.strip()]
                stats["detection_count"] += len(raw_vals)
                if raw_vals:
                    try:
                        stats["last_detection"] = int(raw_vals[-1])
                    except ValueError:
                        pass
        return stats

    def get_side_stats(self, side: str, date_str: str) -> dict[str, Any]:
        """Return cached or freshly parsed CFM stats for side ('F' or 'R')."""
        wav_path = self.data_dir / f"{side}Wav_{date_str}.dat"
        txt_path = self.data_dir / f"{side}{date_str}.txt"

        wav_key = f"wav_{side}_{date_str}"
        wav_sig = self._file_sig(wav_path)
        if wav_key not in self._cache or self._cache[wav_key][0] != wav_sig:
            self._cache[wav_key] = (wav_sig, self._read_wave_stats(wav_path))

        txt_key = f"txt_{side}_{date_str}"
        txt_sig = self._file_sig(txt_path)
        if txt_key not in self._cache or self._cache[txt_key][0] != txt_sig:
            self._cache[txt_key] = (txt_sig, self._read_txt_stats(txt_path))

        merged = dict(self._cache[wav_key][1])
        merged.update(self._cache[txt_key][1])
        return merged


class LogStateTracker:
    """Tracks live state, production count, and runtime from CFMapp logs."""

    JUDGE_IDLE_TIMEOUT_SEC = 20.0

    def __init__(self) -> None:
        self.current_date: str = ""
        self.current_file: Path | None = None
        self.file_offset: int = 0
        self.file_offsets: dict[Path, int] = {}
        self.state_code: int | None = None
        self.state_name: str = "Unknown"
        self.log_status: str = "POWER_OFF"
        self.cfm_connected: bool = False
        self.last_crimp_at: str | None = None
        self.last_heartbeat_at: str | None = None
        self.last_event: str = "Initialized"
        self.last_log_dt: datetime | None = None
        self._last_crimp_dt: datetime | None = None
        self._last_crimp_mono: float | None = None
        self._loading_history: bool = False
        self._saw_trend_in_log: bool = False
        self._trend_file_offsets: dict[Path, int] = {}
        self.detected_data_dir: Path | None = None
        self.crimp_times: deque[datetime] = deque()

        # Daily & shift-wise totals (06:00 -> next day 06:00)
        self.production_count_today: int = 0
        self.accumulated_run_sec_today: float = 0.0
        self.run_started_at: datetime | None = None
        self.teach_intervals: list[tuple[datetime, datetime]] = []
        self._teach_started_at: datetime | None = None
        self.teach_rbt_active: bool = False
        self.judge_enabled: bool = True
        self.enabled_f: bool = True
        self.enabled_r: bool = True
        self._last_active_crimp_dt: datetime | None = None
        self.shift_totals: dict[str, dict[str, Any]] = {
            "A": {"production_count": 0, "runtime_seconds": 0.0},
            "B": {"production_count": 0, "runtime_seconds": 0.0},
            "C": {"production_count": 0, "runtime_seconds": 0.0},
        }

    def is_in_teach_window(self, ev_dt: datetime) -> bool:
        """Return True if ev_dt falls inside a Teach/Setup (state 5 or 6) interval."""
        pad = timedelta(seconds=1)
        for start_dt, end_dt in self.teach_intervals:
            if (start_dt - pad) <= ev_dt <= (end_dt + pad):
                return True
        if self._teach_started_at is not None and ev_dt >= (self._teach_started_at - pad):
            return True
        return False

    def _prune_crimps(self, now: datetime | None = None) -> None:
        cutoff = (now or datetime.now()) - timedelta(hours=1)
        while self.crimp_times and self.crimp_times[0] < cutoff:
            self.crimp_times.popleft()

    def get_pcs_per_hr(self) -> int:
        self._prune_crimps()
        return len(self.crimp_times)

    def get_runtime_seconds(self, now: datetime | None = None) -> float:
        return round(self.accumulated_run_sec_today, 1)

    def get_shift_totals(self, now: datetime | None = None) -> dict[str, dict[str, Any]]:
        return {
            sid: {
                "production_count": int(vals["production_count"]),
                "runtime_seconds": round(float(vals["runtime_seconds"]), 1),
            }
            for sid, vals in self.shift_totals.items()
        }

    def _add_crimp_runtime(self, ev_dt: datetime) -> None:
        if self._last_active_crimp_dt is not None:
            gap = (ev_dt - self._last_active_crimp_dt).total_seconds()
            if 0 < gap <= ACTIVE_CRIMP_GAP_MAX_SEC:
                self.accumulated_run_sec_today += gap
                if self.current_date:
                    _add_runtime_interval(self.shift_totals, self.current_date, self._last_active_crimp_dt, ev_dt)
        self._last_active_crimp_dt = ev_dt

    def _update_runtime(self, prev_status: str, new_status: str, ts_dt: datetime | None) -> None:
        if new_status != "RUNNING":
            self.run_started_at = None
        elif prev_status != "RUNNING":
            self.run_started_at = ts_dt or datetime.now()

    def process_line(self, line: str) -> bool:
        """Parse one log line. Return True if status or state_code changed."""
        line = line.lstrip("\ufeff").strip()
        if not line:
            return False

        ts_str: str | None = None
        ts_dt: datetime | None = None
        body = line
        m_ts = RE_TIMESTAMP.match(line)
        if m_ts:
            ts_str = m_ts.group(1).replace("/", "-").replace(" ", "T")
            try:
                ts_dt = datetime.fromisoformat(ts_str)
                self.last_log_dt = ts_dt
            except ValueError:
                ts_dt = None
            body = m_ts.group(2)

        prev_status = self.log_status
        prev_code = self.state_code
        prev_judge = self.judge_enabled

        if "rdoJudge.Tag=0" in body:
            self.judge_enabled = False
        elif "rdoJudge.Tag=1" in body:
            self.judge_enabled = True

        m_state = RE_STATE.search(body)
        if m_state:
            code = int(m_state.group(1))
            name, status = TCM_STATES.get(code, (f"State({code})", "POWER_OFF"))
            self.state_code = code
            self.state_name = name
            self.log_status = status
            self.cfm_connected = code >= 2
            self.last_event = f"State -> {name} ({code})"
        elif "Act Mode Changed, Teach_Rbt, True" in body:
            self.teach_rbt_active = True
        elif "Act Mode Changed, Teach_Rbt, False" in body:
            self.teach_rbt_active = False
        elif "[START指示メッセージ受信 from PcControl]" in body:
            self.log_status = "RUNNING"
            if not self._loading_history:
                self._last_crimp_mono = time.monotonic()
            self.cfm_connected = True
            self.last_event = "START received from PcControl"
        elif "[CFM停止メッセージ受信 from PcControl]" in body:
            self.log_status = "IDLE"
            self.cfm_connected = True
            self.last_event = "STOP received from PcControl"
        elif (
            "Link State Changed, CFMapp.Action.Offline" in body
            or "System.IO.IOException" in body
            or "System.ObjectDisposedException" in body
        ):
            self.state_code = 1
            self.state_name = "OffLineState"
            self.log_status = "POWER_OFF"
            self.cfm_connected = False
            self.last_event = "Link Offline"
        elif "Link State Changed, CFMapp.Action.Online" in body:
            self.cfm_connected = True
            if self.log_status == "POWER_OFF":
                self.log_status = "IDLE"
            self.last_event = "Link Online"
        elif "チャネル有効無効変更メッセージ受信" in body:
            mc = RE_CHANNEL_ENABLE.search(body)
            if mc:
                self.enabled_f = mc.group(1) == "1"
                self.enabled_r = mc.group(2) == "1"
        elif "cfmReceiveMessage : 103" in body or "cfmReceiveMessage: 103" in body:
            if ts_str:
                self.last_crimp_at = ts_str
            if self.state_code == 4:
                self.log_status = "RUNNING"
                if not self._loading_history:
                    self._last_crimp_mono = time.monotonic()
            self.cfm_connected = True
        elif "Writing Trend File" in body:
            self._saw_trend_in_log = True
            m_trend = RE_TREND_FILE.search(body)
            if m_trend:
                t_name = Path(m_trend.group(1).strip()).name.upper()
                is_f = t_name.startswith("F")
                is_r = t_name.startswith("R")
                count_this = (is_f and self.enabled_f) or (is_r and (not self.enabled_f) and self.enabled_r)
                ev_dt = ts_dt or datetime.now()
                if self.state_code != 5 and count_this:
                    self._last_crimp_dt = ev_dt
                    ev_prod_date, ev_shift = get_prod_date_and_shift(ev_dt)
                    if not self.current_date or ev_prod_date == self.current_date:
                        self.production_count_today += 1
                        self.shift_totals[ev_shift]["production_count"] += 1
                    self._add_crimp_runtime(ev_dt)
                    if ts_dt:
                        self.crimp_times.append(ts_dt)
                        self._prune_crimps()
                if self.state_code == 4:
                    self.log_status = "RUNNING"
                    if not self._loading_history:
                        self._last_crimp_mono = time.monotonic()
                if ts_str:
                    self.last_crimp_at = ts_str
                self.cfm_connected = True
        elif "cfmReceiveMessage : 107" in body or "cfmReceiveMessage: 107" in body:
            if ts_str:
                self.last_heartbeat_at = ts_str
            self.cfm_connected = True
        else:
            m_wave = RE_WAVE_FILE.search(body)
            if m_wave:
                wave_path = Path(m_wave.group(1).strip())
                if wave_path.name.lower().startswith(("rwav_", "fwav_")) and wave_path.parent.exists():
                    self.detected_data_dir = wave_path.parent

        self._update_runtime(prev_status, self.log_status, ts_dt)
        if ts_dt is not None:
            was_non_judge = (prev_code in (5, 6, 7)) or (not prev_judge)
            is_non_judge_now = (self.state_code in (5, 6, 7)) or (not self.judge_enabled)
            if not was_non_judge and is_non_judge_now:
                self._teach_started_at = ts_dt
            elif was_non_judge and not is_non_judge_now and self._teach_started_at is not None:
                if ts_dt >= self._teach_started_at:
                    self.teach_intervals.append((self._teach_started_at, ts_dt))
                self._teach_started_at = None
        return (self.log_status != prev_status) or (self.state_code != prev_code)

    def _load_today_history(self, log_dir: Path, date_str: str) -> None:
        """Scan all cfmlog files for the 06:00->06:00 production day."""
        self.current_date = date_str
        self.production_count_today = 0
        self.accumulated_run_sec_today = 0.0
        self.run_started_at = None
        self.teach_intervals.clear()
        self._teach_started_at = None
        self.judge_enabled = True
        self._last_crimp_dt = None
        self._last_crimp_mono = None
        self._loading_history = True
        self._saw_trend_in_log = False
        self._trend_file_offsets.clear()
        self.crimp_times.clear()
        self.file_offsets.clear()
        self.shift_totals = {
            "A": {"production_count": 0, "runtime_seconds": 0.0},
            "B": {"production_count": 0, "runtime_seconds": 0.0},
            "C": {"production_count": 0, "runtime_seconds": 0.0},
        }

        logs = find_logs_for_prod_day(log_dir, date_str)
        for path in logs:
            try:
                with path.open("r", encoding="utf-8", errors="replace") as fh:
                    for line in fh:
                        self.process_line(line)
                    offset = fh.tell()
                    self.file_offsets[path] = offset
                    self.file_offset = offset
                self.current_file = path
            except OSError:
                continue

        if not self._saw_trend_in_log:
            self._poll_trend_fallback(log_dir, date_str, is_live=False)

        self._loading_history = False
        if self.state_code == 4:
            if (
                self._last_crimp_dt is not None
                and 0 <= (datetime.now() - self._last_crimp_dt).total_seconds() <= self.JUDGE_IDLE_TIMEOUT_SEC
            ):
                self.log_status = "RUNNING"
                self._last_crimp_mono = time.monotonic()
            else:
                self.log_status = "IDLE"

        if self.current_file is not None:
            self.last_event = f"Tracking {self.current_file.name}"

    def _poll_trend_fallback(self, log_dir: Path, date_str: str, is_live: bool) -> bool:
        """Fallback for older pc_TCM (e.g. C&C 05) that writes data01/FYYYYMMDD.txt without logging 'Writing Trend File'."""
        data_dir = self.detected_data_dir or (log_dir.parent / "data01")
        if not data_dir.exists():
            return False

        try:
            base_dt = datetime.strptime(date_str, "%Y%m%d")
        except ValueError:
            return False
        next_str = (base_dt + timedelta(days=1)).strftime("%Y%m%d")
        side = "F" if self.enabled_f or not self.enabled_r else "R"

        got_crimp = False
        for cal_d in (date_str, next_str):
            t_path = data_dir / f"{side}{cal_d}.txt"
            if not t_path.exists():
                continue
            prev_off = self._trend_file_offsets.get(t_path, 0)
            try:
                size = t_path.stat().st_size
                if size < prev_off:
                    prev_off = 0
                if size == prev_off:
                    continue
                with open_shared_read(t_path) as fh:
                    fh.seek(prev_off)
                    raw_chunk = fh.read()
                    last_nl = raw_chunk.rfind(b"\n")
                    if last_nl == -1:
                        continue
                    text = raw_chunk[: last_nl + 1].decode("utf-8", errors="replace")
                    self._trend_file_offsets[t_path] = prev_off + last_nl + 1
                cal_base = datetime.strptime(cal_d, "%Y%m%d")
                for line in text.splitlines():
                    mt = RE_TREND_TIME.match(line.strip())
                    if not mt:
                        continue
                    hh, mm, ss = map(int, mt.groups())
                    ev_dt = cal_base.replace(hour=hh, minute=mm, second=ss)
                    ev_prod_date, ev_shift = get_prod_date_and_shift(ev_dt)
                    if ev_prod_date != date_str or self.is_in_teach_window(ev_dt):
                        continue
                    self._last_crimp_dt = ev_dt
                    self.production_count_today += 1
                    self.shift_totals[ev_shift]["production_count"] += 1
                    self._add_crimp_runtime(ev_dt)
                    self.crimp_times.append(ev_dt)
                    self._prune_crimps(ev_dt if not is_live else None)
                    self.last_crimp_at = ev_dt.isoformat(timespec="seconds")
                    got_crimp = True
            except OSError:
                continue

        if got_crimp and is_live and self.state_code == 4:
            prev_st = self.log_status
            self.log_status = "RUNNING"
            self._last_crimp_mono = time.monotonic()
            return prev_st != self.log_status
        return False

    def poll_log(self, log_dir: Path, date_str: str) -> bool:
        """Load today's logs on startup/rollover, then tail all active files."""
        if self.current_date != date_str:
            self._load_today_history(log_dir, date_str)
            return True

        logs = find_logs_for_prod_day(log_dir, date_str)
        if not logs:
            return False

        changed = False
        for path in logs:
            prev_offset = self.file_offsets.get(path, 0)
            try:
                size = path.stat().st_size
                if size < prev_offset:
                    prev_offset = 0
                if size == prev_offset:
                    continue

                with open_shared_read(path) as fh:
                    fh.seek(prev_offset)
                    raw_chunk = fh.read()
                    last_nl = raw_chunk.rfind(b"\n")
                    if last_nl == -1:
                        continue
                    complete_chunk = raw_chunk[: last_nl + 1].decode("utf-8", errors="replace")
                    new_offset = prev_offset + last_nl + 1
                    self.file_offsets[path] = new_offset
                    self.file_offset = new_offset

                self.current_file = path
                for line in complete_chunk.splitlines():
                    if self.process_line(line):
                        changed = True
            except OSError as exc:
                self.last_event = f"Log read error: {exc}"

        if not self._saw_trend_in_log:
            if self._poll_trend_fallback(log_dir, date_str, is_live=True):
                changed = True

        if (
            self.state_code == 4
            and self.log_status == "RUNNING"
            and (
                self._last_crimp_mono is None
                or (time.monotonic() - self._last_crimp_mono) > self.JUDGE_IDLE_TIMEOUT_SEC
            )
        ):
            self.log_status = "IDLE"
            changed = True

        return changed


class ProMXTracker:
    """Tracks Soltec ProMX_X (CFMMX2) CSV logs (C:\\Soltec\\ProMX_X\\Data\\Log\\YYYYMMDD.csv)."""

    IDLE_TIMEOUT_SEC = 90.0

    def __init__(self, idle_timeout_sec: float = IDLE_TIMEOUT_SEC) -> None:
        self.idle_timeout_sec: float = max(15.0, float(idle_timeout_sec))
        self.current_date: str = ""
        self.current_file: Path | None = None
        self.file_offsets: dict[Path, int] = {}
        self.log_status: str = "IDLE"
        self.state_code: int = 2
        self.state_name: str = "ProMX_Idle"
        self.cfm_connected: bool = True
        self.last_crimp_at: str | None = None
        self.last_heartbeat_at: str | None = None
        self.last_event: str = "Initialized"
        self.last_log_dt: datetime | None = None
        self.detected_data_dir: Path | None = None
        self.crimp_times: deque[datetime] = deque()

        self.production_count_today: int = 0
        self.shift_totals: dict[str, dict[str, Any]] = {
            "A": {"production_count": 0, "runtime_seconds": 0.0},
            "B": {"production_count": 0, "runtime_seconds": 0.0},
            "C": {"production_count": 0, "runtime_seconds": 0.0},
        }
        self.shift_errors_f: dict[str, int] = {"A": 0, "B": 0, "C": 0}
        self.shift_errors_r: dict[str, int] = {"A": 0, "B": 0, "C": 0}
        self._pending_ch: str | None = None
        self._pending_bad_ch: str | None = None
        self._pending_bad_shift: str | None = None
        self._active_mins: dict[str, set[str]] = {"A": set(), "B": set(), "C": set()}
        self._last_activity_mono: float | None = None
        self._last_runtime_mono: float | None = None

    def is_in_teach_window(self, _ev_dt: datetime) -> bool:
        return False

    def _prune_crimps(self, now: datetime | None = None) -> None:
        cutoff = (now or datetime.now()) - timedelta(hours=1)
        while self.crimp_times and self.crimp_times[0] < cutoff:
            self.crimp_times.popleft()

    def get_pcs_per_hr(self) -> int:
        self._prune_crimps()
        return len(self.crimp_times)

    def get_shift_totals(self, now: datetime | None = None) -> dict[str, dict[str, Any]]:
        return {
            sid: {
                "production_count": int(vals["production_count"]),
                "runtime_seconds": round(float(vals["runtime_seconds"]), 1),
            }
            for sid, vals in self.shift_totals.items()
        }

    @staticmethod
    def _parse_soltec_dt(raw: str) -> datetime | None:
        parts = raw.strip().split()
        if len(parts) < 3:
            return None
        try:
            y, m, d = map(int, parts[0].split("/"))
            hh, mm = map(int, parts[1].split(":"))
            ampm = parts[2].upper()
            if ampm == "PM" and hh < 12:
                hh += 12
            elif ampm == "AM" and hh == 12:
                hh = 0
            return datetime(y, m, d, hh, mm, 0)
        except (ValueError, IndexError):
            return None

    def _process_csv_row(
        self,
        row: list[str],
        date_str: str,
        is_live: bool,
        clock_offset: timedelta = timedelta(0),
    ) -> bool:
        # Columns: 0=CH, 3=Mode, 5=T1 Judge, 7=T2 Judge, 9=T3 Judge, 11=TD Judge, 25=Date
        if len(row) < 26:
            return False
        ch = row[0].strip()
        if ch not in ("1", "2"):
            return False
        mode = row[3].strip().upper()
        raw_dt = self._parse_soltec_dt(row[25])
        if raw_dt is None:
            return False

        ev_dt = datetime.now() if is_live else (raw_dt - clock_offset)
        ev_prod_date, ev_shift = get_prod_date_and_shift(ev_dt)
        if ev_prod_date != date_str:
            return False

        self.last_log_dt = ev_dt
        if mode != "OPE":
            return False

        is_bad = any(
            row[idx].strip().upper() != "GOOD"
            for idx in (5, 7, 9, 11)
        )
        if is_bad:
            if ch == "1":
                self.shift_errors_f[ev_shift] += 1
            else:
                self.shift_errors_r[ev_shift] += 1
            if self._pending_ch is not None and self._pending_ch != ch:
                # First end of this wire was tentatively counted; roll it back because second end failed CFM
                if self.production_count_today > 0:
                    self.production_count_today -= 1
                if self.shift_totals[ev_shift]["production_count"] > 0:
                    self.shift_totals[ev_shift]["production_count"] -= 1
                if self.crimp_times:
                    self.crimp_times.pop()
                self._pending_ch = None
            else:
                self._pending_bad_ch = ch
                self._pending_bad_shift = ev_shift
            return True

        if self._pending_bad_ch is not None:
            if self._pending_bad_ch != ch and self._pending_bad_shift == ev_shift:
                # Second end of a wire whose first end failed CFM; do not count as good production
                self._pending_bad_ch = None
                self._pending_bad_shift = None
                return True
            self._pending_bad_ch = None
            self._pending_bad_shift = None

        # Pair CH=1 and CH=2 on the same wire; single-ended repeats increment immediately
        if self._pending_ch is None:
            self._pending_ch = ch
            self.production_count_today += 1
            self.shift_totals[ev_shift]["production_count"] += 1
            self.crimp_times.append(ev_dt)
        elif self._pending_ch != ch:
            self._pending_ch = None
        else:
            self._pending_ch = ch
            self.production_count_today += 1
            self.shift_totals[ev_shift]["production_count"] += 1
            self.crimp_times.append(ev_dt)

        if not is_live:
            min_key = ev_dt.strftime("%Y-%m-%d %H:%M")
            if min_key not in self._active_mins[ev_shift]:
                self._active_mins[ev_shift].add(min_key)
                self.shift_totals[ev_shift]["runtime_seconds"] += 60.0
        else:
            self.last_crimp_at = datetime.now().isoformat(timespec="milliseconds")

        return True

    def _csv_paths_for_prod_day(self, log_dir: Path, date_str: str) -> list[Path]:
        base_dt = datetime.strptime(date_str, "%Y%m%d")
        next_str = (base_dt + timedelta(days=1)).strftime("%Y%m%d")
        paths = []
        for d in (date_str, next_str):
            p = log_dir / f"{d}.csv"
            if p.exists():
                paths.append(p)
        return paths

    def _load_today_history(self, log_dir: Path, date_str: str) -> None:
        self.current_date = date_str
        self.current_file = None
        self.file_offsets.clear()
        self.production_count_today = 0
        self.shift_totals = {
            "A": {"production_count": 0, "runtime_seconds": 0.0},
            "B": {"production_count": 0, "runtime_seconds": 0.0},
            "C": {"production_count": 0, "runtime_seconds": 0.0},
        }
        self.shift_errors_f = {"A": 0, "B": 0, "C": 0}
        self.shift_errors_r = {"A": 0, "B": 0, "C": 0}
        self._pending_ch = None
        self._pending_bad_ch = None
        self._pending_bad_shift = None
        self._active_mins = {"A": set(), "B": set(), "C": set()}
        self.crimp_times.clear()

        for path in self._csv_paths_for_prod_day(log_dir, date_str):
            try:
                st = path.stat()
                mtime_dt = datetime.fromtimestamp(st.st_mtime)
                raw = shared_read_bytes(path)
                last_nl = raw.rfind(b"\n")
                if last_nl == -1:
                    continue
                text = raw[: last_nl + 1].decode("utf-8", errors="replace")
                self.file_offsets[path] = last_nl + 1
                self.current_file = path

                parsed_rows = list(csv.reader(io.StringIO(text)))
                clock_offset = timedelta(0)
                for r in reversed(parsed_rows):
                    if len(r) >= 26:
                        last_csv_dt = self._parse_soltec_dt(r[25])
                        if last_csv_dt is not None:
                            diff = last_csv_dt - mtime_dt
                            if abs(diff.total_seconds()) > 600:
                                clock_offset = diff
                            break

                for row in parsed_rows:
                    self._process_csv_row(row, date_str, is_live=False, clock_offset=clock_offset)
            except OSError:
                continue

        self._prune_crimps()
        now_mono = time.monotonic()
        self._loading_history = False
        if self.state_code == 4:
            if (
                self._last_crimp_dt is not None
                and 0 <= (datetime.now() - self._last_crimp_dt).total_seconds() <= self.JUDGE_IDLE_TIMEOUT_SEC
            ):
                self.log_status = "RUNNING"
                self._last_crimp_mono = time.monotonic()
            else:
                self.log_status = "IDLE"

        if self.current_file is not None:
            self.last_event = f"Tracking {self.current_file.name}"
            try:
                age = time.time() - self.current_file.stat().st_mtime
                if 0 <= age <= self.idle_timeout_sec:
                    self.log_status = "RUNNING"
                    self.state_code = 4
                    self.state_name = "ProMX_Running"
                    self._last_activity_mono = now_mono
                    self._last_runtime_mono = now_mono
            except OSError:
                pass

    def _poll_trend_fallback(self, log_dir: Path, date_str: str, is_live: bool) -> bool:
        """Fallback for older pc_TCM (e.g. C&C 05) that writes data01/FYYYYMMDD.txt without logging 'Writing Trend File'."""
        data_dir = self.detected_data_dir or (log_dir.parent / "data01")
        if not data_dir.exists():
            return False

        try:
            base_dt = datetime.strptime(date_str, "%Y%m%d")
        except ValueError:
            return False
        next_str = (base_dt + timedelta(days=1)).strftime("%Y%m%d")
        side = "F" if self.enabled_f or not self.enabled_r else "R"

        got_crimp = False
        for cal_d in (date_str, next_str):
            t_path = data_dir / f"{side}{cal_d}.txt"
            if not t_path.exists():
                continue
            prev_off = self._trend_file_offsets.get(t_path, 0)
            try:
                size = t_path.stat().st_size
                if size < prev_off:
                    prev_off = 0
                if size == prev_off:
                    continue
                with open_shared_read(t_path) as fh:
                    fh.seek(prev_off)
                    raw_chunk = fh.read()
                    last_nl = raw_chunk.rfind(b"\n")
                    if last_nl == -1:
                        continue
                    text = raw_chunk[: last_nl + 1].decode("utf-8", errors="replace")
                    self._trend_file_offsets[t_path] = prev_off + last_nl + 1
                cal_base = datetime.strptime(cal_d, "%Y%m%d")
                for line in text.splitlines():
                    mt = RE_TREND_TIME.match(line.strip())
                    if not mt:
                        continue
                    hh, mm, ss = map(int, mt.groups())
                    ev_dt = cal_base.replace(hour=hh, minute=mm, second=ss)
                    ev_prod_date, ev_shift = get_prod_date_and_shift(ev_dt)
                    if ev_prod_date != date_str or self.is_in_teach_window(ev_dt):
                        continue
                    self._last_crimp_dt = ev_dt
                    self.production_count_today += 1
                    self.shift_totals[ev_shift]["production_count"] += 1
                    self._add_crimp_runtime(ev_dt)
                    self.crimp_times.append(ev_dt)
                    self._prune_crimps(ev_dt if not is_live else None)
                    self.last_crimp_at = ev_dt.isoformat(timespec="seconds")
                    got_crimp = True
            except OSError:
                continue

        if got_crimp and is_live and self.state_code == 4:
            prev_st = self.log_status
            self.log_status = "RUNNING"
            self._last_crimp_mono = time.monotonic()
            return prev_st != self.log_status
        return False

    def poll_log(self, log_dir: Path, date_str: str) -> bool:
        if self.current_date != date_str:
            self._load_today_history(log_dir, date_str)
            return True

        prev_status = self.log_status
        now_mono = time.monotonic()
        got_new_ope = False

        for path in self._csv_paths_for_prod_day(log_dir, date_str):
            prev_offset = self.file_offsets.get(path, 0)
            try:
                size = path.stat().st_size
                if size < prev_offset:
                    prev_offset = 0
                if size == prev_offset:
                    continue
                with open_shared_read(path) as fh:
                    fh.seek(prev_offset)
                    raw_chunk = fh.read()
                    last_nl = raw_chunk.rfind(b"\n")
                    if last_nl == -1:
                        continue
                    text = raw_chunk[: last_nl + 1].decode("utf-8", errors="replace")
                    self.file_offsets[path] = prev_offset + last_nl + 1
                self.current_file = path
                for row in csv.reader(io.StringIO(text)):
                    if self._process_csv_row(row, date_str, is_live=True):
                        got_new_ope = True
            except OSError as exc:
                self.last_event = f"CSV read error: {exc}"

        if got_new_ope:
            self.log_status = "RUNNING"
            self.state_code = 4
            self.state_name = "ProMX_Running"
            if self._last_runtime_mono is not None:
                dt_sec = min(self.idle_timeout_sec, max(0.0, now_mono - self._last_runtime_mono))
                _p_date, sid = get_prod_date_and_shift(datetime.now())
                self.shift_totals[sid]["runtime_seconds"] += dt_sec
            self._last_activity_mono = now_mono
            self._last_runtime_mono = now_mono
            self.last_heartbeat_at = datetime.now().isoformat(timespec="milliseconds")
        elif self.log_status == "RUNNING":
            if self._last_activity_mono is not None and (now_mono - self._last_activity_mono) <= self.idle_timeout_sec:
                if self._last_runtime_mono is not None:
                    dt_sec = max(0.0, now_mono - self._last_runtime_mono)
                    _p_date, sid = get_prod_date_and_shift(datetime.now())
                    self.shift_totals[sid]["runtime_seconds"] += dt_sec
                self._last_runtime_mono = now_mono
            else:
                self.log_status = "IDLE"
                self.state_code = 2
                self.state_name = "ProMX_Idle"
                self._last_runtime_mono = None

        self._prune_crimps()
        return self.log_status != prev_status


def detect_software_mode(cfg: dict[str, Any]) -> tuple[str, Path, Path]:
    """Return (mode, log_dir, data_dir) supporting both pc_TCM and Soltec ProMX_X."""
    sw = str(cfg.get("software_type") or "auto").strip().lower()
    cfg_log = Path(cfg.get("log_dir", r"C:\pc_TCM\bin\Log"))
    cfg_data = Path(cfg.get("data_dir") or (cfg_log.parent / "data01"))
    promx_default = Path(cfg.get("promx_log_dir") or r"C:\Soltec\ProMX_X\Data\Log")

    if sw == "promx":
        p_log = cfg_log if list(cfg_log.glob("*.csv")) else promx_default
        if cfg_log.exists() and not list(cfg_log.glob("cfmlog*.txt")):
            p_log = cfg_log
        return "promx", p_log, p_log.parent
    if sw == "pc_tcm":
        return "pc_tcm", cfg_log, cfg_data

    # Auto-detect: prefer pc_TCM if cfmlog*.txt or pc_TCM Log dir exists
    if cfg_log.exists() and list(cfg_log.glob("cfmlog*.txt")):
        return "pc_tcm", cfg_log, cfg_data
    if cfg_log.exists() and list(cfg_log.glob("*.csv")):
        return "promx", cfg_log, cfg_log.parent
    if promx_default.exists():
        return "promx", promx_default, promx_default.parent
    return "pc_tcm", cfg_log, cfg_data


def post_status(server_url: str, payload: dict[str, Any], timeout: float) -> tuple[bool, str | None]:
    """Send status JSON to the LAN server via HTTP POST. Returns (ok, error_msg)."""
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        server_url,
        data=data,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if 200 <= resp.status < 300:
                return True, None
            return False, f"HTTP {resp.status}"
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        return False, str(exc)


def build_payload(
    cfg: dict[str, Any],
    tracker: LogStateTracker | ProMXTracker,
    cfm_reader: CfmDataReader,
    proc_running: bool,
    date_str: str,
) -> dict[str, Any]:
    """Assemble the status payload for the server."""
    is_promx = isinstance(tracker, ProMXTracker)
    require_proc = bool(cfg.get("require_process", not is_promx))
    if is_promx and cfg.get("process_name", "CFMapp.exe") == "CFMapp.exe" and not cfg.get("promx_process_name"):
        require_proc = False

    if require_proc and not proc_running:
        effective_status = "POWER_OFF"
        state_name = "ProcessNotRunning"
        cfm_connected = False
    else:
        effective_status = tracker.log_status
        state_name = tracker.state_name
        cfm_connected = tracker.cfm_connected

    now_dt = datetime.now()
    runtime_ref = (
        tracker.last_log_dt
        if (require_proc and not proc_running and tracker.last_log_dt is not None)
        else now_dt
    )
    shifts = tracker.get_shift_totals(now=runtime_ref)

    if is_promx:
        shift_err_f = dict(tracker.shift_errors_f)
        shift_err_r = dict(tracker.shift_errors_r)
        for sid in ("A", "B", "C"):
            shifts[sid]["cfm_error_f"] = shift_err_f.get(sid, 0)
            shifts[sid]["cfm_error_r"] = shift_err_r.get(sid, 0)
        cfm_f = {"error_count": sum(shift_err_f.values()), "wave_records": 0, "last_value": None, "last_time": None}
        cfm_r = {"error_count": sum(shift_err_r.values()), "wave_records": 0, "last_value": None, "last_time": None}
    else:
        if tracker.detected_data_dir is not None and tracker.detected_data_dir != cfm_reader.data_dir:
            cfm_reader.data_dir = tracker.detected_data_dir
            cfm_reader._cache.clear()

        shift_err_f = cfm_reader.get_shift_error_counts("F", date_str, exclude_predicate=tracker.is_in_teach_window)
        shift_err_r = cfm_reader.get_shift_error_counts("R", date_str, exclude_predicate=tracker.is_in_teach_window)
        shift_ng_wires = cfm_reader.get_shift_unique_error_wires(date_str, exclude_predicate=tracker.is_in_teach_window)
        for sid in ("A", "B", "C"):
            shifts[sid]["cfm_error_f"] = shift_err_f.get(sid, 0)
            shifts[sid]["cfm_error_r"] = shift_err_r.get(sid, 0)
            shifts[sid]["production_count"] = max(
                0, shifts[sid]["production_count"] - shift_ng_wires.get(sid, 0)
            )

        cal_date = now_dt.strftime("%Y%m%d")
        if date_str and date_str != cal_date:
            f_prev = cfm_reader.get_side_stats("F", date_str)
            r_prev = cfm_reader.get_side_stats("R", date_str)
            f_curr = cfm_reader.get_side_stats("F", cal_date)
            r_curr = cfm_reader.get_side_stats("R", cal_date)
            cfm_f = {**f_prev, **f_curr, "wave_records": f_prev["wave_records"] + f_curr["wave_records"]}
            cfm_r = {**r_prev, **r_curr, "wave_records": r_prev["wave_records"] + r_curr["wave_records"]}
        else:
            target_date = date_str or cal_date
            cfm_f = cfm_reader.get_side_stats("F", target_date)
            cfm_r = cfm_reader.get_side_stats("R", target_date)

        cfm_f["error_count"] = sum(shift_err_f.values())
        cfm_r["error_count"] = sum(shift_err_r.values())

    runtime_sec = round(sum(s["runtime_seconds"] for s in shifts.values()), 1)
    prod_day_total = sum(s["production_count"] for s in shifts.values())

    return {
        "machine_id": cfg["machine_id"],
        "machine_name": cfg.get("machine_name", cfg["machine_id"]),
        "status": effective_status,
        "state_code": tracker.state_code,
        "state_name": state_name,
        "pcs_per_hr": tracker.get_pcs_per_hr(),
        "production_count_today": prod_day_total if prod_day_total > 0 else tracker.production_count_today,
        "runtime_seconds_today": runtime_sec,
        "runtime_formatted_today": format_duration(runtime_sec),
        "prod_date": f"{date_str[:4]}-{date_str[4:6]}-{date_str[6:8]}",
        "shifts": shifts,
        "cfm_f": cfm_f,
        "cfm_r": cfm_r,
        "cfm_error_total_today": cfm_f["error_count"] + cfm_r["error_count"],
        "process_running": proc_running,
        "cfm_connected": cfm_connected,
        "last_crimp_at": tracker.last_crimp_at,
        "last_heartbeat_at": tracker.last_heartbeat_at,
        "last_event": tracker.last_event,
        "log_file": tracker.current_file.name if tracker.current_file else None,
        "timestamp": datetime.now().isoformat(timespec="milliseconds"),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Production PC CFMapp status agent")
    parser.add_argument(
        "--config",
        default=str(BASE_DIR / "config.json"),
        help="Path to config.json",
    )
    parser.add_argument(
        "--date",
        default=None,
        help="Override YYYYMMDD date (useful for testing against archived logs)",
    )
    parser.add_argument("--once", action="store_true", help="Send one update and exit")
    parser.add_argument(
        "--crash-after",
        type=float,
        default=None,
        help="Simulated crash with exit code 1 after N seconds (for service recovery testing).",
    )
    parser.add_argument(
        "--hang-after",
        type=float,
        default=None,
        help="Stop ticking after N seconds while staying alive (for watchdog testing).",
    )
    args = parser.parse_args()

    logger = setup_logging()
    register_signals()

    py_ver = " ".join(sys.version.splitlines())
    logger.info(
        "Startup | version=%s | pid=%d | exe=%s | python=%s | cwd=%s | user=%s | console=%s",
        VERSION,
        os.getpid(),
        sys.executable,
        py_ver,
        os.getcwd(),
        getpass.getuser(),
        has_console(),
    )

    if not check_dependencies(logger):
        return 1

    if not acquire_lock(logger):
        return 1

    check_previous_run(logger)

    try:
        cfg = load_config(Path(args.config))
    except (OSError, ValueError) as exc:
        logger.critical("Fatal config error: %s", exc)
        if LOCK_FILE.exists():
            try:
                if LOCK_FILE.read_text(encoding="utf-8").strip() == str(os.getpid()):
                    LOCK_FILE.unlink()
            except OSError:
                pass
        return 1

    sw_mode, log_dir, data_dir = detect_software_mode(cfg)
    server_url = cfg["server_url"]
    heartbeat_sec = float(cfg.get("heartbeat_interval_sec", 2.0))
    poll_sec = max(0.1, float(cfg.get("poll_interval_sec", 0.5)))
    timeout_sec = max(1.0, float(cfg.get("request_timeout_sec", 3.0)))
    process_name = (
        cfg.get("promx_process_name", "")
        if sw_mode == "promx"
        else cfg.get("process_name", "CFMapp.exe")
    )
    watchdog_sec = max(30.0, float(cfg.get("watchdog_minutes", DEFAULT_WATCHDOG_MINUTES)) * 60.0)
    gap_threshold_sec = max(3.0 * poll_sec, 10.0)

    promx_idle_timeout = float(cfg.get("promx_idle_timeout_sec", ProMXTracker.IDLE_TIMEOUT_SEC))
    tracker: LogStateTracker | ProMXTracker = (
        ProMXTracker(idle_timeout_sec=promx_idle_timeout)
        if sw_mode == "promx"
        else LogStateTracker()
    )
    cfm_reader = CfmDataReader(data_dir)
    last_sent_at = 0.0
    last_hb_file_wall = 0.0
    last_effective_status: str | None = None
    network_ok: bool | None = None
    backoff_sec = BACKOFF_MIN_SEC
    next_retry_mono = 0.0

    start_wall = time.time()
    last_progress_mono = time.monotonic()
    last_sleep_end_wall: float | None = None
    tick = 0
    hanging = False

    def watchdog_loop() -> None:
        while not stop_event.wait(10.0):
            stalled = time.monotonic() - last_progress_mono
            if stalled > watchdog_sec:
                logger.critical(
                    "Watchdog timeout: no main loop progress for %.1fs (limit %.1fs); exiting for restart",
                    stalled,
                    watchdog_sec,
                )
                os._exit(1)

    wd_thread = threading.Thread(target=watchdog_loop, name="watchdog", daemon=True)
    wd_thread.start()

    logger.info(
        "Configured machine_id=%s | mode=%s | server_url=%s | log_dir=%s | data_dir=%s",
        cfg["machine_id"],
        sw_mode,
        server_url,
        log_dir,
        data_dir,
    )

    try:
        while not stop_event.is_set():
            now_wall = time.time()
            uptime = now_wall - start_wall

            if args.crash_after is not None and uptime >= args.crash_after:
                logger.error("Simulated crash triggered after %.1fs (--crash-after)", uptime)
                return 1

            if args.hang_after is not None and uptime >= args.hang_after and not hanging:
                hanging = True
                logger.warning("Simulated hang triggered after %.1fs (--hang-after); stopping ticks", uptime)

            if not hanging:
                try:
                    tick += 1
                    if last_sleep_end_wall is not None:
                        gap = now_wall - last_sleep_end_wall
                        if gap > gap_threshold_sec:
                            logger.warning(
                                "Gap detected: %.1fs since last tick (possible sleep/hibernate/freeze)",
                                gap,
                            )
                            # Reset retry/cache state after sleep/wake so fresh status is sent immediately
                            last_sent_at = 0.0
                            next_retry_mono = 0.0
                            backoff_sec = BACKOFF_MIN_SEC
                            cfm_reader._cache.clear()

                    date_str = args.date or get_prod_date_and_shift(datetime.now())[0]
                    state_changed = tracker.poll_log(log_dir, date_str)
                    proc_running = is_process_running(process_name)
                    payload = build_payload(cfg, tracker, cfm_reader, proc_running, date_str)

                    now_mono = time.monotonic()
                    status_flipped = payload["status"] != last_effective_status
                    should_send = state_changed or status_flipped or (now_mono - last_sent_at >= heartbeat_sec)

                    if should_send and now_mono >= next_retry_mono:
                        ok, err_msg = post_status(server_url, payload, timeout_sec)
                        last_sent_at = now_mono
                        if ok:
                            if network_ok is not True:
                                logger.info("network OK (%s)", server_url)
                                network_ok = True
                            backoff_sec = BACKOFF_MIN_SEC
                            next_retry_mono = 0.0
                            if state_changed or status_flipped or tick == 1:
                                logger.info(
                                    "%s -> %s (%s) | Prod=%s pcs/hr=%s Run=%s Err(F/R)=%s/%s",
                                    payload["machine_id"],
                                    payload["status"],
                                    payload["state_name"],
                                    payload["production_count_today"],
                                    payload["pcs_per_hr"],
                                    payload["runtime_formatted_today"],
                                    payload["cfm_f"]["error_count"],
                                    payload["cfm_r"]["error_count"],
                                )
                            last_effective_status = payload["status"]
                        else:
                            if network_ok is not False:
                                logger.warning("network DOWN (%s): %s", server_url, err_msg)
                                network_ok = False
                            jitter = random.uniform(0.8, 1.2)
                            wait_s = min(BACKOFF_MAX_SEC, backoff_sec * jitter)
                            next_retry_mono = now_mono + wait_s
                            backoff_sec = min(BACKOFF_MAX_SEC, backoff_sec * 2.0)

                    if now_wall - last_hb_file_wall >= HEARTBEAT_FILE_INTERVAL_SEC or tick == 1:
                        last_hb_file_wall = now_wall
                        HEARTBEAT_FILE.write_text(
                            f"{now_str()} | tick={tick} | status={payload['status']} | prod={payload['production_count_today']}\n",
                            encoding="utf-8",
                        )

                    last_progress_mono = time.monotonic()
                except Exception:
                    logger.exception("Unhandled error in main loop iteration")
                    last_progress_mono = time.monotonic()

            if args.once:
                break

            last_sleep_end_wall = time.time()
            stop_event.wait(poll_sec)

        if stop_event.is_set():
            logger.info("Shutdown signal received")
            LAST_EXIT_FILE.write_text(f"clean_shutdown | {now_str()}\n", encoding="utf-8")
            logger.info("Stopped cleanly")
        return 0
    finally:
        if LOCK_FILE.exists():
            try:
                if LOCK_FILE.read_text(encoding="utf-8").strip() == str(os.getpid()):
                    LOCK_FILE.unlink()
            except OSError:
                pass


if __name__ == "__main__":
    raise SystemExit(main())
