"""Telegram-бот для автоматического создания и вшивания субтитров в видео.

Весь код организован в едином файле с линейной навигацией по секциям.

ОГЛАВЛЕНИЕ СЕКЦИЙ:
    1. КОНФИГ И КОНСТАНТЫ
    2. ПРЕСЕТЫ СТИЛЕЙ
    3. БАЗА ДАННЫХ
    4. УТИЛИТЫ FFMPEG И МЕДИА
    5. РАСПОЗНАВАНИЕ РЕЧИ
    6. SRT И ГЕНЕРАЦИЯ ASS-СУБТИТРОВ
    7. FSM-СОСТОЯНИЯ И КЛАВИАТУРЫ
    8. ХЕНДЛЕРЫ (В ПОРЯДКЕ ПОЛЬЗОВАТЕЛЬСКОГО ФЛОУ)
    9. АДМИН-ПАНЕЛЬ
   10. ЗАПУСК И ЖИЗНЕННЫЙ ЦИКЛ
"""

from __future__ import annotations

import asyncio
import difflib
import html
import ipaddress
import json
import logging
import os
import re
import shutil
import socket
import sys
import time
import uuid
import wave
from collections.abc import Awaitable, Callable
from contextlib import suppress
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any
from urllib.parse import urlparse

import aiosqlite
import numpy as np
from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.client.session.aiohttp import AiohttpSession
from aiogram.client.telegram import TelegramAPIServer
from aiogram.enums import ParseMode
from aiogram.filters import Command, CommandStart, StateFilter
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.types import (
    CallbackQuery,
    FSInputFile,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
)
from dotenv import load_dotenv


# =============================================================================
# СЕКЦИЯ 1. КОНФИГ И КОНСТАНТЫ
# =============================================================================

# --- Имена ключевых переменных окружения и флаги CLI ---
BOT_TOKEN_ENV_VAR = "BOT_TOKEN"
STT_WORKER_CLI_FLAG = "--stt-worker"
STT_EVENT_PREFIX = "__STT_EVENT__"
HF_DOWNLOAD_TIMEOUT_ENV_DEFAULT = "120"
HF_ETAG_TIMEOUT_ENV_DEFAULT = "30"

# --- Ограничения по длительности и размерам файлов ---
DEFAULT_MAX_FREE_DURATION_SEC = 60
BYTES_PER_MEGABYTE = 1024 * 1024
STANDARD_TG_DOWNLOAD_LIMIT_MB = 20
STANDARD_TG_UPLOAD_LIMIT_MB = 48
LOCAL_TG_FILE_LIMIT_MB = 1950
DEFAULT_MAX_URL_DOWNLOAD_MB = 250
MAX_SRT_UPLOAD_BYTES = 2 * BYTES_PER_MEGABYTE

# --- Параметры FFmpeg, FFprobe и yt-dlp ---
WHISPER_AUDIO_SAMPLE_RATE = 16000
WHISPER_AUDIO_CHANNELS = 1
PCM_INT16_SAMPLE_WIDTH = 2
PCM_INT16_SCALE = 32768.0
FFMPEG_DEFAULT_CRF = 23
FFMPEG_DEFAULT_PRESET = "veryfast"
FFMPEG_COMPRESS_PRESET = "veryfast"
FFMPEG_FALLBACK_PRESET = "ultrafast"
FFMPEG_FALLBACK_CRF = 26
FFMPEG_ALLOWED_PRESETS = (
    "ultrafast",
    "superfast",
    "veryfast",
    "faster",
    "fast",
    "medium",
    "slow",
)
DEFAULT_FFMPEG_THREADS = 2
FFMPEG_FILTER_THREADS = 1
FFMPEG_MAX_MUXING_QUEUE_SIZE = 1024
FFMPEG_MAX_SHORT_SIDE_PX = 1080
FFMPEG_FALLBACK_MAX_SHORT_SIDE_PX = 720
FFMPEG_PROGRESS_PERIOD_SEC = 1
FFMPEG_PROGRESS_MIN_ADVANCE_SEC = 0.1
MICROSECONDS_PER_SECOND = 1_000_000.0
FFMPEG_AUDIO_BITRATE = "128k"
FFMPEG_COMPRESS_AUDIO_KBPS = 96
FFMPEG_LOW_COMPRESS_AUDIO_KBPS = 64
FFMPEG_LOW_AUDIO_THRESHOLD_KBPS = 600
FFMPEG_MIN_VIDEO_BITRATE_KBPS = 250
FFMPEG_DOWNSCALE_THRESHOLD_KBPS = 1200
FFMPEG_DOWNSCALE_MAX_HEIGHT = 720
FFMPEG_BITRATE_SAFETY_FACTOR = 0.90
FFMPEG_MAXRATE_MULTIPLIER = 1.2
FFMPEG_BUFSIZE_MULTIPLIER = 2
FFMPEG_EXTRACT_TIMEOUT_SEC = 120
DEFAULT_RENDER_STALL_TIMEOUT_SEC = 90
DEFAULT_RENDER_MAX_TIMEOUT_SEC = 300
RENDER_TIMEOUT_PER_VIDEO_SEC = 6
RENDER_TIMEOUT_BASE_OVERHEAD_SEC = 60
TELEGRAM_UPLOAD_TIMEOUT_SEC = 180
TELEGRAM_UPLOAD_WAIT_BUFFER_SEC = 15
FFPROBE_TIMEOUT_SEC = 30
YTDLP_PROBE_TIMEOUT_SEC = 45
YTDLP_DOWNLOAD_TIMEOUT_SEC = 300
YTDLP_SOCKET_TIMEOUT_SEC = 20
YTDLP_MAX_VIDEO_HEIGHT = 1080
BITS_PER_KILOBIT = 1000
BITS_PER_BYTE = 8
FULL_ROTATION_DEGREES = 360

# --- Параметры сегментации субтитров и расчёта ASS ---
MAX_WORDS_PER_CUE_VERTICAL = 5
MAX_WORDS_PER_CUE_HORIZONTAL = 8
MAX_CHARS_PER_CUE_VERTICAL = 34
MAX_CHARS_PER_CUE_HORIZONTAL = 56
MAX_CUE_DURATION_SEC = 4.5
CUE_PAUSE_SPLIT_SEC = 0.65
MIN_WORDS_FOR_PUNCTUATION_SPLIT = 3
MIN_WORD_DURATION_SEC = 0.02
MIN_CUE_DURATION_SEC = 0.05
MIN_FRAME_DURATION_CS = 1
CENTISECONDS_PER_SECOND = 100
MILLISECONDS_PER_SECOND = 1000
MILLISECONDS_PER_CENTISECOND = 10
SECONDS_PER_MINUTE = 60
SECONDS_PER_HOUR = 3600
SRT_ALIGNMENT_WINDOW_SEC = 0.75
DEFAULT_WORD_DURATION_SEC = 0.25
ASS_PLAYRES_FALLBACK_WIDTH = 1280
ASS_PLAYRES_FALLBACK_HEIGHT = 720
ASS_MIN_FONT_SIZE_PX = 18
ASS_MIN_MARGIN_H_PX = 16
ASS_MARGIN_H_RATIO = 0.075
ASS_MARGIN_V_VERTICAL_BOTTOM_RATIO = 0.14
ASS_MARGIN_V_VERTICAL_TOP_RATIO = 0.10
ASS_MARGIN_V_HORIZONTAL_RATIO = 0.08
ASS_MIN_OUTLINE_PX = 2
ASS_POP_START_SCALE = 112
ASS_POP_NORMAL_SCALE = 100
ASS_POP_DURATION_MS = 95
ASS_FADE_IN_MS = 80
ASS_FADE_OUT_MS = 60
ASS_NEON_BLUR_STRENGTH = 3
ASS_BORDER_STYLE_OUTLINE = 1
ASS_BORDER_STYLE_BOX = 3
ROTATION_RIGHT_ANGLES = (90, 270)

# --- Параметры Whisper, защиты от зависаний, очередей, очистки и интерфейса ---
DEFAULT_WHISPER_MODEL = "base"
DEFAULT_WHISPER_DEVICE = "cpu"
DEFAULT_WHISPER_COMPUTE_TYPE = "int8"
DEFAULT_WHISPER_BEAM_SIZE = 1
DEFAULT_WHISPER_CPU_THREADS = 2
WHISPER_BEST_OF = 1
WHISPER_TEMPERATURES = (0.0, 0.4)
WHISPER_REPETITION_PENALTY = 1.1
WHISPER_NO_REPEAT_NGRAM_SIZE = 3
WHISPER_HALLUCINATION_SILENCE_SEC = 2.0
WHISPER_MAX_STAGNANT_SEGMENTS = 12
WHISPER_PROGRESS_MIN_ADVANCE_SEC = 0.1
WHISPER_NUM_WORKERS = 1
WHISPER_OOM_FALLBACK_BEAM_SIZE = 1
WHISPER_OOM_FALLBACK_ORDER = (
    "large-v3",
    "large-v3-turbo",
    "medium",
    "small",
    "base",
    "tiny",
)
GLIBC_MALLOC_ARENA_MAX = "2"
DEFAULT_STT_MODEL_LOAD_TIMEOUT_SEC = 180
DEFAULT_STT_STALL_TIMEOUT_SEC = 60
DEFAULT_STT_MAX_TIMEOUT_SEC = 420
STT_TIMEOUT_PER_AUDIO_SEC = 5
QUEUE_WAIT_TIMEOUT_SEC = 300
WATCHDOG_POLL_INTERVAL_SEC = 5
PROGRESS_EDIT_INTERVAL_SEC = 8.0
TELEGRAM_EDIT_TIMEOUT_SEC = 10.0
TELEGRAM_PROGRESS_CALLBACK_TIMEOUT_SEC = TELEGRAM_EDIT_TIMEOUT_SEC + 2.0
TELEGRAM_RETRY_BUFFER_SEC = 1.0
WORKER_STDOUT_LINE_LIMIT = 1024 * 1024
PROCESS_KILL_GRACE_SEC = 3
OOM_EXIT_CODES = (-9, 137)
STT_WORKER_CLI_ARGC = 3
MAX_PROGRESS_PERCENT_RUNNING = 99
DEFAULT_MAX_CONCURRENT_STT = 1
DEFAULT_MAX_CONCURRENT_RENDERS = 1
TEMP_DIR_TTL_SECONDS = 6 * SECONDS_PER_HOUR
CLEANUP_INTERVAL_SECONDS = 30 * SECONDS_PER_MINUTE
SESSION_ID_HEX_LENGTH = 12
STYLE_KEYBOARD_COLUMNS = 2
LANGUAGE_KEYBOARD_COLUMNS = 2
ADMIN_UNLIMITED_LIST_LIMIT = 30
SRT_PREVIEW_MAX_LINES = 5
SRT_SHORT_TIME_CHARS = 8
SRT_ERROR_SNIPPET_CHARS = 40
USER_ERROR_PREVIEW_CHARS = 300
ISO_DATE_PREFIX_LEN = 10
TOGGLE_CALLBACK_PARTS = 4
PERCENT_MULTIPLIER = 100
STDERR_TAIL_MAX_CHARS = 500

# --- Поддерживаемые расширения и схемы ---
VIDEO_FILE_EXTENSIONS = (".mp4", ".mov", ".mkv", ".webm", ".avi", ".m4v", ".3gp")
SRT_FILE_EXTENSIONS = (".srt",)
SUPPORTED_URL_SCHEMES = ("http", "https")
SENTENCE_END_PUNCTUATION = (".", "!", "?", "…")
CLAUSE_SPLIT_PUNCTUATION = (",", ";", ":")

# --- Константы тарифов (архитектурный задел под будущую премиум-систему) ---
TIER_FREE = "free"
TIER_PREMIUM = "premium"
TIER_UNLIMITED = "unlimited"
TIER_ADMIN = "admin"

# --- Статусы задач обработки видео в БД ---
JOB_STATUS_UPLOADED = "uploaded"
JOB_STATUS_SRT_GENERATED = "srt_generated"
JOB_STATUS_RENDERED = "rendered"
JOB_STATUS_FAILED = "failed"
JOB_STATUS_CANCELLED = "cancelled"

# --- Режимы ввода цели в админ-панели ---
ADMIN_ACTION_GRANT = "grant"
ADMIN_ACTION_REVOKE = "revoke"
ADMIN_ACTION_LOOKUP = "lookup"

# --- Регулярные выражения ---
URL_EXTRACT_PATTERN = re.compile(r"https?://[^\s<>\"']+", re.IGNORECASE)
SRT_TIMECODE_LINE_PATTERN = re.compile(
    r"^\s*(\d{1,2}:\d{2}:\d{2}[,.]\d{1,3})\s*-->\s*(\d{1,2}:\d{2}:\d{2}[,.]\d{1,3})"
)
SRT_TIMESTAMP_PATTERN = re.compile(r"^(\d{1,2}):(\d{2}):(\d{2})[,.](\d{1,3})$")
WORD_CLEAN_PATTERN = re.compile(r"[^\w]+", re.UNICODE)

# --- Логирование ---
logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(name)s | %(message)s",
)
logger = logging.getLogger("subtitle_bot")


@dataclass(frozen=True)
class TierLimits:
    """Лимиты доступа для тарифа пользователя (задел под премиум-систему)."""

    tier_name: str
    max_duration_sec: int | None
    label: str


@dataclass(frozen=True)
class BotConfig:
    """Иммутабельная конфигурация приложения, загружаемая из переменных среды."""

    bot_token: str
    admin_ids: frozenset[int]
    db_path: Path
    temp_dir: Path
    models_dir: Path
    whisper_model: str
    whisper_device: str
    whisper_compute_type: str
    whisper_beam_size: int
    whisper_cpu_threads: int
    whisper_vad_filter: bool
    whisper_preload: bool
    stt_model_load_timeout_sec: int
    stt_stall_timeout_sec: int
    stt_max_timeout_sec: int
    ffmpeg_threads: int
    ffmpeg_preset: str
    render_stall_timeout_sec: int
    render_max_timeout_sec: int
    max_free_duration_sec: int
    max_url_download_mb: int
    max_concurrent_stt: int
    max_concurrent_renders: int
    telegram_api_base_url: str | None

    @property
    def max_tg_download_bytes(self) -> int:
        """Лимит скачивания файла из Telegram в байтах."""
        limit_mb = (
            LOCAL_TG_FILE_LIMIT_MB
            if self.telegram_api_base_url
            else STANDARD_TG_DOWNLOAD_LIMIT_MB
        )
        return limit_mb * BYTES_PER_MEGABYTE

    @property
    def max_tg_upload_bytes(self) -> int:
        """Лимит отправки готового видео в Telegram в байтах."""
        limit_mb = (
            LOCAL_TG_FILE_LIMIT_MB
            if self.telegram_api_base_url
            else STANDARD_TG_UPLOAD_LIMIT_MB
        )
        return limit_mb * BYTES_PER_MEGABYTE


def configure_runtime_env(cpu_threads: int = DEFAULT_WHISPER_CPU_THREADS) -> None:
    """Задаёт безопасные переменные HuggingFace, glibc и OpenMP до импорта ML-библиотек."""
    # Отключаем Xet-протокол HF, который часто зависает в Docker без IPv6
    os.environ.setdefault("HF_HUB_DISABLE_XET", "1")
    os.environ.setdefault("HF_HUB_ENABLE_HF_TRANSFER", "0")
    os.environ.setdefault("HF_HUB_DOWNLOAD_TIMEOUT", HF_DOWNLOAD_TIMEOUT_ENV_DEFAULT)
    os.environ.setdefault("HF_HUB_ETAG_TIMEOUT", HF_ETAG_TIMEOUT_ENV_DEFAULT)
    # Ограничиваем арены malloc glibc, чтобы CTranslate2/ONNX не раздували RAM
    os.environ.setdefault("MALLOC_ARENA_MAX", GLIBC_MALLOC_ARENA_MAX)
    threads_str = str(max(1, cpu_threads))
    os.environ.setdefault("OMP_NUM_THREADS", threads_str)
    os.environ.setdefault("OPENBLAS_NUM_THREADS", threads_str)
    os.environ.setdefault("MKL_NUM_THREADS", threads_str)


def parse_bool_env(name: str, default: bool) -> bool:
    """Читает булеву переменную окружения."""
    raw = os.getenv(name)
    if raw is None:
        return default
    return raw.strip().lower() in ("1", "true", "yes", "on")


def parse_int_env(name: str, default: int, min_value: int = 1) -> int:
    """Читает целочисленную переменную окружения с нижней границей."""
    raw = os.getenv(name)
    if raw is None or not raw.strip():
        return default
    try:
        value = int(raw.strip())
    except ValueError:
        logger.warning("Некорректное число %s=%r, используется %d", name, raw, default)
        return default
    return max(min_value, value)


def parse_admin_ids(raw_value: str) -> frozenset[int]:
    """Разбирает строку ID администраторов вида '12345,67890'."""
    result: set[int] = set()
    for chunk in raw_value.replace(";", ",").split(","):
        cleaned = chunk.strip()
        if not cleaned:
            continue
        if cleaned.lstrip("-").isdigit():
            result.add(int(cleaned))
        else:
            logger.warning("Пропущен некорректный ADMIN_ID: %r", cleaned)
    return frozenset(result)


def ensure_directory(path: Path) -> None:
    """Создаёт директорию при её отсутствии, не вызывая mkdir на готовых томах."""
    if not path.is_dir():
        path.mkdir(parents=True, exist_ok=True)


def load_config() -> BotConfig:
    """Загружает и валидирует конфигурацию бота из переменных окружения."""
    # Опционально подхватывает локальный .env, не перезаписывая системные переменные окружения
    load_dotenv(override=False)

    bot_token = os.environ.get(BOT_TOKEN_ENV_VAR, "").strip()
    if not bot_token:
        raise RuntimeError(
            f"Не задана обязательная переменная окружения {BOT_TOKEN_ENV_VAR}"
        )

    db_path = Path(os.getenv("DB_PATH", "/app/data/bot.db")).expanduser()
    temp_dir = Path(os.getenv("TEMP_DIR", "/app/tmp")).expanduser()
    models_dir = Path(os.getenv("WHISPER_MODELS_DIR", "/app/models")).expanduser()
    api_base = os.getenv("TELEGRAM_API_BASE_URL", "").strip() or None
    default_threads = min(DEFAULT_WHISPER_CPU_THREADS, os.cpu_count() or 2)
    default_ffmpeg_threads = min(DEFAULT_FFMPEG_THREADS, os.cpu_count() or 2)
    raw_preset = os.getenv("FFMPEG_PRESET", FFMPEG_DEFAULT_PRESET).strip().lower()
    ffmpeg_preset = (
        raw_preset if raw_preset in FFMPEG_ALLOWED_PRESETS else FFMPEG_DEFAULT_PRESET
    )

    return BotConfig(
        bot_token=bot_token,
        admin_ids=parse_admin_ids(os.getenv("ADMIN_IDS", "")),
        db_path=db_path,
        temp_dir=temp_dir,
        models_dir=models_dir,
        whisper_model=os.getenv("WHISPER_MODEL", DEFAULT_WHISPER_MODEL).strip(),
        whisper_device=os.getenv("WHISPER_DEVICE", DEFAULT_WHISPER_DEVICE).strip(),
        whisper_compute_type=os.getenv(
            "WHISPER_COMPUTE_TYPE", DEFAULT_WHISPER_COMPUTE_TYPE
        ).strip(),
        whisper_beam_size=parse_int_env("WHISPER_BEAM_SIZE", DEFAULT_WHISPER_BEAM_SIZE),
        whisper_cpu_threads=parse_int_env("WHISPER_CPU_THREADS", default_threads),
        whisper_vad_filter=parse_bool_env("WHISPER_VAD_FILTER", True),
        whisper_preload=parse_bool_env("WHISPER_PRELOAD", False),
        stt_model_load_timeout_sec=parse_int_env(
            "STT_MODEL_LOAD_TIMEOUT_SECONDS", DEFAULT_STT_MODEL_LOAD_TIMEOUT_SEC
        ),
        stt_stall_timeout_sec=parse_int_env(
            "STT_STALL_TIMEOUT_SECONDS", DEFAULT_STT_STALL_TIMEOUT_SEC
        ),
        stt_max_timeout_sec=parse_int_env(
            "STT_MAX_TIMEOUT_SECONDS", DEFAULT_STT_MAX_TIMEOUT_SEC
        ),
        ffmpeg_threads=parse_int_env("FFMPEG_THREADS", default_ffmpeg_threads),
        ffmpeg_preset=ffmpeg_preset,
        render_stall_timeout_sec=parse_int_env(
            "RENDER_STALL_TIMEOUT_SECONDS", DEFAULT_RENDER_STALL_TIMEOUT_SEC
        ),
        render_max_timeout_sec=parse_int_env(
            "RENDER_MAX_TIMEOUT_SECONDS", DEFAULT_RENDER_MAX_TIMEOUT_SEC
        ),
        max_free_duration_sec=parse_int_env(
            "MAX_FREE_DURATION_SECONDS", DEFAULT_MAX_FREE_DURATION_SEC
        ),
        max_url_download_mb=parse_int_env(
            "MAX_URL_DOWNLOAD_MB", DEFAULT_MAX_URL_DOWNLOAD_MB
        ),
        max_concurrent_stt=parse_int_env(
            "MAX_CONCURRENT_STT", DEFAULT_MAX_CONCURRENT_STT
        ),
        max_concurrent_renders=parse_int_env(
            "MAX_CONCURRENT_RENDERS", DEFAULT_MAX_CONCURRENT_RENDERS
        ),
        telegram_api_base_url=api_base,
    )


def resolve_user_limits(
    user_row: dict[str, Any] | None,
    user_id: int,
    config: BotConfig,
) -> TierLimits:
    """Вычисляет действующие лимиты пользователя с учётом ролей, безлимита и будущего премиума."""
    if user_id in config.admin_ids:
        return TierLimits(
            tier_name=TIER_ADMIN,
            max_duration_sec=None,
            label="Администратор (безлимит)",
        )

    if user_row and bool(user_row.get("is_unlimited")):
        return TierLimits(
            tier_name=TIER_UNLIMITED,
            max_duration_sec=None,
            label="Безлимит (выдан администратором)",
        )

    # Архитектурный задел под будущую премиум-подписку
    if user_row and user_row.get("tier") == TIER_PREMIUM:
        premium_until_raw = user_row.get("premium_until")
        if not premium_until_raw:
            return TierLimits(
                tier_name=TIER_PREMIUM,
                max_duration_sec=None,
                label="Премиум (безлимит)",
            )
        with suppress(ValueError):
            expires_at = datetime.fromisoformat(premium_until_raw)
            if expires_at > datetime.now(timezone.utc):
                return TierLimits(
                    tier_name=TIER_PREMIUM,
                    max_duration_sec=None,
                    label=f"Премиум до {expires_at.strftime('%d.%m.%Y')}",
                )

    return TierLimits(
        tier_name=TIER_FREE,
        max_duration_sec=config.max_free_duration_sec,
        label=f"Базовый (видео до {config.max_free_duration_sec} сек)",
    )


# =============================================================================
# СЕКЦИЯ 2. ПРЕСЕТЫ СТИЛЕЙ
# =============================================================================

# Все цвета указаны в формате ASS: &HAABBGGRR (AA=00 — непрозрачный, BGR).
# Шрифты гарантированно предустановлены в Docker-образе.
STYLE_PRESETS: dict[str, dict[str, Any]] = {
    "classic": {
        "name": "🎬 Классика",
        "short_desc": "Статичные · белый текст с чёткой тёмной обводкой",
        "mode": "static",
        "font_name": "Roboto",
        "font_size_ratio": 0.052,
        "bold": True,
        "uppercase": False,
        "primary_color": "&H00FFFFFF",
        "secondary_color": "&H00FFFFFF",
        "outline_color": "&H00000000",
        "back_color": "&H66000000",
        "border_style": ASS_BORDER_STYLE_OUTLINE,
        "outline_ratio": 0.065,
        "shadow_ratio": 0.035,
        "use_fade": False,
    },
    "minimal_box": {
        "name": "⬛ На плашке",
        "short_desc": "Статичные · читаемый текст на полупрозрачной подложке",
        "mode": "static",
        "font_name": "Inter",
        "font_size_ratio": 0.048,
        "bold": True,
        "uppercase": False,
        "primary_color": "&H00FFFFFF",
        "secondary_color": "&H00FFFFFF",
        "outline_color": "&H50000000",
        "back_color": "&H50000000",
        "border_style": ASS_BORDER_STYLE_BOX,
        "outline_ratio": 0.16,
        "shadow_ratio": 0.0,
        "use_fade": False,
    },
    "bold_impact": {
        "name": "🔥 Жирный акцент",
        "short_desc": "Статичные · крупный жёлтый капс в стиле Shorts/Reels",
        "mode": "static",
        "font_name": "Montserrat",
        "font_size_ratio": 0.058,
        "bold": True,
        "uppercase": True,
        "primary_color": "&H0000E0FF",
        "secondary_color": "&H00FFFFFF",
        "outline_color": "&H00000000",
        "back_color": "&H70000000",
        "border_style": ASS_BORDER_STYLE_OUTLINE,
        "outline_ratio": 0.085,
        "shadow_ratio": 0.045,
        "use_fade": True,
    },
    "word_reveal": {
        "name": "💬 По словам",
        "short_desc": "Анимация · слова плавно появляются по очереди в строке",
        "mode": "word_reveal",
        "font_name": "Montserrat",
        "font_size_ratio": 0.055,
        "bold": True,
        "uppercase": False,
        "primary_color": "&H00FFFFFF",
        "secondary_color": "&H00FFFFFF",
        "active_color": "&H0000E6FF",
        "outline_color": "&H00000000",
        "back_color": "&H66000000",
        "border_style": ASS_BORDER_STYLE_OUTLINE,
        "outline_ratio": 0.075,
        "shadow_ratio": 0.035,
    },
    "letter_reveal": {
        "name": "⌨️ По буквам",
        "short_desc": "Анимация · эффект печатной машинки в ритме речи",
        "mode": "letter_reveal",
        "font_name": "JetBrains Mono",
        "font_size_ratio": 0.046,
        "bold": True,
        "uppercase": False,
        "primary_color": "&H00F2FFF5",
        "secondary_color": "&H00F2FFF5",
        "outline_color": "&H00101814",
        "back_color": "&H75000000",
        "border_style": ASS_BORDER_STYLE_OUTLINE,
        "outline_ratio": 0.085,
        "shadow_ratio": 0.04,
    },
    "karaoke_highlight": {
        "name": "🎤 Караоке",
        "short_desc": "Анимация · раскрашивание сказанных слов с акцентом на текущем",
        "mode": "karaoke_highlight",
        "font_name": "Montserrat",
        "font_size_ratio": 0.056,
        "bold": True,
        "uppercase": True,
        "primary_color": "&H00FFFFFF",
        "secondary_color": "&H00FFFFFF",
        "spoken_color": "&H0000E0FF",
        "active_color": "&H0026FF9A",
        "outline_color": "&H00000000",
        "back_color": "&H70000000",
        "border_style": ASS_BORDER_STYLE_OUTLINE,
        "outline_ratio": 0.08,
        "shadow_ratio": 0.04,
    },
    "karaoke_fill": {
        "name": "🌈 Плавное караоке",
        "short_desc": "Анимация · плавная цветная заливка текста синхронно с голосом",
        "mode": "karaoke_fill",
        "font_name": "Montserrat",
        "font_size_ratio": 0.055,
        "bold": True,
        "uppercase": False,
        "primary_color": "&H00FFF000",
        "secondary_color": "&H00FFFFFF",
        "outline_color": "&H00120826",
        "back_color": "&H66000000",
        "border_style": ASS_BORDER_STYLE_OUTLINE,
        "outline_ratio": 0.08,
        "shadow_ratio": 0.04,
    },
    "neon_active": {
        "name": "✨ Неон-фокус",
        "short_desc": "Анимация · неоновое свечение и увеличение активного слова",
        "mode": "neon_active",
        "font_name": "Montserrat",
        "font_size_ratio": 0.056,
        "bold": True,
        "uppercase": True,
        "primary_color": "&H00FFFFFF",
        "secondary_color": "&H00FFFFFF",
        "unspoken_color": "&H40FFFFFF",
        "active_color": "&H00FFF000",
        "active_outline_color": "&H00972EFF",
        "outline_color": "&H00160A24",
        "back_color": "&H66000000",
        "border_style": ASS_BORDER_STYLE_OUTLINE,
        "outline_ratio": 0.075,
        "shadow_ratio": 0.03,
    },
}

POSITION_PRESETS: dict[str, dict[str, Any]] = {
    "bottom": {
        "name": "⬇️ Снизу",
        "alignment": 2,
    },
    "center": {
        "name": "⏺ По центру",
        "alignment": 5,
    },
    "top": {
        "name": "⬆️ Сверху",
        "alignment": 8,
    },
}

LANGUAGE_PRESETS: dict[str, str] = {
    "auto": "🌐 Автоопределение",
    "ru": "🇷🇺 Русский",
    "en": "🇬🇧 English",
    "uk": "🇺🇦 Українська",
    "de": "🇩🇪 Deutsch",
    "es": "🇪🇸 Español",
}


def get_style_preset(style_key: str) -> dict[str, Any]:
    """Возвращает описание пресета стиля или классический стиль по умолчанию."""
    return STYLE_PRESETS.get(style_key, STYLE_PRESETS["classic"])


def get_position_preset(position_key: str) -> dict[str, Any]:
    """Возвращает описание пресета расположения субтитров."""
    return POSITION_PRESETS.get(position_key, POSITION_PRESETS["bottom"])


def get_language_label(lang_code: str) -> str:
    """Возвращает человекочитаемое название выбранного языка."""
    return LANGUAGE_PRESETS.get(lang_code, lang_code)


def format_styles_legend() -> str:
    """Форматирует список всех доступных стилей с кратким описанием для пользователя."""
    lines = ["<b>Доступные стили субтитров:</b>"]
    for preset in STYLE_PRESETS.values():
        lines.append(f"• <b>{preset['name']}</b> — {preset['short_desc']}")
    return "\n".join(lines)


# =============================================================================
# СЕКЦИЯ 3. БАЗА ДАННЫХ
# =============================================================================


def format_utc_now() -> str:
    """Возвращает текущее UTC-время в формате ISO-8601."""
    return datetime.now(timezone.utc).isoformat()


async def open_database(db_path: Path) -> aiosqlite.Connection:
    """Открывает соединение с SQLite и включает WAL-режим и внешние ключи."""
    ensure_directory(db_path.parent)
    conn = await aiosqlite.connect(db_path)
    conn.row_factory = aiosqlite.Row
    await conn.execute("PRAGMA journal_mode=WAL;")
    await conn.execute("PRAGMA foreign_keys=ON;")
    return conn


async def init_database(db_path: Path) -> None:
    """Создаёт таблицы пользователей и задач обработки, если их ещё нет."""
    conn = await open_database(db_path)
    try:
        await conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS users (
                user_id INTEGER PRIMARY KEY,
                username TEXT,
                full_name TEXT NOT NULL DEFAULT '',
                tier TEXT NOT NULL DEFAULT 'free',
                premium_until TEXT,
                is_unlimited INTEGER NOT NULL DEFAULT 0,
                preferred_language TEXT NOT NULL DEFAULT 'auto',
                created_at TEXT NOT NULL,
                last_active_at TEXT NOT NULL
            );

            CREATE INDEX IF NOT EXISTS idx_users_username
                ON users (LOWER(username));

            CREATE TABLE IF NOT EXISTS jobs (
                job_id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id INTEGER NOT NULL,
                source_type TEXT NOT NULL,
                duration_sec REAL NOT NULL DEFAULT 0.0,
                language TEXT NOT NULL DEFAULT 'auto',
                status TEXT NOT NULL DEFAULT 'uploaded',
                srt_generated INTEGER NOT NULL DEFAULT 0,
                srt_edited INTEGER NOT NULL DEFAULT 0,
                style_key TEXT,
                position_key TEXT,
                stt_time_sec REAL,
                render_time_sec REAL,
                total_processing_sec REAL,
                created_at TEXT NOT NULL,
                completed_at TEXT,
                FOREIGN KEY (user_id) REFERENCES users (user_id)
            );

            CREATE INDEX IF NOT EXISTS idx_jobs_user_id ON jobs (user_id);
            CREATE INDEX IF NOT EXISTS idx_jobs_status ON jobs (status);
            CREATE INDEX IF NOT EXISTS idx_jobs_style_key ON jobs (style_key);
            """
        )
        await conn.commit()
    finally:
        await conn.close()


async def upsert_user(
    db_path: Path,
    user_id: int,
    username: str | None,
    full_name: str,
) -> dict[str, Any]:
    """Создаёт или обновляет профиль пользователя и возвращает актуальную запись."""
    now = format_utc_now()
    clean_username = username.lstrip("@") if username else None
    conn = await open_database(db_path)
    try:
        await conn.execute(
            """
            INSERT INTO users (
                user_id, username, full_name, tier, is_unlimited,
                preferred_language, created_at, last_active_at
            )
            VALUES (?, ?, ?, ?, 0, 'auto', ?, ?)
            ON CONFLICT(user_id) DO UPDATE SET
                username = excluded.username,
                full_name = excluded.full_name,
                last_active_at = excluded.last_active_at
            """,
            (user_id, clean_username, full_name, TIER_FREE, now, now),
        )
        await conn.commit()
        cursor = await conn.execute("SELECT * FROM users WHERE user_id = ?", (user_id,))
        row = await cursor.fetchone()
        return dict(row) if row else {}
    finally:
        await conn.close()


async def fetch_user(db_path: Path, user_id: int) -> dict[str, Any] | None:
    """Возвращает запись пользователя по его Telegram ID."""
    conn = await open_database(db_path)
    try:
        cursor = await conn.execute("SELECT * FROM users WHERE user_id = ?", (user_id,))
        row = await cursor.fetchone()
        return dict(row) if row else None
    finally:
        await conn.close()


async def find_user(db_path: Path, query: str) -> dict[str, Any] | None:
    """Ищет пользователя по числовому ID или @username."""
    cleaned = query.strip()
    if not cleaned:
        return None

    conn = await open_database(db_path)
    try:
        if cleaned.lstrip("-").isdigit():
            cursor = await conn.execute(
                "SELECT * FROM users WHERE user_id = ?", (int(cleaned),)
            )
        else:
            username = cleaned.lstrip("@").lower()
            cursor = await conn.execute(
                "SELECT * FROM users WHERE LOWER(username) = ?", (username,)
            )
        row = await cursor.fetchone()
        return dict(row) if row else None
    finally:
        await conn.close()


async def set_user_language(db_path: Path, user_id: int, language: str) -> None:
    """Сохраняет предпочтительный язык распознавания для пользователя."""
    conn = await open_database(db_path)
    try:
        await conn.execute(
            "UPDATE users SET preferred_language = ? WHERE user_id = ?",
            (language, user_id),
        )
        await conn.commit()
    finally:
        await conn.close()


async def set_user_unlimited(
    db_path: Path,
    user_id: int,
    unlimited: bool,
) -> dict[str, Any]:
    """Включает или отключает безлимит для пользователя (создаёт запись при необходимости)."""
    now = format_utc_now()
    flag = 1 if unlimited else 0
    conn = await open_database(db_path)
    try:
        await conn.execute(
            """
            INSERT INTO users (
                user_id, username, full_name, tier, is_unlimited,
                preferred_language, created_at, last_active_at
            )
            VALUES (?, NULL, '', ?, ?, 'auto', ?, ?)
            ON CONFLICT(user_id) DO UPDATE SET
                is_unlimited = excluded.is_unlimited
            """,
            (user_id, TIER_FREE, flag, now, now),
        )
        await conn.commit()
        cursor = await conn.execute("SELECT * FROM users WHERE user_id = ?", (user_id,))
        row = await cursor.fetchone()
        return dict(row) if row else {"user_id": user_id, "is_unlimited": flag}
    finally:
        await conn.close()


async def list_unlimited_users(
    db_path: Path,
    limit: int = ADMIN_UNLIMITED_LIST_LIMIT,
) -> list[dict[str, Any]]:
    """Возвращает список пользователей со снятыми ограничениями по длительности."""
    conn = await open_database(db_path)
    try:
        cursor = await conn.execute(
            """
            SELECT * FROM users
            WHERE is_unlimited = 1
            ORDER BY last_active_at DESC
            LIMIT ?
            """,
            (limit,),
        )
        rows = await cursor.fetchall()
        return [dict(row) for row in rows]
    finally:
        await conn.close()


async def create_job(
    db_path: Path,
    user_id: int,
    source_type: str,
    duration_sec: float,
) -> int:
    """Регистрирует новую задачу обработки видео и возвращает job_id."""
    conn = await open_database(db_path)
    try:
        cursor = await conn.execute(
            """
            INSERT INTO jobs (
                user_id, source_type, duration_sec, status, created_at
            )
            VALUES (?, ?, ?, ?, ?)
            """,
            (user_id, source_type, duration_sec, JOB_STATUS_UPLOADED, format_utc_now()),
        )
        await conn.commit()
        return int(cursor.lastrowid)
    finally:
        await conn.close()


async def mark_job_transcribed(
    db_path: Path,
    job_id: int,
    language: str,
    stt_time_sec: float,
) -> None:
    """Фиксирует успешную генерацию черновика .srt и время распознавания."""
    conn = await open_database(db_path)
    try:
        await conn.execute(
            """
            UPDATE jobs
            SET status = ?,
                language = ?,
                srt_generated = 1,
                stt_time_sec = ?
            WHERE job_id = ?
            """,
            (JOB_STATUS_SRT_GENERATED, language, stt_time_sec, job_id),
        )
        await conn.commit()
    finally:
        await conn.close()


async def mark_job_rendered(
    db_path: Path,
    job_id: int,
    style_key: str,
    position_key: str,
    srt_edited: bool,
    render_time_sec: float,
) -> None:
    """Фиксирует завершение вшивания субтитров, выбранный стиль и общее время обработки."""
    conn = await open_database(db_path)
    try:
        cursor = await conn.execute(
            "SELECT COALESCE(stt_time_sec, 0.0) AS stt_time FROM jobs WHERE job_id = ?",
            (job_id,),
        )
        row = await cursor.fetchone()
        stt_time = float(row["stt_time"]) if row else 0.0
        total_time = stt_time + render_time_sec

        await conn.execute(
            """
            UPDATE jobs
            SET status = ?,
                style_key = ?,
                position_key = ?,
                srt_edited = ?,
                render_time_sec = ?,
                total_processing_sec = ?,
                completed_at = ?
            WHERE job_id = ?
            """,
            (
                JOB_STATUS_RENDERED,
                style_key,
                position_key,
                1 if srt_edited else 0,
                render_time_sec,
                total_time,
                format_utc_now(),
                job_id,
            ),
        )
        await conn.commit()
    finally:
        await conn.close()


async def mark_job_failed(db_path: Path, job_id: int) -> None:
    """Помечает задачу обработки видео как завершённую с ошибкой."""
    conn = await open_database(db_path)
    try:
        await conn.execute(
            "UPDATE jobs SET status = ?, completed_at = ? WHERE job_id = ?",
            (JOB_STATUS_FAILED, format_utc_now(), job_id),
        )
        await conn.commit()
    finally:
        await conn.close()


async def mark_job_cancelled(db_path: Path, job_id: int) -> None:
    """Помечает незавершённую задачу как отменённую пользователем."""
    conn = await open_database(db_path)
    try:
        await conn.execute(
            """
            UPDATE jobs
            SET status = ?, completed_at = ?
            WHERE job_id = ? AND status != ?
            """,
            (JOB_STATUS_CANCELLED, format_utc_now(), job_id, JOB_STATUS_RENDERED),
        )
        await conn.commit()
    finally:
        await conn.close()


async def fetch_user_job_counts(db_path: Path, user_id: int) -> dict[str, int]:
    """Возвращает счётчики задач конкретного пользователя для карточки в админке."""
    conn = await open_database(db_path)
    try:
        cursor = await conn.execute(
            """
            SELECT
                COUNT(*) AS total_jobs,
                COALESCE(SUM(srt_generated), 0) AS srt_count,
                COALESCE(SUM(CASE WHEN status = ? THEN 1 ELSE 0 END), 0) AS rendered_count
            FROM jobs
            WHERE user_id = ?
            """,
            (JOB_STATUS_RENDERED, user_id),
        )
        row = await cursor.fetchone()
        return dict(row) if row else {"total_jobs": 0, "srt_count": 0, "rendered_count": 0}
    finally:
        await conn.close()


async def fetch_admin_stats(db_path: Path) -> dict[str, Any]:
    """Собирает агрегированную статистику использования бота для админ-панели."""
    conn = await open_database(db_path)
    try:
        users_cur = await conn.execute(
            """
            SELECT
                COUNT(*) AS total_users,
                COALESCE(SUM(is_unlimited), 0) AS unlimited_users
            FROM users
            """
        )
        users_row = await users_cur.fetchone()

        jobs_cur = await conn.execute(
            """
            SELECT
                COUNT(*) AS total_videos,
                COALESCE(SUM(srt_generated), 0) AS total_srt,
                COALESCE(SUM(srt_edited), 0) AS total_srt_edited,
                COALESCE(SUM(CASE WHEN status = ? THEN 1 ELSE 0 END), 0) AS total_rendered,
                AVG(stt_time_sec) AS avg_stt_sec,
                AVG(render_time_sec) AS avg_render_sec,
                AVG(total_processing_sec) AS avg_total_sec
            FROM jobs
            """,
            (JOB_STATUS_RENDERED,),
        )
        jobs_row = await jobs_cur.fetchone()

        styles_cur = await conn.execute(
            """
            SELECT style_key, COUNT(*) AS usage_count
            FROM jobs
            WHERE status = ? AND style_key IS NOT NULL
            GROUP BY style_key
            ORDER BY usage_count DESC
            """,
            (JOB_STATUS_RENDERED,),
        )
        style_rows = await styles_cur.fetchall()

        return {
            "total_users": int(users_row["total_users"] or 0),
            "unlimited_users": int(users_row["unlimited_users"] or 0),
            "total_videos": int(jobs_row["total_videos"] or 0),
            "total_srt": int(jobs_row["total_srt"] or 0),
            "total_srt_edited": int(jobs_row["total_srt_edited"] or 0),
            "total_rendered": int(jobs_row["total_rendered"] or 0),
            "avg_stt_sec": float(jobs_row["avg_stt_sec"] or 0.0),
            "avg_render_sec": float(jobs_row["avg_render_sec"] or 0.0),
            "avg_total_sec": float(jobs_row["avg_total_sec"] or 0.0),
            "style_breakdown": [
                {"style_key": r["style_key"], "count": int(r["usage_count"])}
                for r in style_rows
            ],
        }
    finally:
        await conn.close()


# =============================================================================
# СЕКЦИЯ 4. УТИЛИТЫ FFMPEG И МЕДИА
# =============================================================================


@dataclass(frozen=True)
class MediaInfo:
    """Технические метаданные видеофайла, полученные через ffprobe."""

    duration_sec: float
    width: int
    height: int
    has_audio: bool
    file_size_bytes: int


def escape_ass_path(path: Path) -> str:
    """Экранирует путь к ASS-файлу для безопасной подстановки в фильтр FFmpeg."""
    raw = str(path.resolve())
    return (
        raw.replace("\\", "\\\\")
        .replace(":", "\\:")
        .replace("'", "\\'")
        .replace("[", "\\[")
        .replace("]", "\\]")
        .replace(",", "\\,")
        .replace(";", "\\;")
    )


def extract_first_url(text: str | None) -> str | None:
    """Извлекает первую HTTP(S)-ссылку из текста сообщения."""
    if not text:
        return None
    match = URL_EXTRACT_PATTERN.search(text.strip())
    return match.group(0).rstrip(".,);!") if match else None


def check_public_ip(ip_str: str) -> bool:
    """Проверяет, что IP-адрес публичный (защита от SSRF на локальные сети)."""
    ip_obj = ipaddress.ip_address(ip_str)
    return not (
        ip_obj.is_private
        or ip_obj.is_loopback
        or ip_obj.is_link_local
        or ip_obj.is_multicast
        or ip_obj.is_reserved
        or ip_obj.is_unspecified
    )


async def validate_media_url(url: str) -> str:
    """Валидирует URL видео и запрещает обращение к локальным/внутренним хостам."""
    parsed = urlparse(url)
    if parsed.scheme.lower() not in SUPPORTED_URL_SCHEMES:
        raise ValueError("Поддерживаются только ссылки http:// и https://")
    if not parsed.hostname:
        raise ValueError("Некорректная ссылка: отсутствует доменное имя")

    host = parsed.hostname
    try:
        ipaddress.ip_address(host)
        resolved_ips = [host]
    except ValueError:
        loop = asyncio.get_running_loop()
        try:
            addr_info = await loop.getaddrinfo(
                host, None, type=socket.SOCK_STREAM
            )
        except socket.gaierror as exc:
            raise ValueError(f"Не удалось разрешить домен {host}") from exc
        resolved_ips = [entry[4][0] for entry in addr_info if entry[4]]

    if not resolved_ips:
        raise ValueError("Не удалось определить IP-адрес ресурса")

    for ip_str in resolved_ips:
        if not check_public_ip(ip_str):
            raise ValueError("Доступ к локальным и внутренним адресам запрещён")

    return url


class ProcessCancelledError(RuntimeError):
    """Исключение при принудительной отмене фонового процесса пользователем."""


class WorkerOomError(RuntimeError):
    """Исключение при аварийном завершении подпроцесса (STT/FFmpeg) из-за нехватки RAM."""


class RenderStallError(TimeoutError):
    """Исключение при зависании FFmpeg без продвижения по кадрам или времени видео."""


def read_stderr_tail(stderr_path: Path) -> str:
    """Безопасно читает хвост лога ошибок подпроцесса для диагностики."""
    if not stderr_path.exists():
        return ""
    with suppress(OSError):
        raw = stderr_path.read_text(encoding="utf-8", errors="replace").strip()
        return raw[-STDERR_TAIL_MAX_CHARS:]
    return ""


@dataclass
class ActiveProcessEntry:
    """Запись о выполняющемся подпроцессе пользователя для мгновенной отмены."""

    proc: asyncio.subprocess.Process
    cancelled: bool = False


async def terminate_process(proc: asyncio.subprocess.Process) -> None:
    """Мягко останавливает подпроцесс (SIGTERM), а при зависании добивает SIGKILL."""
    if proc.returncode is not None:
        return
    with suppress(ProcessLookupError):
        proc.terminate()
    try:
        await asyncio.wait_for(proc.wait(), timeout=PROCESS_KILL_GRACE_SEC)
    except asyncio.TimeoutError:
        with suppress(ProcessLookupError):
            proc.kill()
        with suppress(Exception):
            await proc.wait()


def register_user_process(
    registry: dict[int, ActiveProcessEntry] | None,
    user_id: int | None,
    proc: asyncio.subprocess.Process,
) -> ActiveProcessEntry:
    """Регистрирует активный подпроцесс пользователя в общем реестре."""
    entry = ActiveProcessEntry(proc=proc)
    if registry is not None and user_id is not None:
        registry[user_id] = entry
    return entry


def unregister_user_process(
    registry: dict[int, ActiveProcessEntry] | None,
    user_id: int | None,
    entry: ActiveProcessEntry,
) -> None:
    """Удаляет завершённый подпроцесс пользователя из реестра."""
    if registry is not None and user_id is not None and registry.get(user_id) is entry:
        registry.pop(user_id, None)


async def cancel_user_process(
    registry: dict[int, ActiveProcessEntry] | None,
    user_id: int | None,
) -> bool:
    """Прерывает текущий активный процесс (STT/FFmpeg/yt-dlp) для пользователя."""
    if registry is None or user_id is None:
        return False
    entry = registry.get(user_id)
    if entry is None:
        return False
    entry.cancelled = True
    await terminate_process(entry.proc)
    return True


async def run_command(
    args: list[str],
    timeout_sec: int,
    cwd: Path | None = None,
    user_id: int | None = None,
    active_processes: dict[int, ActiveProcessEntry] | None = None,
) -> tuple[str, str]:
    """Запускает внешний процесс асинхронно с контролем таймаута и отмены."""
    proc = await asyncio.create_subprocess_exec(
        *args,
        stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.PIPE,
        cwd=str(cwd) if cwd else None,
    )
    entry = register_user_process(active_processes, user_id, proc)
    try:
        stdout_b, stderr_b = await asyncio.wait_for(
            proc.communicate(), timeout=timeout_sec
        )
    except asyncio.TimeoutError as exc:
        await terminate_process(proc)
        raise RuntimeError(
            f"Превышено время выполнения команды {args[0]} ({timeout_sec} сек)"
        ) from exc
    finally:
        unregister_user_process(active_processes, user_id, entry)

    if entry.cancelled:
        raise ProcessCancelledError("Операция прервана пользователем")

    stdout = stdout_b.decode("utf-8", errors="replace")
    stderr = stderr_b.decode("utf-8", errors="replace")
    if proc.returncode != 0:
        tail = stderr.strip()[-STDERR_TAIL_MAX_CHARS:]
        raise RuntimeError(f"Ошибка команды {args[0]} (код {proc.returncode}): {tail}")
    return stdout, stderr


def create_session_dir(base_dir: Path, user_id: int) -> Path:
    """Создаёт изолированную временную директорию для одной сессии обработки."""
    session_dir = base_dir / f"u{user_id}_{uuid.uuid4().hex[:SESSION_ID_HEX_LENGTH]}"
    session_dir.mkdir(parents=True, exist_ok=True)
    return session_dir


def cleanup_session_dir(path_str: str | None) -> None:
    """Безопасно удаляет временную директорию сессии со всеми файлами."""
    if not path_str:
        return
    target = Path(path_str)
    if target.exists() and target.is_dir():
        shutil.rmtree(target, ignore_errors=True)


def purge_stale_dirs(base_dir: Path, ttl_sec: int = TEMP_DIR_TTL_SECONDS) -> int:
    """Удаляет устаревшие временные папки, оставшиеся после незавершённых сессий."""
    if not base_dir.exists():
        return 0
    cutoff = time.time() - ttl_sec
    removed = 0
    for item in base_dir.iterdir():
        if not item.is_dir():
            continue
        with suppress(OSError):
            if item.stat().st_mtime < cutoff:
                shutil.rmtree(item, ignore_errors=True)
                removed += 1
    return removed


async def probe_media(video_path: Path) -> MediaInfo:
    """Извлекает длительность, реальные размеры с учётом поворота и наличие аудио через ffprobe."""
    stdout, _ = await run_command(
        [
            "ffprobe",
            "-v",
            "error",
            "-print_format",
            "json",
            "-show_format",
            "-show_streams",
            str(video_path),
        ],
        timeout_sec=FFPROBE_TIMEOUT_SEC,
    )
    payload = json.loads(stdout)
    streams = payload.get("streams", [])
    fmt = payload.get("format", {})

    video_stream = next(
        (s for s in streams if s.get("codec_type") == "video"), None
    )
    audio_stream = next(
        (s for s in streams if s.get("codec_type") == "audio"), None
    )
    if not video_stream:
        raise ValueError("В файле не найдена видеодорожка")

    raw_width = int(video_stream.get("width") or ASS_PLAYRES_FALLBACK_WIDTH)
    raw_height = int(video_stream.get("height") or ASS_PLAYRES_FALLBACK_HEIGHT)

    # Учитываем поворот мобильных видео (Display Matrix / тег rotate)
    rotation = 0
    tags = video_stream.get("tags") or {}
    if "rotate" in tags:
        with suppress(ValueError, TypeError):
            rotation = int(float(tags["rotate"]))
    for side_data in video_stream.get("side_data_list") or []:
        if "rotation" in side_data:
            with suppress(ValueError, TypeError):
                rotation = int(float(side_data["rotation"]))

    if abs(rotation) % FULL_ROTATION_DEGREES in ROTATION_RIGHT_ANGLES:
        display_width, display_height = raw_height, raw_width
    else:
        display_width, display_height = raw_width, raw_height

    duration_raw = fmt.get("duration") or video_stream.get("duration") or 0.0
    duration_sec = max(0.0, float(duration_raw))
    file_size = video_path.stat().st_size if video_path.exists() else 0

    return MediaInfo(
        duration_sec=duration_sec,
        width=display_width,
        height=display_height,
        has_audio=audio_stream is not None,
        file_size_bytes=file_size,
    )


async def extract_audio(
    video_path: Path,
    audio_path: Path,
    ffmpeg_threads: int = DEFAULT_FFMPEG_THREADS,
    user_id: int | None = None,
    active_processes: dict[int, ActiveProcessEntry] | None = None,
) -> Path:
    """Извлекает моно-аудиодорожку 16 кГц PCM WAV для распознавания в faster-whisper."""
    await run_command(
        [
            "ffmpeg",
            "-y",
            "-nostdin",
            "-hide_banner",
            "-loglevel",
            "error",
            "-threads",
            str(max(1, ffmpeg_threads)),
            "-i",
            str(video_path),
            "-vn",
            "-ac",
            str(WHISPER_AUDIO_CHANNELS),
            "-ar",
            str(WHISPER_AUDIO_SAMPLE_RATE),
            "-c:a",
            "pcm_s16le",
            str(audio_path),
        ],
        timeout_sec=FFMPEG_EXTRACT_TIMEOUT_SEC,
        user_id=user_id,
        active_processes=active_processes,
    )
    return audio_path


async def download_telegram_file(
    bot: Bot,
    file_id: str,
    destination: Path,
) -> Path:
    """Скачивает медиафайл пользователя с серверов Telegram."""
    tg_file = await bot.get_file(file_id)
    if not tg_file.file_path:
        raise RuntimeError("Telegram не вернул путь для скачивания файла")
    await bot.download_file(tg_file.file_path, destination=destination)
    return destination


async def inspect_url_media(url: str) -> dict[str, Any]:
    """Получает метаданные видео по ссылке без скачивания для ранней проверки длительности."""
    stdout, _ = await run_command(
        [
            "yt-dlp",
            "--no-playlist",
            "--dump-single-json",
            "--no-warnings",
            "--skip-download",
            "--socket-timeout",
            str(YTDLP_SOCKET_TIMEOUT_SEC),
            url,
        ],
        timeout_sec=YTDLP_PROBE_TIMEOUT_SEC,
    )
    return json.loads(stdout)


async def download_url_media(
    url: str,
    session_dir: Path,
    max_download_mb: int,
    user_id: int | None = None,
    active_processes: dict[int, ActiveProcessEntry] | None = None,
) -> Path:
    """Скачивает видео по внешней ссылке через yt-dlp в обход лимитов Telegram."""
    output_template = str(session_dir / "source_url.%(ext)s")
    format_selector = (
        f"bv*[ext=mp4][height<={YTDLP_MAX_VIDEO_HEIGHT}]+ba[ext=m4a]/"
        f"b[ext=mp4][height<={YTDLP_MAX_VIDEO_HEIGHT}]/"
        f"bv*[height<={YTDLP_MAX_VIDEO_HEIGHT}]+ba/b"
    )
    await run_command(
        [
            "yt-dlp",
            "--no-playlist",
            "--no-warnings",
            "--socket-timeout",
            str(YTDLP_SOCKET_TIMEOUT_SEC),
            "--max-filesize",
            f"{max_download_mb}M",
            "-f",
            format_selector,
            "--merge-output-format",
            "mp4",
            "-o",
            output_template,
            url,
        ],
        timeout_sec=YTDLP_DOWNLOAD_TIMEOUT_SEC,
        user_id=user_id,
        active_processes=active_processes,
    )

    candidates = [
        p
        for p in session_dir.iterdir()
        if p.is_file()
        and p.name.startswith("source_url.")
        and not p.name.endswith(".part")
    ]
    if not candidates:
        raise RuntimeError("Не удалось сохранить видеофайл по указанной ссылке")

    downloaded = max(candidates, key=lambda p: p.stat().st_size)
    if downloaded.stat().st_size > max_download_mb * BYTES_PER_MEGABYTE:
        raise ValueError(
            f"Размер скачанного видео превышает лимит {max_download_mb} МБ"
        )
    return downloaded


def compute_render_dimensions(
    width: int,
    height: int,
    max_short_side: int,
) -> tuple[int, int]:
    """Вычисляет чётные размеры выходного видео с ограничением меньшей стороны."""
    even_w = max(2, width - (width % 2))
    even_h = max(2, height - (height % 2))
    short_side = min(even_w, even_h)
    if short_side <= max_short_side:
        return even_w, even_h

    ratio = max_short_side / float(short_side)
    scaled_w = max(2, int(round((even_w * ratio) / 2.0)) * 2)
    scaled_h = max(2, int(round((even_h * ratio) / 2.0)) * 2)
    return scaled_w, scaled_h


def parse_ffmpeg_time_sec(key: str, raw_value: str) -> float | None:
    """Разбирает текущее время рендера из строк вывода FFmpeg (-progress pipe:1)."""
    val = raw_value.strip()
    if not val or val.upper() == "N/A":
        return None
    if key in ("out_time_us", "out_time_ms"):
        with suppress(ValueError):
            parsed = int(val)
            if parsed >= 0:
                return parsed / MICROSECONDS_PER_SECOND
        return None
    if key == "out_time":
        parts = val.split(":")
        if len(parts) == 3:
            with suppress(ValueError):
                hours, mins, secs = int(parts[0]), int(parts[1]), float(parts[2])
                total = hours * SECONDS_PER_HOUR + mins * SECONDS_PER_MINUTE + secs
                if total >= 0:
                    return total
    return None


async def run_ffmpeg_with_progress(
    ffmpeg_args: list[str],
    total_duration_sec: float,
    stage: str,
    stderr_log_path: Path,
    stall_timeout_sec: int,
    max_timeout_sec: int,
    cwd: Path | None = None,
    user_id: int | None = None,
    active_processes: dict[int, ActiveProcessEntry] | None = None,
    on_progress: Callable[[dict[str, Any]], Awaitable[None]] | None = None,
) -> None:
    """Запускает FFmpeg с живым прогрессом (-progress pipe:1), watchdog и защитой от OOM."""
    cmd = [
        "ffmpeg",
        "-y",
        "-nostdin",
        "-hide_banner",
        "-nostats",
        "-loglevel",
        "error",
        "-progress",
        "pipe:1",
        "-stats_period",
        str(FFMPEG_PROGRESS_PERIOD_SEC),
        *ffmpeg_args,
    ]

    async def notify_progress(payload: dict[str, Any]) -> None:
        if on_progress is None:
            return
        with suppress(Exception):
            await asyncio.wait_for(
                on_progress(payload), timeout=TELEGRAM_PROGRESS_CALLBACK_TIMEOUT_SEC
            )

    stderr_handle = stderr_log_path.open("wb")
    try:
        proc = await asyncio.create_subprocess_exec(
            *cmd,
            stdout=asyncio.subprocess.PIPE,
            stderr=stderr_handle,
            cwd=str(cwd) if cwd else None,
            limit=WORKER_STDOUT_LINE_LIMIT,
        )
    except Exception:
        stderr_handle.close()
        raise

    entry = register_user_process(active_processes, user_id, proc)
    started_at = time.monotonic()
    last_progress_at = started_at
    last_processed_sec = 0.0
    last_frame = 0
    last_percent = 0
    last_speed = ""
    pending_time_sec = 0.0
    pending_frame = 0

    logger.info(
        "FFmpeg старт | stage=%s | user=%s | dur=%.1fс | stall=%dс | max=%dс",
        stage,
        user_id,
        total_duration_sec,
        stall_timeout_sec,
        max_timeout_sec,
    )

    try:
        assert proc.stdout is not None
        while True:
            if entry.cancelled:
                raise ProcessCancelledError("Рендеринг отменён пользователем")

            now = time.monotonic()
            elapsed_sec = now - started_at
            if elapsed_sec > max_timeout_sec:
                await terminate_process(proc)
                raise TimeoutError(
                    f"Превышено максимальное время рендеринга ({max_timeout_sec} сек) — "
                    "процесс остановлен."
                )

            if (now - last_progress_at) > stall_timeout_sec:
                await terminate_process(proc)
                raise RenderStallError(
                    f"Рендеринг видео завис на {last_processed_sec:.0f} сек "
                    f"(нет продвижения более {stall_timeout_sec} сек) "
                    "и был принудительно остановлен."
                )

            try:
                raw_line = await asyncio.wait_for(
                    proc.stdout.readline(), timeout=WATCHDOG_POLL_INTERVAL_SEC
                )
            except asyncio.TimeoutError:
                await notify_progress(
                    {
                        "stage": stage,
                        "percent": last_percent,
                        "processed_sec": last_processed_sec,
                        "total_sec": total_duration_sec,
                        "speed": last_speed,
                        "elapsed_sec": time.monotonic() - started_at,
                    }
                )
                continue

            if not raw_line:
                break

            decoded = raw_line.decode("utf-8", errors="replace").strip()
            if "=" not in decoded:
                continue

            key, raw_val = decoded.split("=", 1)
            key = key.strip()
            raw_val = raw_val.strip()

            if key == "frame":
                with suppress(ValueError):
                    parsed_frame = int(raw_val)
                    if parsed_frame > pending_frame:
                        pending_frame = parsed_frame
            elif key == "speed":
                if raw_val and raw_val.upper() != "N/A":
                    last_speed = raw_val
            elif key in ("out_time_us", "out_time_ms", "out_time"):
                parsed_sec = parse_ffmpeg_time_sec(key, raw_val)
                if parsed_sec is not None and parsed_sec > pending_time_sec:
                    pending_time_sec = parsed_sec
            elif key == "progress" and raw_val in ("continue", "end"):
                now = time.monotonic()
                time_advanced = (
                    pending_time_sec
                    > last_processed_sec + FFMPEG_PROGRESS_MIN_ADVANCE_SEC
                )
                frame_advanced = pending_frame > last_frame
                if time_advanced or frame_advanced:
                    last_progress_at = now
                    last_processed_sec = max(last_processed_sec, pending_time_sec)
                    last_frame = max(last_frame, pending_frame)
                    if total_duration_sec > 0:
                        clamped = min(total_duration_sec, last_processed_sec)
                        last_percent = min(
                            MAX_PROGRESS_PERCENT_RUNNING,
                            int((clamped / total_duration_sec) * PERCENT_MULTIPLIER),
                        )

                await notify_progress(
                    {
                        "stage": stage,
                        "percent": last_percent,
                        "processed_sec": round(
                            min(total_duration_sec, last_processed_sec)
                            if total_duration_sec > 0
                            else last_processed_sec,
                            1,
                        ),
                        "total_sec": round(total_duration_sec, 1),
                        "speed": last_speed,
                        "elapsed_sec": now - started_at,
                    }
                )

        await proc.wait()
    finally:
        stderr_handle.close()
        unregister_user_process(active_processes, user_id, entry)

    if entry.cancelled:
        raise ProcessCancelledError("Рендеринг отменён пользователем")

    elapsed_total = time.monotonic() - started_at
    logger.info(
        "FFmpeg завершён | stage=%s | user=%s | код=%s | кадров=%d | время=%.1fс",
        stage,
        user_id,
        proc.returncode,
        last_frame,
        elapsed_total,
    )

    if proc.returncode != 0:
        stderr_tail = read_stderr_tail(stderr_log_path)
        if stderr_tail:
            logger.error("FFmpeg stderr (код %s): %s", proc.returncode, stderr_tail)
        if proc.returncode in OOM_EXIT_CODES:
            raise WorkerOomError(
                "Не хватило оперативной памяти (RAM) для рендеринга видео в FFmpeg"
            )
        detail = stderr_tail or f"код возврата {proc.returncode}"
        raise RuntimeError(f"Ошибка FFmpeg (код {proc.returncode}): {detail}")


async def compress_video(
    input_path: Path,
    output_path: Path,
    duration_sec: float,
    target_bytes: int,
    config: BotConfig,
    user_id: int | None = None,
    active_processes: dict[int, ActiveProcessEntry] | None = None,
    on_progress: Callable[[dict[str, Any]], Awaitable[None]] | None = None,
) -> Path:
    """Сжимает готовое видео под целевой лимит размера с контролем прогресса и таймаута."""
    safe_duration = max(1.0, duration_sec)
    total_kbps = int(
        (target_bytes * BITS_PER_BYTE)
        / safe_duration
        / BITS_PER_KILOBIT
        * FFMPEG_BITRATE_SAFETY_FACTOR
    )
    audio_kbps = (
        FFMPEG_LOW_COMPRESS_AUDIO_KBPS
        if total_kbps < FFMPEG_LOW_AUDIO_THRESHOLD_KBPS
        else FFMPEG_COMPRESS_AUDIO_KBPS
    )
    video_kbps = max(FFMPEG_MIN_VIDEO_BITRATE_KBPS, total_kbps - audio_kbps)

    vf_parts = ["scale=trunc(iw/2)*2:trunc(ih/2)*2"]
    if video_kbps < FFMPEG_DOWNSCALE_THRESHOLD_KBPS:
        vf_parts = [
            f"scale=-2:'min({FFMPEG_DOWNSCALE_MAX_HEIGHT},ih)'",
            "scale=trunc(iw/2)*2:trunc(ih/2)*2",
        ]

    total_budget_sec = max(
        config.render_max_timeout_sec,
        int(safe_duration * RENDER_TIMEOUT_PER_VIDEO_SEC)
        + RENDER_TIMEOUT_BASE_OVERHEAD_SEC,
    )

    await run_ffmpeg_with_progress(
        ffmpeg_args=[
            "-threads",
            str(max(1, config.ffmpeg_threads)),
            "-filter_threads",
            str(FFMPEG_FILTER_THREADS),
            "-i",
            str(input_path.resolve()),
            "-map",
            "0:v:0",
            "-map",
            "0:a:0?",
            "-vf",
            ",".join(vf_parts),
            "-fps_mode",
            "vfr",
            "-c:v",
            "libx264",
            "-preset",
            FFMPEG_COMPRESS_PRESET,
            "-b:v",
            f"{video_kbps}k",
            "-maxrate",
            f"{int(video_kbps * FFMPEG_MAXRATE_MULTIPLIER)}k",
            "-bufsize",
            f"{video_kbps * FFMPEG_BUFSIZE_MULTIPLIER}k",
            "-pix_fmt",
            "yuv420p",
            "-c:a",
            "aac",
            "-b:a",
            f"{audio_kbps}k",
            "-max_muxing_queue_size",
            str(FFMPEG_MAX_MUXING_QUEUE_SIZE),
            "-movflags",
            "+faststart",
            str(output_path.resolve()),
        ],
        total_duration_sec=duration_sec,
        stage="compressing",
        stderr_log_path=output_path.parent / "ffmpeg_compress.stderr.log",
        stall_timeout_sec=config.render_stall_timeout_sec,
        max_timeout_sec=total_budget_sec,
        user_id=user_id,
        active_processes=active_processes,
        on_progress=on_progress,
    )
    return output_path


async def render_subtitles(
    video_path: Path,
    ass_path: Path,
    output_path: Path,
    media_info: MediaInfo,
    max_upload_bytes: int,
    config: BotConfig,
    user_id: int | None = None,
    active_processes: dict[int, ActiveProcessEntry] | None = None,
    on_progress: Callable[[dict[str, Any]], Awaitable[None]] | None = None,
) -> tuple[Path, bool, int, int]:
    """Вшивает ASS-субтитры через FFmpeg с живым прогрессом, watchdog и автооткатом при OOM/зависании."""
    total_budget_sec = max(
        config.render_max_timeout_sec,
        int(max(1.0, media_info.duration_sec) * RENDER_TIMEOUT_PER_VIDEO_SEC)
        + RENDER_TIMEOUT_BASE_OVERHEAD_SEC,
    )

    attempts = [
        (
            config.ffmpeg_preset,
            FFMPEG_DEFAULT_CRF,
            max(1, config.ffmpeg_threads),
            FFMPEG_MAX_SHORT_SIDE_PX,
            False,
        ),
        (
            FFMPEG_FALLBACK_PRESET,
            FFMPEG_FALLBACK_CRF,
            1,
            FFMPEG_FALLBACK_MAX_SHORT_SIDE_PX,
            True,
        ),
    ]

    target_w, target_h = compute_render_dimensions(
        media_info.width, media_info.height, FFMPEG_MAX_SHORT_SIDE_PX
    )

    for preset, crf, threads, max_short_side, is_fallback in attempts:
        with suppress(OSError):
            output_path.unlink()

        target_w, target_h = compute_render_dimensions(
            media_info.width, media_info.height, max_short_side
        )
        # Запускаем FFmpeg с cwd в папке ASS-файла, чтобы избежать проблем экранирования пути;
        # выражение scale сохраняет исходные пропорции и ограничивает меньшую сторону без растяжения.
        scale_expr = (
            f"scale='if(lte(iw,ih),min(iw,{max_short_side}),-2)':"
            f"'if(lte(iw,ih),-2,min(ih,{max_short_side}))',"
            "scale=trunc(iw/2)*2:trunc(ih/2)*2"
        )
        video_filter = f"{scale_expr},ass={ass_path.name}"

        try:
            await run_ffmpeg_with_progress(
                ffmpeg_args=[
                    "-threads",
                    str(threads),
                    "-filter_threads",
                    str(FFMPEG_FILTER_THREADS),
                    "-i",
                    str(video_path.resolve()),
                    "-map",
                    "0:v:0",
                    "-map",
                    "0:a:0?",
                    "-vf",
                    video_filter,
                    "-fps_mode",
                    "vfr",
                    "-c:v",
                    "libx264",
                    "-preset",
                    preset,
                    "-crf",
                    str(crf),
                    "-pix_fmt",
                    "yuv420p",
                    "-c:a",
                    "aac",
                    "-b:a",
                    FFMPEG_AUDIO_BITRATE,
                    "-max_muxing_queue_size",
                    str(FFMPEG_MAX_MUXING_QUEUE_SIZE),
                    "-movflags",
                    "+faststart",
                    str(output_path.resolve()),
                ],
                total_duration_sec=media_info.duration_sec,
                stage="rendering",
                stderr_log_path=output_path.parent / "ffmpeg_render.stderr.log",
                stall_timeout_sec=config.render_stall_timeout_sec,
                max_timeout_sec=total_budget_sec,
                cwd=ass_path.parent,
                user_id=user_id,
                active_processes=active_processes,
                on_progress=on_progress,
            )
            break
        except (WorkerOomError, RenderStallError) as exc:
            if is_fallback:
                raise
            reason = "oom" if isinstance(exc, WorkerOomError) else "stall"
            logger.warning(
                "Рендеринг прерван (%s) при preset=%s threads=%d — перезапуск в облегчённом режиме",
                reason,
                preset,
                threads,
            )
            if on_progress is not None:
                with suppress(Exception):
                    await asyncio.wait_for(
                        on_progress(
                            {
                                "stage": "render_fallback",
                                "reason": reason,
                                "force_edit": True,
                            }
                        ),
                        timeout=TELEGRAM_PROGRESS_CALLBACK_TIMEOUT_SEC,
                    )

    if output_path.stat().st_size <= max_upload_bytes:
        return output_path, False, target_w, target_h

    compressed_path = output_path.with_name("rendered_compressed.mp4")
    await compress_video(
        input_path=output_path,
        output_path=compressed_path,
        duration_sec=media_info.duration_sec,
        target_bytes=max_upload_bytes,
        config=config,
        user_id=user_id,
        active_processes=active_processes,
        on_progress=on_progress,
    )
    out_w, out_h = target_w, target_h
    with suppress(Exception):
        compressed_info = await probe_media(compressed_path)
        out_w, out_h = compressed_info.width, compressed_info.height
    return compressed_path, True, out_w, out_h


# =============================================================================
# СЕКЦИЯ 5. РАСПОЗНАВАНИЕ РЕЧИ
# =============================================================================


@dataclass
class WordTiming:
    """Отдельное распознанное слово с точными границами во времени (в секундах)."""

    text: str
    start: float
    end: float


@dataclass
class SubtitleCue:
    """Одна реплика субтитров с общими границами и пословными таймингами."""

    index: int
    start: float
    end: float
    text: str
    words: list[WordTiming]


_WHISPER_MODEL_CACHE: Any = None


def clear_stale_hf_locks(models_dir: Path) -> int:
    """Удаляет зависшие .lock-файлы HuggingFace в кеше моделей после сбоев."""
    locks_dir = models_dir / ".locks"
    if not locks_dir.exists():
        return 0
    removed = 0
    for lock_file in locks_dir.rglob("*.lock"):
        with suppress(OSError):
            lock_file.unlink()
            removed += 1
    return removed


def emit_worker_event(event_type: str, **payload: Any) -> None:
    """Отправляет служебное JSON-событие прогресса из подпроцесса STT в stdout."""
    line = json.dumps({"event": event_type, **payload}, ensure_ascii=False)
    sys.stdout.write(f"{STT_EVENT_PREFIX}{line}\n")
    sys.stdout.flush()


def load_pcm_audio(audio_path: Path) -> np.ndarray:
    """Читает 16 кГц 16-бит PCM WAV напрямую в float32-массив в обход PyAV."""
    with wave.open(str(audio_path), "rb") as wav_file:
        if wav_file.getsampwidth() != PCM_INT16_SAMPLE_WIDTH:
            raise ValueError(
                f"Неожиданная разрядность WAV: {wav_file.getsampwidth()} байт"
            )
        channels = wav_file.getnchannels()
        raw_frames = wav_file.readframes(wav_file.getnframes())

    if not raw_frames:
        return np.zeros(0, dtype=np.float32)

    samples = np.frombuffer(raw_frames, dtype=np.int16).astype(np.float32) / PCM_INT16_SCALE
    if channels > WHISPER_AUDIO_CHANNELS:
        samples = samples.reshape(-1, channels).mean(axis=1).astype(np.float32)
    return np.ascontiguousarray(samples, dtype=np.float32)


class WorkerStallError(TimeoutError):
    """Исключение при зависании распознавания без продвижения по аудиодорожке."""


def resolve_next_smaller_model(current_model: str) -> str | None:
    """Возвращает следующую более лёгкую модель Whisper для отката при нехватке RAM."""
    normalized = current_model.strip().lower()
    if normalized in WHISPER_OOM_FALLBACK_ORDER:
        idx = WHISPER_OOM_FALLBACK_ORDER.index(normalized)
        if idx + 1 < len(WHISPER_OOM_FALLBACK_ORDER):
            return WHISPER_OOM_FALLBACK_ORDER[idx + 1]
        return None
    return "base" if normalized != "base" else "tiny"


def load_whisper_model(config: BotConfig, emit_progress: bool = False) -> Any:
    """Загружает локальную модель faster-whisper (сначала из офлайн-кеша, затем по HTTPS)."""
    global _WHISPER_MODEL_CACHE
    if _WHISPER_MODEL_CACHE is not None:
        return _WHISPER_MODEL_CACHE

    configure_runtime_env(config.whisper_cpu_threads)
    from faster_whisper import WhisperModel

    ensure_directory(config.models_dir)
    common_kwargs: dict[str, Any] = {
        "device": config.whisper_device,
        "compute_type": config.whisper_compute_type,
        "cpu_threads": config.whisper_cpu_threads,
        "num_workers": WHISPER_NUM_WORKERS,
        "download_root": str(config.models_dir),
    }

    # Сначала пробуем загрузить уже скачанную модель без обращений в сеть
    try:
        if emit_progress:
            emit_worker_event("stage", stage="loading_model", model=config.whisper_model)
        _WHISPER_MODEL_CACHE = WhisperModel(
            config.whisper_model,
            local_files_only=True,
            **common_kwargs,
        )
        return _WHISPER_MODEL_CACHE
    except Exception:
        logger.info(
            "Модель %s не найдена в локальном кеше, скачиваю с HuggingFace…",
            config.whisper_model,
        )

    clear_stale_hf_locks(config.models_dir)
    if emit_progress:
        emit_worker_event("stage", stage="downloading_model", model=config.whisper_model)
    _WHISPER_MODEL_CACHE = WhisperModel(
        config.whisper_model,
        local_files_only=False,
        **common_kwargs,
    )
    return _WHISPER_MODEL_CACHE


def extract_segment_words(segment: Any) -> list[WordTiming]:
    """Преобразует слова из сегмента faster-whisper в список WordTiming."""
    extracted: list[WordTiming] = []
    raw_words = getattr(segment, "words", None) or []

    for item in raw_words:
        token = (getattr(item, "word", "") or "").strip()
        if not token:
            continue
        start = max(0.0, float(getattr(item, "start", segment.start)))
        end = max(start + MIN_WORD_DURATION_SEC, float(getattr(item, "end", segment.end)))
        extracted.append(WordTiming(text=token, start=start, end=end))

    if extracted:
        return extracted

    # Резервное распределение таймингов, если модель не вернула слова для сегмента
    seg_text = (getattr(segment, "text", "") or "").strip()
    if not seg_text:
        return []
    return interpolate_words(
        seg_text.split(),
        max(0.0, float(segment.start)),
        max(float(segment.start) + DEFAULT_WORD_DURATION_SEC, float(segment.end)),
    )


def group_words_to_cues(
    words: list[WordTiming],
    is_vertical: bool,
) -> list[SubtitleCue]:
    """Разбивает поток слов на короткие, естественные для чтения реплики субтитров."""
    if not words:
        return []

    max_words = (
        MAX_WORDS_PER_CUE_VERTICAL if is_vertical else MAX_WORDS_PER_CUE_HORIZONTAL
    )
    max_chars = (
        MAX_CHARS_PER_CUE_VERTICAL if is_vertical else MAX_CHARS_PER_CUE_HORIZONTAL
    )

    cues: list[SubtitleCue] = []
    bucket: list[WordTiming] = []

    def flush_bucket() -> None:
        if not bucket:
            return
        cue_text = " ".join(w.text for w in bucket).strip()
        if not cue_text:
            bucket.clear()
            return
        cues.append(
            SubtitleCue(
                index=len(cues) + 1,
                start=bucket[0].start,
                end=max(bucket[-1].end, bucket[0].start + MIN_CUE_DURATION_SEC),
                text=cue_text,
                words=list(bucket),
            )
        )
        bucket.clear()

    for word in words:
        if bucket:
            prev_word = bucket[-1]
            pause_gap = word.start - prev_word.end
            projected_chars = (
                sum(len(w.text) for w in bucket) + len(bucket) + len(word.text)
            )
            projected_duration = word.end - bucket[0].start

            should_split = (
                pause_gap >= CUE_PAUSE_SPLIT_SEC
                or len(bucket) >= max_words
                or projected_chars > max_chars
                or projected_duration > MAX_CUE_DURATION_SEC
            )
            if should_split:
                flush_bucket()

        bucket.append(word)

        # Завершаем реплику на естественной пунктуации
        ends_sentence = word.text.endswith(SENTENCE_END_PUNCTUATION)
        ends_clause = (
            word.text.endswith(CLAUSE_SPLIT_PUNCTUATION)
            and len(bucket) >= MIN_WORDS_FOR_PUNCTUATION_SPLIT
        )
        if ends_sentence or ends_clause:
            flush_bucket()

    flush_bucket()
    return cues


def run_whisper_inference(
    audio_path: Path,
    language: str,
    is_vertical: bool,
    config: BotConfig,
    emit_progress: bool = False,
    word_timestamps: bool = True,
) -> tuple[list[SubtitleCue], str]:
    """Выполняет синхронное распознавание речи и публикует прогресс по сегментам."""
    audio_samples = load_pcm_audio(audio_path)
    if audio_samples.size == 0:
        return [], language

    total_duration_sec = float(audio_samples.size) / WHISPER_AUDIO_SAMPLE_RATE
    model = load_whisper_model(config, emit_progress=emit_progress)
    lang_param = None if language == "auto" else language

    if emit_progress:
        emit_worker_event("stage", stage="transcribing", duration=round(total_duration_sec, 2))

    # Ограничиваем best_of=1 и temperature=(0.0, 0.4), чтобы исключить 25-кратный
    # перебор декодера на CPU на шумных участках, и защищаемся от циклов повторов.
    transcribe_kwargs: dict[str, Any] = {
        "language": lang_param,
        "beam_size": config.whisper_beam_size,
        "best_of": WHISPER_BEST_OF,
        "temperature": WHISPER_TEMPERATURES,
        "word_timestamps": word_timestamps,
        "vad_filter": config.whisper_vad_filter,
        "condition_on_previous_text": False,
        "repetition_penalty": WHISPER_REPETITION_PENALTY,
        "no_repeat_ngram_size": WHISPER_NO_REPEAT_NGRAM_SIZE,
    }
    if word_timestamps:
        transcribe_kwargs["hallucination_silence_threshold"] = (
            WHISPER_HALLUCINATION_SILENCE_SEC
        )

    segments_iter, info = model.transcribe(audio_samples, **transcribe_kwargs)

    all_words: list[WordTiming] = []
    max_seen_end = 0.0
    stagnant_segments = 0

    for segment in segments_iter:
        seg_end = min(total_duration_sec, float(getattr(segment, "end", 0.0)))
        if seg_end <= max_seen_end + WHISPER_PROGRESS_MIN_ADVANCE_SEC:
            stagnant_segments += 1
            if stagnant_segments >= WHISPER_MAX_STAGNANT_SEGMENTS:
                logger.warning(
                    "Обнаружен цикл нулевого продвижения Whisper около %.1f сек — завершаю декодирование",
                    max_seen_end,
                )
                break
        else:
            max_seen_end = seg_end
            stagnant_segments = 0

        all_words.extend(extract_segment_words(segment))
        if emit_progress and total_duration_sec > 0 and stagnant_segments == 0:
            percent = min(
                MAX_PROGRESS_PERCENT_RUNNING,
                int((max_seen_end / total_duration_sec) * PERCENT_MULTIPLIER),
            )
            emit_worker_event(
                "progress",
                processed_sec=round(max_seen_end, 1),
                total_sec=round(total_duration_sec, 1),
                percent=percent,
            )

    detected_lang = getattr(info, "language", None) or language
    cues = group_words_to_cues(all_words, is_vertical=is_vertical)
    return cues, detected_lang


def run_stt_worker_cli(request_path: Path) -> int:
    """Точка входа изолированного подпроцесса распознавания (--stt-worker)."""
    try:
        req = json.loads(request_path.read_text(encoding="utf-8"))
        worker_cfg = BotConfig(
            bot_token="",
            admin_ids=frozenset(),
            db_path=Path(req["models_dir"]),
            temp_dir=Path(req["audio_path"]).parent,
            models_dir=Path(req["models_dir"]),
            whisper_model=str(req["whisper_model"]),
            whisper_device=str(req["whisper_device"]),
            whisper_compute_type=str(req["whisper_compute_type"]),
            whisper_beam_size=int(req["whisper_beam_size"]),
            whisper_cpu_threads=int(req["whisper_cpu_threads"]),
            whisper_vad_filter=bool(req["whisper_vad_filter"]),
            whisper_preload=False,
            stt_model_load_timeout_sec=DEFAULT_STT_MODEL_LOAD_TIMEOUT_SEC,
            stt_stall_timeout_sec=DEFAULT_STT_STALL_TIMEOUT_SEC,
            stt_max_timeout_sec=DEFAULT_STT_MAX_TIMEOUT_SEC,
            ffmpeg_threads=DEFAULT_FFMPEG_THREADS,
            ffmpeg_preset=FFMPEG_DEFAULT_PRESET,
            render_stall_timeout_sec=DEFAULT_RENDER_STALL_TIMEOUT_SEC,
            render_max_timeout_sec=DEFAULT_RENDER_MAX_TIMEOUT_SEC,
            max_free_duration_sec=DEFAULT_MAX_FREE_DURATION_SEC,
            max_url_download_mb=DEFAULT_MAX_URL_DOWNLOAD_MB,
            max_concurrent_stt=DEFAULT_MAX_CONCURRENT_STT,
            max_concurrent_renders=DEFAULT_MAX_CONCURRENT_RENDERS,
            telegram_api_base_url=None,
        )
        configure_runtime_env(worker_cfg.whisper_cpu_threads)

        cues, detected_lang = run_whisper_inference(
            audio_path=Path(req["audio_path"]),
            language=str(req["language"]),
            is_vertical=bool(req["is_vertical"]),
            config=worker_cfg,
            emit_progress=True,
            word_timestamps=bool(req.get("word_timestamps", True)),
        )
        result_path = Path(req["result_path"])
        cues_path = Path(req["cues_path"])
        serialize_cues_json(cues, cues_path)
        result_path.write_text(
            json.dumps(
                {"detected_language": detected_lang, "cues_path": str(cues_path)},
                ensure_ascii=False,
            ),
            encoding="utf-8",
        )
        emit_worker_event("done", detected_language=detected_lang, cue_count=len(cues))
        return 0
    except Exception as exc:
        emit_worker_event("error", message=str(exc))
        logger.exception("Сбой в подпроцессе распознавания STT")
        return 1


def build_worker_env(config: BotConfig) -> dict[str, str]:
    """Готовит переменные окружения для изолированного подпроцесса Whisper."""
    env = os.environ.copy()
    env.setdefault("HF_HUB_DISABLE_XET", "1")
    env.setdefault("HF_HUB_ENABLE_HF_TRANSFER", "0")
    env.setdefault("HF_HUB_DOWNLOAD_TIMEOUT", HF_DOWNLOAD_TIMEOUT_ENV_DEFAULT)
    env.setdefault("HF_HUB_ETAG_TIMEOUT", HF_ETAG_TIMEOUT_ENV_DEFAULT)
    env.setdefault("MALLOC_ARENA_MAX", GLIBC_MALLOC_ARENA_MAX)
    threads_str = str(max(1, config.whisper_cpu_threads))
    env["OMP_NUM_THREADS"] = threads_str
    env["OPENBLAS_NUM_THREADS"] = threads_str
    env["MKL_NUM_THREADS"] = threads_str
    env["PYTHONUNBUFFERED"] = "1"
    return env


async def run_stt_attempt(
    audio_path: Path,
    language: str,
    is_vertical: bool,
    config: BotConfig,
    audio_duration_sec: float = 0.0,
    user_id: int | None = None,
    active_processes: dict[int, ActiveProcessEntry] | None = None,
    on_progress: Callable[[dict[str, Any]], Awaitable[None]] | None = None,
    word_timestamps: bool = True,
) -> tuple[list[SubtitleCue], str]:
    """Выполняет одну попытку распознавания в изолированном подпроцессе с watchdog."""
    work_dir = audio_path.parent
    request_path = work_dir / "stt_request.json"
    result_path = work_dir / "stt_result.json"
    cues_path = work_dir / "stt_cues.json"
    stderr_path = work_dir / "stt_worker.stderr.log"

    # Удаляем артефакты предыдущей попытки (например, перед откатом на лёгкий/быстрый режим)
    for old_file in (result_path, cues_path):
        with suppress(OSError):
            old_file.unlink()

    request_payload = {
        "audio_path": str(audio_path.resolve()),
        "result_path": str(result_path.resolve()),
        "cues_path": str(cues_path.resolve()),
        "models_dir": str(config.models_dir.resolve()),
        "language": language,
        "is_vertical": is_vertical,
        "whisper_model": config.whisper_model,
        "whisper_device": config.whisper_device,
        "whisper_compute_type": config.whisper_compute_type,
        "whisper_beam_size": config.whisper_beam_size,
        "whisper_cpu_threads": config.whisper_cpu_threads,
        "whisper_vad_filter": config.whisper_vad_filter,
        "word_timestamps": word_timestamps,
    }
    request_path.write_text(
        json.dumps(request_payload, ensure_ascii=False), encoding="utf-8"
    )

    total_budget_sec = max(
        config.stt_max_timeout_sec,
        int(audio_duration_sec * STT_TIMEOUT_PER_AUDIO_SEC)
        + config.stt_model_load_timeout_sec,
    )

    async def notify_progress(payload: dict[str, Any]) -> None:
        if on_progress is None:
            return
        # Ограничиваем время обновления UI, чтобы Telegram API никогда не стопорил watchdog
        with suppress(Exception):
            await asyncio.wait_for(
                on_progress(payload), timeout=TELEGRAM_PROGRESS_CALLBACK_TIMEOUT_SEC
            )

    stderr_handle = stderr_path.open("wb")
    try:
        proc = await asyncio.create_subprocess_exec(
            sys.executable,
            str(Path(__file__).resolve()),
            STT_WORKER_CLI_FLAG,
            str(request_path.resolve()),
            stdout=asyncio.subprocess.PIPE,
            stderr=stderr_handle,
            env=build_worker_env(config),
            limit=WORKER_STDOUT_LINE_LIMIT,
        )
    except Exception:
        stderr_handle.close()
        raise

    entry = register_user_process(active_processes, user_id, proc)
    job_started_at = time.monotonic()
    stage = "starting"
    stage_started_at = job_started_at
    last_progress_at = job_started_at
    last_percent = 0
    last_processed_sec = 0.0
    total_sec = audio_duration_sec
    worker_error: str | None = None

    try:
        assert proc.stdout is not None
        while True:
            if entry.cancelled:
                raise ProcessCancelledError("Распознавание отменено пользователем")

            now = time.monotonic()
            if (now - job_started_at) > total_budget_sec:
                await terminate_process(proc)
                raise TimeoutError(
                    f"Превышено максимальное время распознавания ({total_budget_sec} сек) — "
                    "процесс остановлен."
                )

            if stage in ("starting", "downloading_model", "loading_model"):
                if (now - stage_started_at) > config.stt_model_load_timeout_sec:
                    await terminate_process(proc)
                    clear_stale_hf_locks(config.models_dir)
                    raise TimeoutError(
                        f"Загрузка модели «{config.whisper_model}» зависла "
                        f"(более {config.stt_model_load_timeout_sec} сек). "
                        "Проверьте доступ контейнера к huggingface.co и повторите попытку."
                    )
            elif (now - last_progress_at) > config.stt_stall_timeout_sec:
                await terminate_process(proc)
                raise WorkerStallError(
                    f"Распознавание речи зависло на {last_processed_sec:.0f} сек "
                    f"(нет продвижения более {config.stt_stall_timeout_sec} сек) "
                    "и было принудительно остановлено."
                )

            try:
                raw_line = await asyncio.wait_for(
                    proc.stdout.readline(), timeout=WATCHDOG_POLL_INTERVAL_SEC
                )
            except asyncio.TimeoutError:
                await notify_progress(
                    {
                        "stage": stage,
                        "model": config.whisper_model,
                        "elapsed_sec": time.monotonic() - job_started_at,
                        "percent": last_percent,
                        "processed_sec": last_processed_sec,
                        "total_sec": total_sec,
                    }
                )
                continue

            if not raw_line:
                break

            decoded = raw_line.decode("utf-8", errors="replace").strip()
            if not decoded.startswith(STT_EVENT_PREFIX):
                continue

            with suppress(json.JSONDecodeError):
                evt = json.loads(decoded[len(STT_EVENT_PREFIX) :])
                evt_type = evt.get("event")
                now = time.monotonic()

                if evt_type == "stage":
                    stage = str(evt.get("stage", stage))
                    stage_started_at = now
                    last_progress_at = now
                    if evt.get("duration"):
                        total_sec = float(evt["duration"])
                    logger.info(
                        "STT этап=%s | user=%s | model=%s | word_ts=%s",
                        stage,
                        user_id,
                        config.whisper_model,
                        word_timestamps,
                    )
                elif evt_type == "progress":
                    new_processed = float(evt.get("processed_sec", last_processed_sec))
                    # Сбрасываем таймер зависания только при реальном продвижении по аудио
                    if new_processed > last_processed_sec + WHISPER_PROGRESS_MIN_ADVANCE_SEC:
                        last_progress_at = now
                        last_processed_sec = new_processed
                        last_percent = int(evt.get("percent", last_percent))
                    if evt.get("total_sec"):
                        total_sec = float(evt["total_sec"])
                elif evt_type == "error":
                    worker_error = str(evt.get("message", "Неизвестная ошибка STT"))

                if evt_type in ("stage", "progress"):
                    await notify_progress(
                        {
                            "stage": stage,
                            "model": config.whisper_model,
                            "elapsed_sec": now - job_started_at,
                            "percent": last_percent,
                            "processed_sec": last_processed_sec,
                            "total_sec": total_sec,
                        }
                    )

        await proc.wait()
    finally:
        stderr_handle.close()
        unregister_user_process(active_processes, user_id, entry)

    if entry.cancelled:
        raise ProcessCancelledError("Распознавание отменено пользователем")

    if proc.returncode != 0 or not result_path.exists():
        stderr_tail = read_stderr_tail(stderr_path)
        if stderr_tail:
            logger.error("STT stderr (код %s): %s", proc.returncode, stderr_tail)
        if proc.returncode in OOM_EXIT_CODES and not worker_error:
            raise WorkerOomError(
                f"Не хватило оперативной памяти (RAM) для модели «{config.whisper_model}»"
            )
        detail = worker_error or stderr_tail or f"код возврата {proc.returncode}"
        raise RuntimeError(detail)

    result_data = json.loads(result_path.read_text(encoding="utf-8"))
    cues = deserialize_cues_json(Path(result_data["cues_path"]))
    detected_lang = str(result_data.get("detected_language") or language)
    return cues, detected_lang


async def transcribe_audio(
    audio_path: Path,
    language: str,
    is_vertical: bool,
    config: BotConfig,
    audio_duration_sec: float = 0.0,
    user_id: int | None = None,
    active_processes: dict[int, ActiveProcessEntry] | None = None,
    on_progress: Callable[[dict[str, Any]], Awaitable[None]] | None = None,
) -> tuple[list[SubtitleCue], str]:
    """Запускает распознавание с автооткатом при OOM и автоперезапуском при зависании."""
    attempt_cfg = config
    use_word_timestamps = True
    while True:
        try:
            return await run_stt_attempt(
                audio_path=audio_path,
                language=language,
                is_vertical=is_vertical,
                config=attempt_cfg,
                audio_duration_sec=audio_duration_sec,
                user_id=user_id,
                active_processes=active_processes,
                on_progress=on_progress,
                word_timestamps=use_word_timestamps,
            )
        except WorkerStallError:
            # При зависании DTW/VAD один раз автоматически перезапускаем в быстром режиме
            if not use_word_timestamps:
                raise
            logger.warning(
                "STT завис в режиме word_timestamps=True (%s) — перезапуск в ускоренном режиме",
                attempt_cfg.whisper_model,
            )
            use_word_timestamps = False
            if on_progress is not None:
                with suppress(Exception):
                    await asyncio.wait_for(
                        on_progress(
                            {
                                "stage": "stall_fallback",
                                "model": attempt_cfg.whisper_model,
                                "force_edit": True,
                            }
                        ),
                        timeout=TELEGRAM_PROGRESS_CALLBACK_TIMEOUT_SEC,
                    )
            attempt_cfg = BotConfig(
                **{
                    **attempt_cfg.__dict__,
                    "whisper_beam_size": WHISPER_OOM_FALLBACK_BEAM_SIZE,
                    "whisper_vad_filter": False,
                }
            )
        except WorkerOomError:
            next_model = resolve_next_smaller_model(attempt_cfg.whisper_model)
            # Если уже на tiny с VAD — пробуем отключить ONNX VAD для минимального RAM (~120 МБ)
            if next_model is None and attempt_cfg.whisper_vad_filter:
                next_model = attempt_cfg.whisper_model
                next_vad = False
            elif next_model is not None:
                next_vad = False if next_model == "tiny" else attempt_cfg.whisper_vad_filter
            else:
                raise RuntimeError(
                    "Контейнеру не хватает оперативной памяти (RAM) даже для самой лёгкой "
                    "модели «tiny» без VAD. Увеличьте лимит памяти контейнера хотя бы до 512 МБ–1 ГБ."
                )

            logger.warning(
                "OOM на модели %s (vad=%s) — автоматический переход на %s (vad=%s, beam=%d, threads=1)",
                attempt_cfg.whisper_model,
                attempt_cfg.whisper_vad_filter,
                next_model,
                next_vad,
                WHISPER_OOM_FALLBACK_BEAM_SIZE,
            )
            if on_progress is not None:
                with suppress(Exception):
                    await asyncio.wait_for(
                        on_progress(
                            {
                                "stage": "oom_fallback",
                                "from_model": attempt_cfg.whisper_model,
                                "model": next_model,
                                "force_edit": True,
                            }
                        ),
                        timeout=TELEGRAM_PROGRESS_CALLBACK_TIMEOUT_SEC,
                    )

            attempt_cfg = BotConfig(
                **{
                    **attempt_cfg.__dict__,
                    "whisper_model": next_model,
                    "whisper_beam_size": WHISPER_OOM_FALLBACK_BEAM_SIZE,
                    "whisper_cpu_threads": 1,
                    "whisper_vad_filter": next_vad,
                }
            )


# =============================================================================
# СЕКЦИЯ 6. SRT И ГЕНЕРАЦИЯ ASS-СУБТИТРОВ
# =============================================================================


@dataclass(frozen=True)
class LayoutMetrics:
    """Адаптивные параметры вёрстки субтитров под разрешение конкретного видео."""

    play_res_x: int
    play_res_y: int
    font_size: int
    outline_px: int
    shadow_px: int
    margin_h: int
    margin_v: int
    alignment: int


def convert_sec_to_cs(seconds: float) -> int:
    """Переводит секунды в целые сантисекунды (единица времени ASS)."""
    return max(0, int(round(seconds * CENTISECONDS_PER_SECOND)))


def format_srt_timestamp(seconds: float) -> str:
    """Форматирует секунды в таймкод формата SRT (ЧЧ:ММ:СС,ммм)."""
    total_ms = max(0, int(round(seconds * MILLISECONDS_PER_SECOND)))
    hours, rem = divmod(total_ms, SECONDS_PER_HOUR * MILLISECONDS_PER_SECOND)
    minutes, rem = divmod(rem, SECONDS_PER_MINUTE * MILLISECONDS_PER_SECOND)
    secs, millis = divmod(rem, MILLISECONDS_PER_SECOND)
    return f"{hours:02d}:{minutes:02d}:{secs:02d},{millis:03d}"


def parse_srt_timestamp(raw: str) -> float:
    """Разбирает таймкод SRT в секунды с плавающей точкой."""
    match = SRT_TIMESTAMP_PATTERN.match(raw.strip())
    if not match:
        raise ValueError(f"Некорректный таймкод SRT: {raw!r}")
    hours, minutes, secs, frac = match.groups()
    millis = int(frac.ljust(3, "0")[:3])
    return (
        int(hours) * SECONDS_PER_HOUR
        + int(minutes) * SECONDS_PER_MINUTE
        + int(secs)
        + millis / MILLISECONDS_PER_SECOND
    )


def format_ass_timestamp(centiseconds: int) -> str:
    """Форматирует сантисекунды в таймкод формата ASS (Ч:ММ:СС.цц)."""
    total_cs = max(0, centiseconds)
    hours, rem = divmod(total_cs, SECONDS_PER_HOUR * CENTISECONDS_PER_SECOND)
    minutes, rem = divmod(rem, SECONDS_PER_MINUTE * CENTISECONDS_PER_SECOND)
    secs, cs = divmod(rem, CENTISECONDS_PER_SECOND)
    return f"{hours}:{minutes:02d}:{secs:02d}.{cs:02d}"


def escape_ass_text(text: str) -> str:
    """Экранирует спецсимволы пользовательского текста для безопасной вставки в ASS."""
    cleaned = text.replace("{", "(").replace("}", ")")
    cleaned = cleaned.replace("\\", "\\\u200b")
    cleaned = cleaned.replace("\r\n", "\n").replace("\r", "\n")
    return cleaned.replace("\n", "\\N")


def normalize_word_token(token: str) -> str:
    """Приводит слово к нижнему регистру без пунктуации для сопоставления правок."""
    return WORD_CLEAN_PATTERN.sub("", token.lower())


def decode_srt_bytes(raw_bytes: bytes) -> str:
    """Декодирует загруженный .srt-файл с поддержкой UTF-8 BOM и Windows-1251."""
    for encoding in ("utf-8-sig", "cp1251", "latin-1"):
        try:
            return raw_bytes.decode(encoding)
        except UnicodeDecodeError:
            continue
    raise ValueError("Не удалось определить кодировку файла .srt")


def serialize_srt(cues: list[SubtitleCue]) -> str:
    """Сериализует список реплик в стандартный текст файла .srt."""
    blocks: list[str] = []
    for idx, cue in enumerate(cues, start=1):
        start_str = format_srt_timestamp(cue.start)
        end_str = format_srt_timestamp(cue.end)
        blocks.append(f"{idx}\n{start_str} --> {end_str}\n{cue.text.strip()}")
    return "\n\n".join(blocks) + "\n"


def interpolate_words(
    tokens: list[str],
    start: float,
    end: float,
) -> list[WordTiming]:
    """Пропорционально распределяет тайминги слов по длине внутри заданного интервала."""
    if not tokens:
        return []
    safe_start = max(0.0, start)
    safe_end = max(safe_start + MIN_CUE_DURATION_SEC, end)
    total_span = safe_end - safe_start

    weights = [max(1, len(normalize_word_token(tok)) or len(tok)) for tok in tokens]
    total_weight = sum(weights)

    result: list[WordTiming] = []
    cursor = safe_start
    for idx, (tok, weight) in enumerate(zip(tokens, weights)):
        if idx == len(tokens) - 1:
            word_end = safe_end
        else:
            word_end = cursor + total_span * (weight / total_weight)
        result.append(
            WordTiming(
                text=tok,
                start=cursor,
                end=max(cursor + MIN_WORD_DURATION_SEC, word_end),
            )
        )
        cursor = word_end
    return result


def parse_srt(srt_text: str) -> list[SubtitleCue]:
    """Парсит и валидирует содержимое файла .srt, возвращая список SubtitleCue."""
    normalized = srt_text.replace("\r\n", "\n").replace("\r", "\n").strip()
    if not normalized:
        raise ValueError("Файл .srt пустой")

    raw_blocks = re.split(r"\n{2,}", normalized)
    cues: list[SubtitleCue] = []

    for block in raw_blocks:
        lines = [ln.strip() for ln in block.split("\n") if ln.strip()]
        if not lines:
            continue

        time_line_idx = -1
        for idx, line in enumerate(lines):
            if "-->" in line:
                time_line_idx = idx
                break

        if time_line_idx == -1:
            raise ValueError(
                f"Не найдена строка таймкода в блоке: {lines[0][:SRT_ERROR_SNIPPET_CHARS]!r}"
            )

        match = SRT_TIMECODE_LINE_PATTERN.match(lines[time_line_idx])
        if not match:
            raise ValueError(
                "Некорректный формат таймкода: "
                f"{lines[time_line_idx][:SRT_ERROR_SNIPPET_CHARS]!r}"
            )

        start_sec = parse_srt_timestamp(match.group(1))
        end_sec = parse_srt_timestamp(match.group(2))
        if end_sec <= start_sec:
            end_sec = start_sec + DEFAULT_WORD_DURATION_SEC

        text_lines = lines[time_line_idx + 1 :]
        if not text_lines:
            continue
        cue_text = "\n".join(text_lines).strip()
        if not cue_text:
            continue

        tokens = cue_text.split()
        cues.append(
            SubtitleCue(
                index=len(cues) + 1,
                start=start_sec,
                end=end_sec,
                text=cue_text,
                words=interpolate_words(tokens, start_sec, end_sec),
            )
        )

    if not cues:
        raise ValueError("В файле .srt не найдено ни одной реплики с текстом")

    cues.sort(key=lambda c: (c.start, c.end))
    for idx, cue in enumerate(cues, start=1):
        cue.index = idx
    return cues


def align_cue_words(
    edited_cue: SubtitleCue,
    original_words: list[WordTiming],
) -> list[WordTiming]:
    """Сопоставляет отредактированные слова реплики с исходными таймингами Whisper."""
    edited_tokens = edited_cue.text.split()
    if not edited_tokens:
        return []

    window_words = [
        w
        for w in original_words
        if w.end >= edited_cue.start - SRT_ALIGNMENT_WINDOW_SEC
        and w.start <= edited_cue.end + SRT_ALIGNMENT_WINDOW_SEC
    ]
    if not window_words:
        return interpolate_words(edited_tokens, edited_cue.start, edited_cue.end)

    orig_norm = [normalize_word_token(w.text) for w in window_words]
    edit_norm = [normalize_word_token(t) for t in edited_tokens]

    matcher = difflib.SequenceMatcher(None, orig_norm, edit_norm)
    matched: list[WordTiming | None] = [None] * len(edited_tokens)

    for block in matcher.get_matching_blocks():
        for offset in range(block.size):
            o_word = window_words[block.a + offset]
            e_idx = block.b + offset
            clamped_start = min(max(o_word.start, edited_cue.start), edited_cue.end)
            clamped_end = min(
                max(o_word.end, clamped_start + MIN_WORD_DURATION_SEC), edited_cue.end
            )
            matched[e_idx] = WordTiming(
                text=edited_tokens[e_idx],
                start=clamped_start,
                end=clamped_end,
            )

    if all(item is None for item in matched):
        return interpolate_words(edited_tokens, edited_cue.start, edited_cue.end)

    # Заполняем несовпавшие участки интерполяцией между соседними якорями
    idx = 0
    total = len(matched)
    while idx < total:
        if matched[idx] is not None:
            idx += 1
            continue
        gap_end = idx
        while gap_end < total and matched[gap_end] is None:
            gap_end += 1

        left_bound = (
            matched[idx - 1].end if idx > 0 and matched[idx - 1] else edited_cue.start
        )
        right_bound = (
            matched[gap_end].start
            if gap_end < total and matched[gap_end]
            else edited_cue.end
        )
        if right_bound <= left_bound:
            right_bound = min(
                edited_cue.end,
                left_bound + DEFAULT_WORD_DURATION_SEC * (gap_end - idx),
            )

        filled = interpolate_words(edited_tokens[idx:gap_end], left_bound, right_bound)
        for offset, timing in enumerate(filled):
            matched[idx + offset] = timing
        idx = gap_end

    # Гарантируем монотонность таймингов
    result: list[WordTiming] = []
    prev_end = edited_cue.start
    for item in matched:
        assert item is not None
        start_val = max(prev_end, min(item.start, edited_cue.end))
        end_val = max(start_val + MIN_WORD_DURATION_SEC, min(item.end, edited_cue.end))
        result.append(WordTiming(text=item.text, start=start_val, end=end_val))
        prev_end = end_val

    if result:
        result[-1].end = max(result[-1].end, edited_cue.end)
    return result


def realign_edited_cues(
    edited_cues: list[SubtitleCue],
    original_cues: list[SubtitleCue],
) -> list[SubtitleCue]:
    """Восстанавливает пословные тайминги после ручного редактирования .srt пользователем."""
    original_words = [word for cue in original_cues for word in cue.words]
    aligned: list[SubtitleCue] = []
    for idx, cue in enumerate(edited_cues, start=1):
        words = align_cue_words(cue, original_words)
        aligned.append(
            SubtitleCue(
                index=idx,
                start=cue.start,
                end=cue.end,
                text=cue.text,
                words=words,
            )
        )
    return aligned


def serialize_cues_json(cues: list[SubtitleCue], path: Path) -> Path:
    """Сохраняет реплики с пословными таймингами в JSON внутри рабочей сессии."""
    payload = [
        {
            "index": cue.index,
            "start": cue.start,
            "end": cue.end,
            "text": cue.text,
            "words": [
                {"text": w.text, "start": w.start, "end": w.end}
                for w in cue.words
            ],
        }
        for cue in cues
    ]
    path.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
    return path


def deserialize_cues_json(path: Path) -> list[SubtitleCue]:
    """Загружает реплики с пословными таймингами из JSON-файла сессии."""
    raw = json.loads(path.read_text(encoding="utf-8"))
    cues: list[SubtitleCue] = []
    for item in raw:
        words = [
            WordTiming(text=w["text"], start=float(w["start"]), end=float(w["end"]))
            for w in item.get("words", [])
        ]
        cues.append(
            SubtitleCue(
                index=int(item["index"]),
                start=float(item["start"]),
                end=float(item["end"]),
                text=str(item["text"]),
                words=words,
            )
        )
    return cues


def compute_layout_metrics(
    width: int,
    height: int,
    style: dict[str, Any],
    position_key: str,
) -> LayoutMetrics:
    """Рассчитывает адаптивные размеры шрифта, обводки и отступов под пропорции видео."""
    even_w = max(2, width - (width % 2))
    even_h = max(2, height - (height % 2))
    min_dim = min(even_w, even_h)
    is_vertical = even_h > even_w

    font_size = max(
        ASS_MIN_FONT_SIZE_PX, int(round(min_dim * float(style["font_size_ratio"])))
    )
    outline_px = max(
        ASS_MIN_OUTLINE_PX, int(round(font_size * float(style["outline_ratio"])))
    )
    shadow_px = int(round(font_size * float(style.get("shadow_ratio", 0.0))))
    margin_h = max(ASS_MIN_MARGIN_H_PX, int(round(even_w * ASS_MARGIN_H_RATIO)))

    pos = get_position_preset(position_key)
    alignment = int(pos["alignment"])
    if position_key == "center":
        margin_v = 0
    elif is_vertical and position_key == "bottom":
        margin_v = int(round(even_h * ASS_MARGIN_V_VERTICAL_BOTTOM_RATIO))
    elif is_vertical and position_key == "top":
        margin_v = int(round(even_h * ASS_MARGIN_V_VERTICAL_TOP_RATIO))
    else:
        margin_v = int(round(even_h * ASS_MARGIN_V_HORIZONTAL_RATIO))

    return LayoutMetrics(
        play_res_x=even_w,
        play_res_y=even_h,
        font_size=font_size,
        outline_px=outline_px,
        shadow_px=shadow_px,
        margin_h=margin_h,
        margin_v=margin_v,
        alignment=alignment,
    )


def build_ass_header(style: dict[str, Any], metrics: LayoutMetrics) -> str:
    """Формирует заголовок и секцию стилей ASS-файла."""
    bold_flag = -1 if style.get("bold", True) else 0
    return (
        "[Script Info]\n"
        "ScriptType: v4.00+\n"
        "WrapStyle: 0\n"
        "ScaledBorderAndShadow: yes\n"
        f"PlayResX: {metrics.play_res_x}\n"
        f"PlayResY: {metrics.play_res_y}\n\n"
        "[V4+ Styles]\n"
        "Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, "
        "OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, "
        "ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, "
        "Alignment, MarginL, MarginR, MarginV, Encoding\n"
        f"Style: Default,{style['font_name']},{metrics.font_size},"
        f"{style['primary_color']},{style['secondary_color']},"
        f"{style['outline_color']},{style['back_color']},"
        f"{bold_flag},0,0,0,100,100,0,0,"
        f"{style['border_style']},{metrics.outline_px},{metrics.shadow_px},"
        f"{metrics.alignment},{metrics.margin_h},{metrics.margin_h},"
        f"{metrics.margin_v},1\n\n"
        "[Events]\n"
        "Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text\n"
    )


def build_dialogue_line(start_cs: int, end_cs: int, text: str) -> str:
    """Форматирует одну строку события Dialogue для ASS."""
    safe_end = max(start_cs + MIN_FRAME_DURATION_CS, end_cs)
    return (
        f"Dialogue: 0,{format_ass_timestamp(start_cs)},"
        f"{format_ass_timestamp(safe_end)},Default,,0,0,0,,{text}"
    )


def transform_word_display(text: str, uppercase: bool) -> str:
    """Применяет регистр стиля и экранирует слово для ASS."""
    prepared = text.upper() if uppercase else text
    return escape_ass_text(prepared)


def compute_word_frame_bounds(cue: SubtitleCue) -> list[tuple[int, int]]:
    """Строит смежные безразрывные интервалы в сантисекундах для каждого слова реплики."""
    cue_start_cs = convert_sec_to_cs(cue.start)
    cue_end_cs = max(cue_start_cs + MIN_FRAME_DURATION_CS, convert_sec_to_cs(cue.end))
    words = cue.words
    if not words:
        return []

    starts: list[int] = []
    for idx, word in enumerate(words):
        raw_start = convert_sec_to_cs(word.start)
        if idx == 0:
            s_cs = cue_start_cs
        else:
            s_cs = max(starts[-1] + MIN_FRAME_DURATION_CS, raw_start)
        starts.append(s_cs)

    # Убеждаемся, что конец последнего слова не меньше конца всех стартов
    final_end_cs = max(cue_end_cs, starts[-1] + MIN_FRAME_DURATION_CS)
    bounds: list[tuple[int, int]] = []
    for idx, s_cs in enumerate(starts):
        e_cs = starts[idx + 1] if idx + 1 < len(starts) else final_end_cs
        bounds.append((s_cs, max(s_cs + MIN_FRAME_DURATION_CS, e_cs)))
    return bounds


def build_static_events(cues: list[SubtitleCue], style: dict[str, Any]) -> list[str]:
    """Генерирует события ASS для статичных пресетов."""
    uppercase = bool(style.get("uppercase", False))
    use_fade = bool(style.get("use_fade", False))
    fade_tag = f"{{\\fad({ASS_FADE_IN_MS},{ASS_FADE_OUT_MS})}}" if use_fade else ""
    events: list[str] = []

    for cue in cues:
        start_cs = convert_sec_to_cs(cue.start)
        end_cs = convert_sec_to_cs(cue.end)
        text = transform_word_display(cue.text, uppercase)
        events.append(build_dialogue_line(start_cs, end_cs, f"{fade_tag}{text}"))
    return events


def build_word_reveal_events(
    cues: list[SubtitleCue],
    style: dict[str, Any],
) -> list[str]:
    """Генерирует пословное появление без скачков верстки (невидимые будущие слова)."""
    uppercase = bool(style.get("uppercase", False))
    base_color = style["primary_color"]
    active_color = style.get("active_color", base_color)
    events: list[str] = []

    for cue in cues:
        words = cue.words
        bounds = compute_word_frame_bounds(cue)
        if not words or not bounds:
            continue

        display_words = [transform_word_display(w.text, uppercase) for w in words]
        for active_idx, (s_cs, e_cs) in enumerate(bounds):
            pop_ms = min(
                ASS_POP_DURATION_MS,
                max(
                    MILLISECONDS_PER_CENTISECOND,
                    (e_cs - s_cs) * MILLISECONDS_PER_CENTISECOND,
                ),
            )
            parts: list[str] = []
            for w_idx, word_str in enumerate(display_words):
                if w_idx < active_idx:
                    parts.append(
                        f"{{\\1c{base_color}\\1a&H00&\\3a&H00&\\4a&H00&}}{word_str}"
                    )
                elif w_idx == active_idx:
                    parts.append(
                        f"{{\\1c{active_color}\\1a&H00&\\3a&H00&\\4a&H00&"
                        f"\\fscx{ASS_POP_START_SCALE}\\fscy{ASS_POP_START_SCALE}"
                        f"\\t(0,{pop_ms},"
                        f"\\fscx{ASS_POP_NORMAL_SCALE}\\fscy{ASS_POP_NORMAL_SCALE})}}"
                        f"{word_str}"
                        f"{{\\fscx{ASS_POP_NORMAL_SCALE}\\fscy{ASS_POP_NORMAL_SCALE}}}"
                    )
                else:
                    parts.append(f"{{\\1a&HFF&\\3a&HFF&\\4a&HFF&}}{word_str}")
            events.append(build_dialogue_line(s_cs, e_cs, " ".join(parts)))
    return events


def build_letter_reveal_events(
    cues: list[SubtitleCue],
    style: dict[str, Any],
) -> list[str]:
    """Генерирует побуквенное появление текста (печатная машинка) в темпе речи."""
    uppercase = bool(style.get("uppercase", False))
    events: list[str] = []

    for cue in cues:
        words = cue.words
        if not words:
            continue

        # Выстраиваем расписание появления каждого видимого символа внутри своего слова
        full_chars: list[str] = []
        char_starts_cs: list[int] = []

        for w_idx, word in enumerate(words):
            raw_word = word.text.upper() if uppercase else word.text
            if w_idx > 0:
                full_chars.append(" ")
                char_starts_cs.append(convert_sec_to_cs(word.start))

            chars = list(raw_word)
            w_start_cs = convert_sec_to_cs(word.start)
            w_end_cs = max(
                w_start_cs + len(chars) * MIN_FRAME_DURATION_CS,
                convert_sec_to_cs(word.end),
            )
            span_cs = max(len(chars), w_end_cs - w_start_cs)
            for c_idx, ch in enumerate(chars):
                c_start = w_start_cs + int((span_cs * c_idx) / max(1, len(chars)))
                full_chars.append(ch)
                char_starts_cs.append(c_start)

        if not full_chars:
            continue

        # Собираем индексы только непробельных символов для плавной покадровой печати
        step_indices = [i for i, ch in enumerate(full_chars) if ch != " "]
        if not step_indices:
            continue

        cue_start_cs = convert_sec_to_cs(cue.start)
        cue_end_cs = max(
            cue_start_cs + MIN_FRAME_DURATION_CS,
            convert_sec_to_cs(cue.end),
        )
        available_cs = max(MIN_FRAME_DURATION_CS, cue_end_cs - cue_start_cs)

        # Если символов больше, чем доступных сантисекунд, объединяем шаги, чтобы не выходить за реплику
        if len(step_indices) > available_cs:
            batch_size = (len(step_indices) + available_cs - 1) // available_cs
            step_indices = step_indices[batch_size - 1 :: batch_size]
            if step_indices[-1] != len(full_chars) - 1:
                step_indices.append(len(full_chars) - 1)

        step_starts: list[int] = []
        total_steps = len(step_indices)
        for idx, char_pos in enumerate(step_indices):
            remaining_steps = total_steps - idx - 1
            max_allowed = cue_end_cs - remaining_steps * MIN_FRAME_DURATION_CS
            proposed = min(char_starts_cs[char_pos], max_allowed)
            if idx == 0:
                step_starts.append(cue_start_cs)
            else:
                step_starts.append(
                    min(
                        max_allowed,
                        max(step_starts[-1] + MIN_FRAME_DURATION_CS, proposed),
                    )
                )

        final_end_cs = max(cue_end_cs, step_starts[-1] + MIN_FRAME_DURATION_CS)
        for idx, char_pos in enumerate(step_indices):
            s_cs = step_starts[idx]
            e_cs = step_starts[idx + 1] if idx + 1 < total_steps else final_end_cs
            visible_part = escape_ass_text("".join(full_chars[: char_pos + 1]))
            hidden_part = escape_ass_text("".join(full_chars[char_pos + 1 :]))
            if hidden_part:
                line_text = (
                    f"{{\\1a&H00&\\3a&H00&\\4a&H00&}}{visible_part}"
                    f"{{\\1a&HFF&\\3a&HFF&\\4a&HFF&}}{hidden_part}"
                )
            else:
                line_text = f"{{\\1a&H00&\\3a&H00&\\4a&H00&}}{visible_part}"
            events.append(build_dialogue_line(s_cs, e_cs, line_text))

    return events


def build_karaoke_highlight_events(
    cues: list[SubtitleCue],
    style: dict[str, Any],
) -> list[str]:
    """Генерирует караоке-подсветку: сказанные слова раскрашены, текущее выделено."""
    uppercase = bool(style.get("uppercase", False))
    unspoken_color = style["primary_color"]
    spoken_color = style.get("spoken_color", "&H0000E0FF")
    active_color = style.get("active_color", spoken_color)
    events: list[str] = []

    for cue in cues:
        words = cue.words
        bounds = compute_word_frame_bounds(cue)
        if not words or not bounds:
            continue

        display_words = [transform_word_display(w.text, uppercase) for w in words]
        for active_idx, (s_cs, e_cs) in enumerate(bounds):
            pop_ms = min(
                ASS_POP_DURATION_MS,
                max(
                    MILLISECONDS_PER_CENTISECOND,
                    (e_cs - s_cs) * MILLISECONDS_PER_CENTISECOND,
                ),
            )
            parts: list[str] = []
            for w_idx, word_str in enumerate(display_words):
                if w_idx < active_idx:
                    parts.append(f"{{\\1c{spoken_color}}}{word_str}")
                elif w_idx == active_idx:
                    parts.append(
                        f"{{\\1c{active_color}"
                        f"\\fscx{ASS_POP_START_SCALE}\\fscy{ASS_POP_START_SCALE}"
                        f"\\t(0,{pop_ms},"
                        f"\\fscx{ASS_POP_NORMAL_SCALE}\\fscy{ASS_POP_NORMAL_SCALE})}}"
                        f"{word_str}"
                        f"{{\\fscx{ASS_POP_NORMAL_SCALE}\\fscy{ASS_POP_NORMAL_SCALE}}}"
                    )
                else:
                    parts.append(f"{{\\1c{unspoken_color}}}{word_str}")
            events.append(build_dialogue_line(s_cs, e_cs, " ".join(parts)))
    return events


def build_karaoke_fill_events(
    cues: list[SubtitleCue],
    style: dict[str, Any],
) -> list[str]:
    """Генерирует плавную караоке-заливку бегущей строкой через ASS-теги \\kf."""
    uppercase = bool(style.get("uppercase", False))
    events: list[str] = []

    for cue in cues:
        words = cue.words
        if not words:
            continue

        cue_start_cs = convert_sec_to_cs(cue.start)
        cue_end_cs = max(
            cue_start_cs + MIN_FRAME_DURATION_CS, convert_sec_to_cs(cue.end)
        )
        cursor_cs = cue_start_cs
        parts: list[str] = []

        for w_idx, word in enumerate(words):
            w_start_cs = max(cursor_cs, convert_sec_to_cs(word.start))
            w_end_cs = max(w_start_cs + MIN_FRAME_DURATION_CS, convert_sec_to_cs(word.end))

            gap_cs = w_start_cs - cursor_cs
            if w_idx > 0:
                if gap_cs > 0:
                    parts.append(f"{{\\k{gap_cs}}} ")
                else:
                    parts.append(" ")
            elif gap_cs > 0:
                parts.append(f"{{\\k{gap_cs}}}")

            dur_cs = max(MIN_FRAME_DURATION_CS, w_end_cs - w_start_cs)
            word_str = transform_word_display(word.text, uppercase)
            parts.append(f"{{\\kf{dur_cs}}}{word_str}")
            cursor_cs = w_end_cs

        final_end_cs = max(cue_end_cs, cursor_cs)
        events.append(build_dialogue_line(cue_start_cs, final_end_cs, "".join(parts)))
    return events


def build_neon_active_events(
    cues: list[SubtitleCue],
    style: dict[str, Any],
) -> list[str]:
    """Генерирует динамический неоновый акцент на текущем произносимом слове."""
    uppercase = bool(style.get("uppercase", False))
    spoken_color = style["primary_color"]
    unspoken_color = style.get("unspoken_color", "&H40FFFFFF")
    active_color = style.get("active_color", "&H00FFF000")
    base_outline = style["outline_color"]
    active_outline = style.get("active_outline_color", "&H00972EFF")
    events: list[str] = []

    for cue in cues:
        words = cue.words
        bounds = compute_word_frame_bounds(cue)
        if not words or not bounds:
            continue

        display_words = [transform_word_display(w.text, uppercase) for w in words]
        for active_idx, (s_cs, e_cs) in enumerate(bounds):
            pop_ms = min(
                ASS_POP_DURATION_MS,
                max(
                    MILLISECONDS_PER_CENTISECOND,
                    (e_cs - s_cs) * MILLISECONDS_PER_CENTISECOND,
                ),
            )
            parts: list[str] = []
            for w_idx, word_str in enumerate(display_words):
                if w_idx < active_idx:
                    parts.append(
                        f"{{\\1c{spoken_color}\\3c{base_outline}\\blur0}}{word_str}"
                    )
                elif w_idx == active_idx:
                    parts.append(
                        f"{{\\1c{active_color}\\3c{active_outline}"
                        f"\\blur{ASS_NEON_BLUR_STRENGTH}"
                        f"\\fscx{ASS_POP_START_SCALE}\\fscy{ASS_POP_START_SCALE}"
                        f"\\t(0,{pop_ms},"
                        f"\\fscx{ASS_POP_NORMAL_SCALE}\\fscy{ASS_POP_NORMAL_SCALE})}}"
                        f"{word_str}"
                        f"{{\\blur0\\3c{base_outline}"
                        f"\\fscx{ASS_POP_NORMAL_SCALE}\\fscy{ASS_POP_NORMAL_SCALE}}}"
                    )
                else:
                    parts.append(
                        f"{{\\1c{unspoken_color}\\3c{base_outline}\\blur0}}{word_str}"
                    )
            events.append(build_dialogue_line(s_cs, e_cs, " ".join(parts)))
    return events


def generate_ass_file(
    cues: list[SubtitleCue],
    style_key: str,
    position_key: str,
    video_width: int,
    video_height: int,
    output_path: Path,
) -> Path:
    """Генерирует итоговый ASS-файл субтитров выбранного стиля и расположения."""
    style = get_style_preset(style_key)
    metrics = compute_layout_metrics(video_width, video_height, style, position_key)
    header = build_ass_header(style, metrics)

    mode = style.get("mode", "static")
    if mode == "word_reveal":
        events = build_word_reveal_events(cues, style)
    elif mode == "letter_reveal":
        events = build_letter_reveal_events(cues, style)
    elif mode == "karaoke_highlight":
        events = build_karaoke_highlight_events(cues, style)
    elif mode == "karaoke_fill":
        events = build_karaoke_fill_events(cues, style)
    elif mode == "neon_active":
        events = build_neon_active_events(cues, style)
    else:
        events = build_static_events(cues, style)

    content = header + "\n".join(events) + "\n"
    output_path.write_text(content, encoding="utf-8")
    return output_path


# =============================================================================
# СЕКЦИЯ 7. FSM-СОСТОЯНИЯ И КЛАВИАТУРЫ
# =============================================================================


class SubtitleFlow(StatesGroup):
    """Состояния основного пользовательского сценария создания субтитров."""

    choosing_language = State()
    transcribing = State()
    reviewing_srt = State()
    choosing_style = State()
    choosing_position = State()
    rendering = State()


class AdminFlow(StatesGroup):
    """Состояния ввода параметров в админ-панели."""

    waiting_target_user = State()


def build_processing_keyboard() -> InlineKeyboardMarkup:
    """Строит кнопку принудительной отмены во время долгой обработки."""
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [
                InlineKeyboardButton(
                    text="✖️ Прервать обработку", callback_data="flow:cancel"
                )
            ]
        ]
    )


def build_language_keyboard(preferred_lang: str) -> InlineKeyboardMarkup:
    """Строит клавиатуру выбора языка речи с отметкой последнего выбора."""
    buttons: list[InlineKeyboardButton] = []
    for code, label in LANGUAGE_PRESETS.items():
        text = f"✓ {label}" if code == preferred_lang else label
        buttons.append(InlineKeyboardButton(text=text, callback_data=f"lang:{code}"))

    rows = [
        buttons[i : i + LANGUAGE_KEYBOARD_COLUMNS]
        for i in range(0, len(buttons), LANGUAGE_KEYBOARD_COLUMNS)
    ]
    rows.append([InlineKeyboardButton(text="❌ Отмена", callback_data="flow:cancel")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def build_srt_review_keyboard() -> InlineKeyboardMarkup:
    """Строит клавиатуру подтверждения или отмены черновика .srt."""
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [
                InlineKeyboardButton(
                    text="✅ Подтвердить и выбрать стиль",
                    callback_data="srt:confirm",
                )
            ],
            [InlineKeyboardButton(text="❌ Отмена", callback_data="flow:cancel")],
        ]
    )


def build_style_keyboard() -> InlineKeyboardMarkup:
    """Строит единое меню выбора статичных и анимированных стилей субтитров."""
    buttons = [
        InlineKeyboardButton(text=preset["name"], callback_data=f"style:{key}")
        for key, preset in STYLE_PRESETS.items()
    ]
    rows = [
        buttons[i : i + STYLE_KEYBOARD_COLUMNS]
        for i in range(0, len(buttons), STYLE_KEYBOARD_COLUMNS)
    ]
    rows.append([InlineKeyboardButton(text="❌ Отмена", callback_data="flow:cancel")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def build_position_keyboard() -> InlineKeyboardMarkup:
    """Строит клавиатуру выбора расположения субтитров на экране."""
    pos_buttons = [
        InlineKeyboardButton(text=preset["name"], callback_data=f"pos:{key}")
        for key, preset in POSITION_PRESETS.items()
    ]
    return InlineKeyboardMarkup(
        inline_keyboard=[
            pos_buttons,
            [
                InlineKeyboardButton(
                    text="⬅️ Назад к стилям", callback_data="pos:back"
                ),
                InlineKeyboardButton(text="❌ Отмена", callback_data="flow:cancel"),
            ],
        ]
    )


def build_admin_keyboard() -> InlineKeyboardMarkup:
    """Строит главное меню админ-панели."""
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [
                InlineKeyboardButton(
                    text="📊 Статистика использования",
                    callback_data="adm:stats",
                )
            ],
            [
                InlineKeyboardButton(
                    text="👑 Выдать безлимит",
                    callback_data=f"adm:prompt:{ADMIN_ACTION_GRANT}",
                ),
                InlineKeyboardButton(
                    text="🔒 Снять безлимит",
                    callback_data=f"adm:prompt:{ADMIN_ACTION_REVOKE}",
                ),
            ],
            [
                InlineKeyboardButton(
                    text="📋 Список безлимитных",
                    callback_data="adm:unlimited_list",
                ),
                InlineKeyboardButton(
                    text="🔍 Найти пользователя",
                    callback_data=f"adm:prompt:{ADMIN_ACTION_LOOKUP}",
                ),
            ],
        ]
    )


def build_user_card_keyboard(user_id: int, is_unlimited: bool) -> InlineKeyboardMarkup:
    """Строит кнопки быстрого переключения безлимита в карточке пользователя."""
    action_text = "🔒 Снять безлимит" if is_unlimited else "👑 Выдать безлимит"
    target_flag = 0 if is_unlimited else 1
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [
                InlineKeyboardButton(
                    text=action_text,
                    callback_data=f"adm:toggle:{user_id}:{target_flag}",
                )
            ],
            [InlineKeyboardButton(text="⬅️ В меню админа", callback_data="adm:menu")],
        ]
    )


def build_unlimited_keyboard(users: list[dict[str, Any]]) -> InlineKeyboardMarkup:
    """Строит список пользователей с безлимитом и кнопками снятия ограничений."""
    rows: list[list[InlineKeyboardButton]] = []
    for u in users:
        uid = int(u["user_id"])
        handle = f"@{u['username']}" if u.get("username") else f"ID {uid}"
        rows.append(
            [
                InlineKeyboardButton(
                    text=f"🔒 Снять: {handle}",
                    callback_data=f"adm:toggle:{uid}:0",
                )
            ]
        )
    rows.append(
        [InlineKeyboardButton(text="⬅️ В меню админа", callback_data="adm:menu")]
    )
    return InlineKeyboardMarkup(inline_keyboard=rows)


# =============================================================================
# СЕКЦИЯ 8. ХЕНДЛЕРЫ (В ПОРЯДКЕ ПОЛЬЗОВАТЕЛЬСКОГО ФЛОУ)
# =============================================================================

user_router = Router(name="user_flow")


def format_duration_human(seconds: float) -> str:
    """Форматирует длительность в секундах в компактный вид М:СС или СС.С с."""
    if seconds < SECONDS_PER_MINUTE:
        return f"{seconds:.1f} сек"
    total_sec = int(round(seconds))
    mins, secs = divmod(total_sec, SECONDS_PER_MINUTE)
    return f"{mins} мин {secs:02d} сек"


def format_srt_preview(cues: list[SubtitleCue]) -> str:
    """Формирует короткий текстовый предпросмотр первых реплик субтитров."""
    sample = cues[:SRT_PREVIEW_MAX_LINES]
    lines = [
        f"<code>{format_srt_timestamp(c.start)[:SRT_SHORT_TIME_CHARS]}</code> "
        f"{html.escape(c.text)}"
        for c in sample
    ]
    if len(cues) > SRT_PREVIEW_MAX_LINES:
        lines.append(f"<i>… и ещё {len(cues) - SRT_PREVIEW_MAX_LINES} реплик</i>")
    return "\n".join(lines)


def format_stt_progress_text(
    lang_label: str,
    model_name: str,
    payload: dict[str, Any],
) -> str:
    """Форматирует живой статус этапа распознавания речи для сообщения в Telegram."""
    stage = str(payload.get("stage", "starting"))
    elapsed_sec = float(payload.get("elapsed_sec", 0.0))
    elapsed_txt = format_duration_human(elapsed_sec)
    active_model = str(payload.get("model") or model_name)
    safe_lang = html.escape(lang_label)
    safe_model = html.escape(active_model)

    if stage == "oom_fallback":
        from_model = html.escape(str(payload.get("from_model") or model_name))
        return (
            f"⚠️ Не хватило оперативной памяти для модели «<code>{from_model}</code>».\n"
            f"🔄 Автоматически переключаюсь на более лёгкую «<code>{safe_model}</code>»…"
        )
    if stage == "stall_fallback":
        return (
            f"⚠️ Распознавание затянулось на сложном фрагменте.\n"
            f"⚡ Перезапускаю модель «<code>{safe_model}</code>» в ускоренном режиме…"
        )
    if stage == "downloading_model":
        return (
            f"📥 Скачиваю модель распознавания «<code>{safe_model}</code>» "
            f"(первый запуск)…\n"
            f"⏱ Прошло: <b>{elapsed_txt}</b> · повторно скачиваться не будет."
        )
    if stage == "loading_model":
        return (
            f"🧠 Загружаю модель «<code>{safe_model}</code>» в память…\n"
            f"⏱ Прошло: <b>{elapsed_txt}</b>"
        )
    if stage == "transcribing":
        percent = int(payload.get("percent", 0))
        processed = float(payload.get("processed_sec", 0.0))
        total = float(payload.get("total_sec", 0.0))
        if total > 0 and processed > 0:
            return (
                f"🎙 Распознаю речь ({safe_lang})… <b>{percent}%</b>\n"
                f"📊 Обработано: <b>{processed:.0f} / {total:.0f} сек</b> · "
                f"прошло <b>{elapsed_txt}</b>"
            )
        return (
            f"🎙 Распознаю речь ({safe_lang})…\n"
            f"⏱ Прошло: <b>{elapsed_txt}</b>"
        )
    return (
        f"⚙️ Запускаю движок распознавания ({safe_lang})…\n"
        f"⏱ Прошло: <b>{elapsed_txt}</b>"
    )


def format_render_progress_text(
    style_name: str,
    pos_name: str,
    payload: dict[str, Any],
) -> str:
    """Форматирует живой статус этапов вшивания субтитров, сжатия и отправки видео."""
    stage = str(payload.get("stage", "rendering"))
    elapsed_sec = float(payload.get("elapsed_sec", 0.0))
    elapsed_txt = format_duration_human(elapsed_sec)
    safe_style = html.escape(style_name)
    safe_pos = html.escape(pos_name)
    header = (
        f"• Стиль: <b>{safe_style}</b>\n"
        f"• Расположение: <b>{safe_pos}</b>"
    )

    if stage == "render_fallback":
        reason = str(payload.get("reason", "stall"))
        reason_text = (
            "Не хватило оперативной памяти (RAM)"
            if reason == "oom"
            else "Рендеринг затянулся или завис"
        )
        return (
            f"⚠️ {reason_text} при обычном вшивании.\n"
            f"{header}\n\n"
            f"⚡ Автоматически перезапускаю в облегчённом режиме "
            f"(<code>{FFMPEG_FALLBACK_PRESET}</code>, до {FFMPEG_FALLBACK_MAX_SHORT_SIDE_PX}p)…"
        )

    if stage == "compressing":
        percent = int(payload.get("percent", 0))
        processed = float(payload.get("processed_sec", 0.0))
        total = float(payload.get("total_sec", 0.0))
        if total > 0 and processed > 0:
            return (
                f"📦 Сжимаю видео под лимит Telegram… <b>{percent}%</b>\n"
                f"{header}\n\n"
                f"📊 Обработано: <b>{processed:.0f} / {total:.0f} сек</b> · "
                f"прошло <b>{elapsed_txt}</b>"
            )
        return (
            f"📦 Сжимаю видео под лимит Telegram…\n"
            f"{header}\n\n"
            f"⏱ Прошло: <b>{elapsed_txt}</b>"
        )

    if stage == "uploading":
        size_mb = float(payload.get("size_mb", 0.0))
        size_note = f" ({size_mb:.1f} МБ)" if size_mb > 0 else ""
        return (
            f"📤 Субтитры вшиты! Отправляю видео в Telegram{size_note}…\n"
            f"{header}"
        )

    percent = int(payload.get("percent", 0))
    processed = float(payload.get("processed_sec", 0.0))
    total = float(payload.get("total_sec", 0.0))
    speed = str(payload.get("speed") or "").strip()
    speed_part = f" · ⚡ <b>{html.escape(speed)}</b>" if speed else ""

    if total > 0 and processed > 0:
        return (
            f"🎬 Вшиваю субтитры… <b>{percent}%</b>\n"
            f"{header}\n\n"
            f"📊 Обработано: <b>{processed:.0f} / {total:.0f} сек</b>"
            f"{speed_part} · прошло <b>{elapsed_txt}</b>"
        )
    return (
        f"🎬 Вшиваю субтитры…\n"
        f"{header}\n\n"
        f"⏳ Кодирую видео… прошло <b>{elapsed_txt}</b>"
    )


async def deliver_status_message(
    message: Message,
    text: str,
    reply_markup: InlineKeyboardMarkup | None = None,
    fallback_send: bool = False,
) -> tuple[bool, float]:
    """Безопасно обновляет статусное сообщение с таймаутом и резервной отправкой."""
    try:
        await asyncio.wait_for(
            message.edit_text(text, reply_markup=reply_markup),
            timeout=TELEGRAM_EDIT_TIMEOUT_SEC,
        )
        return True, 0.0
    except Exception as exc:
        retry_after = getattr(exc, "retry_after", None)
        if retry_after is not None:
            backoff = float(retry_after) + TELEGRAM_RETRY_BUFFER_SEC
            logger.warning(
                "Telegram flood-limit при обновлении статуса: ждём %.1f сек", backoff
            )
            if fallback_send:
                await asyncio.sleep(min(backoff, TELEGRAM_EDIT_TIMEOUT_SEC))
                with suppress(Exception):
                    await asyncio.wait_for(
                        message.answer(text, reply_markup=reply_markup),
                        timeout=TELEGRAM_EDIT_TIMEOUT_SEC,
                    )
                    return True, backoff
            return False, backoff

        if "message is not modified" in str(exc).lower():
            return True, 0.0

        logger.warning("Не удалось отредактировать статусное сообщение: %s", exc)
        if fallback_send:
            with suppress(Exception):
                await asyncio.wait_for(
                    message.answer(text, reply_markup=reply_markup),
                    timeout=TELEGRAM_EDIT_TIMEOUT_SEC,
                )
                return True, 0.0
        return False, 0.0


async def reset_user_session(
    state: FSMContext,
    config: BotConfig,
    mark_cancelled: bool = False,
) -> None:
    """Очищает FSM-состояние пользователя и удаляет временные файлы сессии."""
    data = await state.get_data()
    if mark_cancelled and data.get("job_id"):
        with suppress(Exception):
            await mark_job_cancelled(config.db_path, int(data["job_id"]))
    cleanup_session_dir(data.get("session_dir"))
    await state.clear()


async def prepare_video_session(
    message: Message,
    state: FSMContext,
    config: BotConfig,
    video_path: Path,
    session_dir: Path,
    source_type: str,
    user_row: dict[str, Any],
    limits: TierLimits,
) -> None:
    """Проверяет скачанное видео, создаёт задачу в БД и предлагает выбрать язык речи."""
    try:
        info = await probe_media(video_path)
    except Exception as exc:
        cleanup_session_dir(str(session_dir))
        await message.answer(f"❌ Не удалось прочитать видеофайл: {html.escape(str(exc))}")
        return

    if not info.has_audio:
        cleanup_session_dir(str(session_dir))
        await message.answer(
            "⚠️ В этом видео нет звуковой дорожки — распознать речь не получится."
        )
        return

    if (
        limits.max_duration_sec is not None
        and info.duration_sec > limits.max_duration_sec
    ):
        cleanup_session_dir(str(session_dir))
        await message.answer(
            f"⏱ Длительность видео ({format_duration_human(info.duration_sec)}) "
            f"превышает ваш лимит ({limits.max_duration_sec} сек).\n"
            f"Текущий тариф: <b>{html.escape(limits.label)}</b>."
        )
        return

    user_id = message.from_user.id if message.from_user else 0
    job_id = await create_job(
        db_path=config.db_path,
        user_id=user_id,
        source_type=source_type,
        duration_sec=info.duration_sec,
    )

    preferred_lang = str(user_row.get("preferred_language") or "auto")
    await state.set_state(SubtitleFlow.choosing_language)
    await state.set_data(
        {
            "job_id": job_id,
            "session_dir": str(session_dir),
            "video_path": str(video_path),
            "video_width": info.width,
            "video_height": info.height,
            "duration_sec": info.duration_sec,
            "file_size_bytes": info.file_size_bytes,
            "has_audio": info.has_audio,
            "srt_edited": False,
        }
    )

    await message.answer(
        f"🎬 Видео принято! Длительность: <b>{format_duration_human(info.duration_sec)}</b> "
        f"({info.width}×{info.height}).\n\n"
        "Выберите язык речи в видео для распознавания:",
        reply_markup=build_language_keyboard(preferred_lang),
    )


# --- Шаг 1. Приветствие, справка, статус, отмена ---


@user_router.message(CommandStart(), StateFilter("*"))
async def handle_start_command(
    message: Message,
    state: FSMContext,
    config: BotConfig,
    active_processes: dict[int, ActiveProcessEntry],
) -> None:
    """Приветствует пользователя, регистрирует его в БД и объясняет порядок работы."""
    user = message.from_user
    if not user:
        return
    await cancel_user_process(active_processes, user.id)
    await reset_user_session(state, config, mark_cancelled=True)

    user_row = await upsert_user(
        config.db_path, user.id, user.username, user.full_name
    )
    limits = resolve_user_limits(user_row, user.id, config)

    await message.answer(
        "👋 <b>Привет! Я бот для создания и вшивания субтитров в видео.</b>\n\n"
        "<b>Как это работает:</b>\n"
        "1️⃣ Пришлите видео, видеосообщение, файл или <b>прямую ссылку на видео</b> "
        "(YouTube, Reels, TikTok, прямые .mp4 и др.).\n"
        "2️⃣ Выберите язык речи — я распознаю аудио и пришлю черновик <code>.srt</code>.\n"
        "3️⃣ Подтвердите <code>.srt</code> или отредактируйте файл и отправьте обратно.\n"
        "4️⃣ Выберите стиль (обычный или анимированный) и расположение — я вошью "
        "субтитры и пришлю готовое видео!\n\n"
        f"📌 Ваш доступ: <b>{html.escape(limits.label)}</b>\n"
        "Команды: /help · /status · /cancel"
    )


@user_router.message(Command("help"), StateFilter("*"))
async def handle_help_command(message: Message, config: BotConfig) -> None:
    """Показывает подробную справку по поддерживаемым источникам и стилям."""
    tg_limit_mb = config.max_tg_download_bytes // BYTES_PER_MEGABYTE
    await message.answer(
        "<b>Справка по работе с ботом</b>\n\n"
        f"• <b>Видео из Telegram:</b> до {tg_limit_mb} МБ (обычное видео, кружок или файл).\n"
        f"• <b>Видео по ссылке:</b> до {config.max_url_download_mb} МБ — просто отправьте "
        "URL, бот скачает видео напрямую в обход лимита Telegram.\n"
        "• <b>Редактирование .srt:</b> откройте присланный файл в любом текстовом редакторе, "
        "исправьте текст или тайминги и отправьте обратно файлом <code>.srt</code>.\n\n"
        f"{format_styles_legend()}"
    )


@user_router.message(Command("status"), StateFilter("*"))
async def handle_status_command(message: Message, config: BotConfig) -> None:
    """Показывает текущий тариф, лимиты и персональную статистику пользователя."""
    user = message.from_user
    if not user:
        return
    user_row = await upsert_user(
        config.db_path, user.id, user.username, user.full_name
    )
    limits = resolve_user_limits(user_row, user.id, config)
    counts = await fetch_user_job_counts(config.db_path, user.id)

    await message.answer(
        "<b>Ваш профиль</b>\n\n"
        f"🆔 ID: <code>{user.id}</code>\n"
        f"🎟 Доступ: <b>{html.escape(limits.label)}</b>\n"
        f"🌐 Язык по умолчанию: <b>{html.escape(get_language_label(str(user_row.get('preferred_language', 'auto'))))}</b>\n"
        f"🎬 Отправлено видео: <b>{counts['total_jobs']}</b>\n"
        f"✅ Вшито роликов: <b>{counts['rendered_count']}</b>"
    )


@user_router.message(Command("cancel"), StateFilter("*"))
async def handle_cancel_command(
    message: Message,
    state: FSMContext,
    config: BotConfig,
    active_processes: dict[int, ActiveProcessEntry],
) -> None:
    """Отменяет текущую сессию обработки видео, останавливает процесс и чистит файлы."""
    uid = message.from_user.id if message.from_user else None
    killed = await cancel_user_process(active_processes, uid)
    current = await state.get_state()
    await reset_user_session(state, config, mark_cancelled=True)
    if current or killed:
        await message.answer("✖️ Текущая обработка прервана. Пришлите новое видео или ссылку.")
    else:
        await message.answer("Активной обработки нет. Пришлите видео или ссылку на него.")


@user_router.callback_query(F.data == "flow:cancel", StateFilter("*"))
async def handle_cancel_callback(
    callback: CallbackQuery,
    state: FSMContext,
    config: BotConfig,
    active_processes: dict[int, ActiveProcessEntry],
) -> None:
    """Обрабатывает нажатие кнопки отмены на любом этапе пользовательского флоу."""
    uid = callback.from_user.id if callback.from_user else None
    await cancel_user_process(active_processes, uid)
    await reset_user_session(state, config, mark_cancelled=True)
    await callback.answer("Отменено")
    if callback.message:
        with suppress(Exception):
            await callback.message.edit_text(
                "✖️ Обработка прервана. Пришлите новое видео или ссылку, когда будете готовы."
            )


# --- Шаг 2. Приём видео (Telegram-файл или ссылка) ---


@user_router.message(
    F.video | F.video_note | F.document,
    StateFilter(None, SubtitleFlow.choosing_language, SubtitleFlow.choosing_style, SubtitleFlow.choosing_position),
)
async def handle_video_message(
    message: Message,
    state: FSMContext,
    bot: Bot,
    config: BotConfig,
) -> None:
    """Принимает видео из Telegram (видео, кружок, документ), проверяет лимиты и скачивает."""
    user = message.from_user
    if not user:
        return

    file_id: str | None = None
    file_size: int = 0
    tg_duration: int | None = None
    source_type = "video"
    ext = ".mp4"

    if message.video:
        file_id = message.video.file_id
        file_size = message.video.file_size or 0
        tg_duration = message.video.duration
        source_type = "video"
        if message.video.file_name:
            suffix = Path(message.video.file_name).suffix.lower()
            if suffix in VIDEO_FILE_EXTENSIONS:
                ext = suffix
    elif message.video_note:
        file_id = message.video_note.file_id
        file_size = message.video_note.file_size or 0
        tg_duration = message.video_note.duration
        source_type = "video_note"
    elif message.document:
        doc = message.document
        mime = (doc.mime_type or "").lower()
        suffix = Path(doc.file_name or "").suffix.lower()
        if not mime.startswith("video/") and suffix not in VIDEO_FILE_EXTENSIONS:
            await message.answer(
                "⚠️ Пожалуйста, отправьте видеофайл или ссылку на видео."
            )
            return
        file_id = doc.file_id
        file_size = doc.file_size or 0
        source_type = "document"
        if suffix in VIDEO_FILE_EXTENSIONS:
            ext = suffix

    if not file_id:
        return

    user_row = await upsert_user(
        config.db_path, user.id, user.username, user.full_name
    )
    limits = resolve_user_limits(user_row, user.id, config)

    # Быстрая проверка длительности до скачивания
    if (
        tg_duration is not None
        and limits.max_duration_sec is not None
        and tg_duration > limits.max_duration_sec
    ):
        await message.answer(
            f"⏱ Длительность видео ({format_duration_human(float(tg_duration))}) "
            f"превышает ваш лимит ({limits.max_duration_sec} сек).\n"
            f"Текущий тариф: <b>{html.escape(limits.label)}</b>."
        )
        return

    # Быстрая проверка лимита размера Telegram Bot API
    if file_size > config.max_tg_download_bytes:
        limit_mb = config.max_tg_download_bytes // BYTES_PER_MEGABYTE
        await message.answer(
            f"⚠️ Файл весит {file_size / BYTES_PER_MEGABYTE:.1f} МБ и превышает лимит "
            f"Telegram Bot API ({limit_mb} МБ).\n\n"
            "💡 Вы можете загрузить видео на любой видеохостинг или файлообменник и "
            "<b>отправить мне ссылку</b> — я скачаю его напрямую!"
        )
        return

    await reset_user_session(state, config, mark_cancelled=True)
    status_msg = await message.answer("⏳ Скачиваю видео из Telegram…")
    session_dir = create_session_dir(config.temp_dir, user.id)
    video_path = session_dir / f"source{ext}"

    try:
        await download_telegram_file(bot, file_id, video_path)
    except Exception as exc:
        cleanup_session_dir(str(session_dir))
        logger.exception("Ошибка скачивания видео из Telegram")
        await status_msg.edit_text(
            f"❌ Не удалось скачать видео: {html.escape(str(exc))}"
        )
        return

    with suppress(Exception):
        await status_msg.delete()

    await prepare_video_session(
        message=message,
        state=state,
        config=config,
        video_path=video_path,
        session_dir=session_dir,
        source_type=source_type,
        user_row=user_row,
        limits=limits,
    )


@user_router.message(
    F.text.func(lambda txt: extract_first_url(txt) is not None),
    StateFilter(None, SubtitleFlow.choosing_language, SubtitleFlow.choosing_style, SubtitleFlow.choosing_position),
)
async def handle_url_message(
    message: Message,
    state: FSMContext,
    config: BotConfig,
    active_processes: dict[int, ActiveProcessEntry],
) -> None:
    """Скачивает видео по внешней ссылке в обход лимита Telegram на размер входящих файлов."""
    user = message.from_user
    url = extract_first_url(message.text)
    if not user or not url:
        return

    user_row = await upsert_user(
        config.db_path, user.id, user.username, user.full_name
    )
    limits = resolve_user_limits(user_row, user.id, config)

    try:
        await validate_media_url(url)
    except ValueError as exc:
        await message.answer(f"⚠️ Ссылка отклонена: {html.escape(str(exc))}")
        return

    await reset_user_session(state, config, mark_cancelled=True)
    status_msg = await message.answer("🔎 Проверяю видео по ссылке…")

    # Предварительная проверка метаданных и длительности до скачивания
    with suppress(Exception):
        meta = await inspect_url_media(url)
        if meta.get("is_live"):
            await status_msg.edit_text("⚠️ Прямые трансляции не поддерживаются.")
            return
        meta_duration = meta.get("duration")
        if (
            meta_duration is not None
            and limits.max_duration_sec is not None
            and float(meta_duration) > limits.max_duration_sec
        ):
            await status_msg.edit_text(
                f"⏱ Видео по ссылке длится {format_duration_human(float(meta_duration))}, "
                f"что превышает ваш лимит ({limits.max_duration_sec} сек).\n"
                f"Текущий тариф: <b>{html.escape(limits.label)}</b>."
            )
            return

    await status_msg.edit_text(
        "⏳ Скачиваю видео по ссылке напрямую…",
        reply_markup=build_processing_keyboard(),
    )
    session_dir = create_session_dir(config.temp_dir, user.id)

    try:
        video_path = await download_url_media(
            url=url,
            session_dir=session_dir,
            max_download_mb=config.max_url_download_mb,
            user_id=user.id,
            active_processes=active_processes,
        )
    except ProcessCancelledError:
        cleanup_session_dir(str(session_dir))
        return
    except Exception as exc:
        cleanup_session_dir(str(session_dir))
        logger.warning("Ошибка скачивания по URL %s: %s", url, exc)
        await status_msg.edit_text(
            "❌ Не удалось скачать видео по этой ссылке.\n"
            f"<i>Детали: {html.escape(str(exc)[:USER_ERROR_PREVIEW_CHARS])}</i>"
        )
        return

    with suppress(Exception):
        await status_msg.delete()

    await prepare_video_session(
        message=message,
        state=state,
        config=config,
        video_path=video_path,
        session_dir=session_dir,
        source_type="url",
        user_row=user_row,
        limits=limits,
    )


# --- Шаг 3. Выбор языка и распознавание речи -> отправка черновика .srt ---


@user_router.callback_query(
    F.data.startswith("lang:"),
    StateFilter(SubtitleFlow.choosing_language),
)
async def handle_language_callback(
    callback: CallbackQuery,
    state: FSMContext,
    config: BotConfig,
    stt_semaphore: asyncio.Semaphore,
    active_processes: dict[int, ActiveProcessEntry],
) -> None:
    """Запускает извлечение аудио и распознавание речи, отправляет черновик .srt."""
    if not callback.data or not callback.message or not callback.from_user:
        return

    lang_code = callback.data.split(":", 1)[1]
    if lang_code not in LANGUAGE_PRESETS:
        await callback.answer("Неизвестный язык", show_alert=True)
        return

    data = await state.get_data()
    video_path = Path(str(data.get("video_path", "")))
    session_dir = Path(str(data.get("session_dir", "")))
    job_id = int(data.get("job_id", 0))
    duration_sec = float(data.get("duration_sec", 0.0))
    user_id = callback.from_user.id

    if not video_path.exists():
        await callback.answer("Сессия устарела", show_alert=True)
        await reset_user_session(state, config)
        return

    await set_user_language(config.db_path, user_id, lang_code)
    await state.set_state(SubtitleFlow.transcribing)
    await callback.answer()

    lang_label = get_language_label(lang_code)
    if stt_semaphore.locked():
        await callback.message.edit_text(
            f"⏳ Вы в очереди на распознавание речи ({html.escape(lang_label)})…\n"
            "Как только ресурс освободится, обработка начнётся автоматически.",
            reply_markup=build_processing_keyboard(),
        )
    else:
        await callback.message.edit_text(
            f"🎙 Подготавливаю аудио и запускаю распознавание ({html.escape(lang_label)})…",
            reply_markup=build_processing_keyboard(),
        )

    started_at = time.monotonic()
    audio_path = session_dir / "audio.wav"
    is_vertical = int(data.get("video_height", 0)) > int(data.get("video_width", 0))
    next_allowed_edit_at = 0.0
    last_rendered_text = ""

    async def update_progress_message(payload: dict[str, Any]) -> None:
        nonlocal next_allowed_edit_at, last_rendered_text
        now = time.monotonic()
        force_edit = bool(payload.get("force_edit", False))
        if not force_edit and now < next_allowed_edit_at:
            return
        new_text = format_stt_progress_text(lang_label, config.whisper_model, payload)
        if new_text == last_rendered_text:
            return
        delivered, backoff = await deliver_status_message(
            callback.message,
            new_text,
            reply_markup=build_processing_keyboard(),
            fallback_send=False,
        )
        if delivered:
            last_rendered_text = new_text
        next_allowed_edit_at = time.monotonic() + max(PROGRESS_EDIT_INTERVAL_SEC, backoff)

    acquired = False
    try:
        try:
            await asyncio.wait_for(
                stt_semaphore.acquire(), timeout=QUEUE_WAIT_TIMEOUT_SEC
            )
            acquired = True
        except asyncio.TimeoutError as exc:
            raise TimeoutError(
                "Слишком долгое ожидание в очереди на распознавание — попробуйте позже."
            ) from exc

        # Если пользователь успел отменить задачу, пока ждал в очереди
        if await state.get_state() != SubtitleFlow.transcribing.state:
            return

        await extract_audio(
            video_path,
            audio_path,
            ffmpeg_threads=config.ffmpeg_threads,
            user_id=user_id,
            active_processes=active_processes,
        )
        cues, detected_lang = await transcribe_audio(
            audio_path=audio_path,
            language=lang_code,
            is_vertical=is_vertical,
            config=config,
            audio_duration_sec=duration_sec,
            user_id=user_id,
            active_processes=active_processes,
            on_progress=update_progress_message,
        )
    except ProcessCancelledError:
        return
    except TimeoutError as exc:
        logger.warning("Таймаут/зависание STT для job_id=%s: %s", job_id, exc)
        if job_id:
            await mark_job_failed(config.db_path, job_id)
        await reset_user_session(state, config)
        await deliver_status_message(
            callback.message,
            f"⏱ {html.escape(str(exc))}",
            fallback_send=True,
        )
        return
    except Exception as exc:
        logger.exception("Ошибка распознавания речи для job_id=%s", job_id)
        if job_id:
            await mark_job_failed(config.db_path, job_id)
        await reset_user_session(state, config)
        await deliver_status_message(
            callback.message,
            "❌ Ошибка при распознавании речи: "
            f"{html.escape(str(exc)[:USER_ERROR_PREVIEW_CHARS])}",
            fallback_send=True,
        )
        return
    finally:
        if acquired:
            stt_semaphore.release()

    stt_elapsed = time.monotonic() - started_at

    if not cues:
        if job_id:
            await mark_job_failed(config.db_path, job_id)
        await reset_user_session(state, config)
        await deliver_status_message(
            callback.message,
            "⚠️ Речь в видео не обнаружена. Попробуйте выбрать язык вручную или "
            "проверить громкость голоса на записи.",
            fallback_send=True,
        )
        return

    srt_path = session_dir / "subtitles_draft.srt"
    srt_path.write_text(serialize_srt(cues), encoding="utf-8")

    original_json_path = serialize_cues_json(cues, session_dir / "cues_original.json")
    active_json_path = serialize_cues_json(cues, session_dir / "cues_active.json")

    if job_id:
        await mark_job_transcribed(
            db_path=config.db_path,
            job_id=job_id,
            language=detected_lang,
            stt_time_sec=stt_elapsed,
        )

    await state.set_state(SubtitleFlow.reviewing_srt)
    await state.update_data(
        language=detected_lang,
        original_cues_path=str(original_json_path),
        active_cues_path=str(active_json_path),
        srt_edited=False,
    )

    await deliver_status_message(
        callback.message,
        f"✅ Речь распознана за <b>{stt_elapsed:.1f} сек</b> "
        f"(язык: <code>{html.escape(detected_lang)}</code>, реплик: <b>{len(cues)}</b>).",
        fallback_send=False,
    )

    await callback.message.answer_document(
        document=FSInputFile(srt_path, filename="subtitles.srt"),
        caption=(
            "📝 <b>Черновик субтитров готов!</b>\n\n"
            f"{format_srt_preview(cues)}\n\n"
            "• Если всё верно — нажмите <b>«Подтвердить и выбрать стиль»</b>.\n"
            "• Если хотите поправить текст или тайминги — отредактируйте этот "
            "<code>.srt</code> файл и пришлите его обратно в этот чат."
        ),
        reply_markup=build_srt_review_keyboard(),
    )


# --- Шаг 4. Приём отредактированного .srt или подтверждение черновика ---


@user_router.message(
    F.document,
    StateFilter(SubtitleFlow.reviewing_srt),
)
async def handle_srt_document(
    message: Message,
    state: FSMContext,
    bot: Bot,
) -> None:
    """Принимает отредактированный .srt от пользователя, валидирует и синхронизирует тайминги слов."""
    doc = message.document
    if not doc:
        return

    suffix = Path(doc.file_name or "").suffix.lower()
    if suffix not in SRT_FILE_EXTENSIONS:
        await message.answer(
            "⚠️ Ожидается файл с расширением <code>.srt</code>. "
            "Отредактируйте черновик и пришлите его обратно или нажмите «Подтвердить»."
        )
        return

    if (doc.file_size or 0) > MAX_SRT_UPLOAD_BYTES:
        max_srt_mb = MAX_SRT_UPLOAD_BYTES // BYTES_PER_MEGABYTE
        await message.answer(f"⚠️ Файл .srt слишком большой (лимит {max_srt_mb} МБ).")
        return

    data = await state.get_data()
    session_dir = Path(str(data.get("session_dir", "")))
    original_cues_path = Path(str(data.get("original_cues_path", "")))
    if not session_dir.exists() or not original_cues_path.exists():
        await message.answer("⚠️ Сессия устарела. Отправьте видео заново.")
        await state.clear()
        return

    edited_srt_path = session_dir / "subtitles_edited.srt"
    try:
        await download_telegram_file(bot, doc.file_id, edited_srt_path)
        srt_text = decode_srt_bytes(edited_srt_path.read_bytes())
        parsed_cues = parse_srt(srt_text)
    except Exception as exc:
        await message.answer(
            f"❌ Не удалось разобрать файл <code>.srt</code>: {html.escape(str(exc))}\n\n"
            "Проверьте формат (номер, таймкод <code>00:00:01,000 --&gt; 00:00:03,500</code>, "
            "текст) и пришлите файл снова.",
            reply_markup=build_srt_review_keyboard(),
        )
        return

    original_cues = deserialize_cues_json(original_cues_path)
    aligned_cues = realign_edited_cues(parsed_cues, original_cues)
    active_json_path = serialize_cues_json(
        aligned_cues, session_dir / "cues_active.json"
    )

    await state.update_data(
        active_cues_path=str(active_json_path),
        srt_edited=True,
    )

    await message.answer(
        f"✏️ <b>Отредактированные субтитры приняты!</b> (реплик: <b>{len(aligned_cues)}</b>)\n\n"
        f"{format_srt_preview(aligned_cues)}\n\n"
        "Пословные тайминги синхронизированы — все анимированные стили и караоке "
        "будут работать корректно. Нажмите подтверждение или пришлите новую правку.",
        reply_markup=build_srt_review_keyboard(),
    )


@user_router.callback_query(
    F.data == "srt:confirm",
    StateFilter(SubtitleFlow.reviewing_srt),
)
async def handle_srt_confirm_callback(
    callback: CallbackQuery,
    state: FSMContext,
) -> None:
    """Подтверждает субтитры и открывает меню выбора стиля."""
    if not callback.message:
        return
    await state.set_state(SubtitleFlow.choosing_style)
    await callback.answer("Субтитры подтверждены")
    with suppress(Exception):
        await callback.message.edit_reply_markup(reply_markup=None)

    await callback.message.answer(
        f"🎨 <b>Шаг 1 из 2: выберите стиль субтитров</b>\n\n{format_styles_legend()}",
        reply_markup=build_style_keyboard(),
    )


# --- Шаг 5. Выбор стиля субтитров ---


@user_router.callback_query(
    F.data.startswith("style:"),
    StateFilter(SubtitleFlow.choosing_style),
)
async def handle_style_callback(
    callback: CallbackQuery,
    state: FSMContext,
) -> None:
    """Сохраняет выбранный стиль и предлагает выбрать расположение на экране."""
    if not callback.data or not callback.message:
        return

    style_key = callback.data.split(":", 1)[1]
    if style_key not in STYLE_PRESETS:
        await callback.answer("Неизвестный стиль", show_alert=True)
        return

    preset = STYLE_PRESETS[style_key]
    await state.update_data(style_key=style_key)
    await state.set_state(SubtitleFlow.choosing_position)
    await callback.answer()

    await callback.message.edit_text(
        f"🎨 Стиль: <b>{preset['name']}</b>\n"
        f"<i>{preset['short_desc']}</i>\n\n"
        "📍 <b>Шаг 2 из 2: выберите расположение субтитров на видео:</b>",
        reply_markup=build_position_keyboard(),
    )


# --- Шаг 6. Выбор расположения и вшивание субтитров ---


@user_router.callback_query(
    F.data == "pos:back",
    StateFilter(SubtitleFlow.choosing_position),
)
async def handle_position_back_callback(
    callback: CallbackQuery,
    state: FSMContext,
) -> None:
    """Возвращает пользователя к выбору стиля субтитров."""
    if not callback.message:
        return
    await state.set_state(SubtitleFlow.choosing_style)
    await callback.answer()
    await callback.message.edit_text(
        f"🎨 <b>Шаг 1 из 2: выберите стиль субтитров</b>\n\n{format_styles_legend()}",
        reply_markup=build_style_keyboard(),
    )


@user_router.callback_query(
    F.data.startswith("pos:"),
    StateFilter(SubtitleFlow.choosing_position),
)
async def handle_position_callback(
    callback: CallbackQuery,
    state: FSMContext,
    config: BotConfig,
    render_semaphore: asyncio.Semaphore,
    active_processes: dict[int, ActiveProcessEntry],
) -> None:
    """Генерирует ASS-файл, вшивает субтитры через FFmpeg и отправляет готовое видео."""
    if not callback.data or not callback.message or not callback.from_user:
        return

    position_key = callback.data.split(":", 1)[1]
    if position_key not in POSITION_PRESETS:
        await callback.answer("Неизвестное расположение", show_alert=True)
        return

    data = await state.get_data()
    style_key = str(data.get("style_key", "classic"))
    video_path = Path(str(data.get("video_path", "")))
    session_dir = Path(str(data.get("session_dir", "")))
    active_cues_path = Path(str(data.get("active_cues_path", "")))
    job_id = int(data.get("job_id", 0))
    user_id = callback.from_user.id

    if not video_path.exists() or not active_cues_path.exists():
        await callback.answer("Сессия устарела", show_alert=True)
        await reset_user_session(state, config)
        return

    style_preset = get_style_preset(style_key)
    pos_preset = get_position_preset(position_key)
    style_name = str(style_preset["name"])
    pos_name = str(pos_preset["name"])
    await state.set_state(SubtitleFlow.rendering)
    await callback.answer()

    initial_text = format_render_progress_text(
        style_name, pos_name, {"stage": "rendering", "elapsed_sec": 0.0}
    )
    await deliver_status_message(
        callback.message,
        initial_text,
        reply_markup=build_processing_keyboard(),
        fallback_send=False,
    )

    video_width = int(data.get("video_width", ASS_PLAYRES_FALLBACK_WIDTH))
    video_height = int(data.get("video_height", ASS_PLAYRES_FALLBACK_HEIGHT))
    media_info = MediaInfo(
        duration_sec=float(data.get("duration_sec", 0.0)),
        width=video_width,
        height=video_height,
        has_audio=bool(data.get("has_audio", True)),
        file_size_bytes=int(data.get("file_size_bytes", 0)),
    )

    started_at = time.monotonic()
    ass_path = session_dir / "subtitles.ass"
    raw_output_path = session_dir / "rendered.mp4"
    next_allowed_edit_at = time.monotonic() + PROGRESS_EDIT_INTERVAL_SEC
    last_rendered_text = initial_text

    async def update_render_progress(payload: dict[str, Any]) -> None:
        nonlocal next_allowed_edit_at, last_rendered_text
        now = time.monotonic()
        force_edit = bool(payload.get("force_edit", False))
        if not force_edit and now < next_allowed_edit_at:
            return
        new_text = format_render_progress_text(style_name, pos_name, payload)
        if new_text == last_rendered_text:
            return
        delivered, backoff = await deliver_status_message(
            callback.message,
            new_text,
            reply_markup=build_processing_keyboard(),
            fallback_send=False,
        )
        if delivered:
            last_rendered_text = new_text
        next_allowed_edit_at = time.monotonic() + max(PROGRESS_EDIT_INTERVAL_SEC, backoff)

    acquired = False
    try:
        cues = deserialize_cues_json(active_cues_path)
        generate_ass_file(
            cues=cues,
            style_key=style_key,
            position_key=position_key,
            video_width=video_width,
            video_height=video_height,
            output_path=ass_path,
        )
        try:
            await asyncio.wait_for(
                render_semaphore.acquire(), timeout=QUEUE_WAIT_TIMEOUT_SEC
            )
            acquired = True
        except asyncio.TimeoutError as exc:
            raise TimeoutError(
                "Слишком долгое ожидание в очереди на рендеринг — попробуйте позже."
            ) from exc

        if await state.get_state() != SubtitleFlow.rendering.state:
            return

        final_video_path, was_compressed, out_width, out_height = await render_subtitles(
            video_path=video_path,
            ass_path=ass_path,
            output_path=raw_output_path,
            media_info=media_info,
            max_upload_bytes=config.max_tg_upload_bytes,
            config=config,
            user_id=user_id,
            active_processes=active_processes,
            on_progress=update_render_progress,
        )
    except ProcessCancelledError:
        return
    except TimeoutError as exc:
        logger.warning("Таймаут/зависание рендеринга для job_id=%s: %s", job_id, exc)
        if job_id:
            await mark_job_failed(config.db_path, job_id)
        await reset_user_session(state, config)
        await deliver_status_message(
            callback.message,
            f"⏱ {html.escape(str(exc))}",
            fallback_send=True,
        )
        return
    except Exception as exc:
        logger.exception("Ошибка рендеринга для job_id=%s", job_id)
        if job_id:
            await mark_job_failed(config.db_path, job_id)
        await reset_user_session(state, config)
        await deliver_status_message(
            callback.message,
            "❌ Ошибка при вшивании субтитров: "
            f"{html.escape(str(exc)[:USER_ERROR_PREVIEW_CHARS])}",
            fallback_send=True,
        )
        return
    finally:
        if acquired:
            render_semaphore.release()

    render_elapsed = time.monotonic() - started_at

    if job_id:
        await mark_job_rendered(
            db_path=config.db_path,
            job_id=job_id,
            style_key=style_key,
            position_key=position_key,
            srt_edited=bool(data.get("srt_edited", False)),
            render_time_sec=render_elapsed,
        )

    compress_note = (
        "\n📦 <i>Видео автоматически сжато под лимит Telegram.</i>"
        if was_compressed
        else ""
    )

    final_size_mb = final_video_path.stat().st_size / BYTES_PER_MEGABYTE
    await deliver_status_message(
        callback.message,
        format_render_progress_text(
            style_name,
            pos_name,
            {"stage": "uploading", "size_mb": final_size_mb},
        ),
        reply_markup=None,
        fallback_send=False,
    )

    try:
        await asyncio.wait_for(
            callback.message.answer_video(
                video=FSInputFile(final_video_path, filename="video_subtitled.mp4"),
                width=max(2, out_width - (out_width % 2)),
                height=max(2, out_height - (out_height % 2)),
                duration=max(1, int(round(media_info.duration_sec))),
                supports_streaming=True,
                request_timeout=TELEGRAM_UPLOAD_TIMEOUT_SEC,
                caption=(
                    f"✅ <b>Готово!</b>\n"
                    f"🎨 Стиль: <b>{style_name}</b> · "
                    f"📍 <b>{pos_name}</b>\n"
                    f"⏱ Вшито за <b>{render_elapsed:.1f} сек</b>{compress_note}"
                ),
            ),
            timeout=TELEGRAM_UPLOAD_TIMEOUT_SEC + TELEGRAM_UPLOAD_WAIT_BUFFER_SEC,
        )
        with suppress(Exception):
            await callback.message.delete()
    except asyncio.TimeoutError:
        logger.warning("Таймаут отправки готового видео в Telegram для job_id=%s", job_id)
        await deliver_status_message(
            callback.message,
            "⏱ Субтитры вшиты, но отправка видео в Telegram превысила таймаут "
            f"({TELEGRAM_UPLOAD_TIMEOUT_SEC} сек). Попробуйте повторить позже.",
            fallback_send=True,
        )
    except Exception as exc:
        logger.exception("Ошибка отправки готового видео для job_id=%s", job_id)
        await deliver_status_message(
            callback.message,
            "❌ Субтитры вшиты, но не удалось отправить видео в Telegram: "
            f"{html.escape(str(exc)[:USER_ERROR_PREVIEW_CHARS])}",
            fallback_send=True,
        )
    finally:
        await reset_user_session(state, config)


# --- Шаг 7. Обработка неожиданных сообщений на этапах флоу ---


@user_router.message(StateFilter(SubtitleFlow.transcribing, SubtitleFlow.rendering))
async def handle_busy_message(message: Message) -> None:
    """Просит пользователя дождаться завершения текущей операции или отменить её."""
    await message.answer(
        "⏳ Сейчас идёт обработка вашего видео — дождитесь завершения "
        "или отправьте /cancel, чтобы принудительно прервать задачу."
    )


@user_router.message(StateFilter(SubtitleFlow.reviewing_srt))
async def handle_srt_hint_message(message: Message) -> None:
    """Подсказывает пользователю, как подтвердить или отредактировать черновик .srt."""
    await message.answer(
        "📝 Пришлите отредактированный файл <code>.srt</code> документом, "
        "нажмите кнопку подтверждения ниже или отправьте /cancel для отмены.",
        reply_markup=build_srt_review_keyboard(),
    )


@user_router.message(StateFilter("*"))
async def handle_fallback_message(message: Message, state: FSMContext) -> None:
    """Направляет пользователя, если пришло неподходящее сообщение."""
    current = await state.get_state()
    if current == SubtitleFlow.choosing_language.state:
        await message.answer("👆 Выберите язык кнопкой выше или отправьте новое видео.")
    elif current == SubtitleFlow.choosing_style.state:
        await message.answer("👆 Выберите стиль субтитров кнопкой выше или /cancel.")
    elif current == SubtitleFlow.choosing_position.state:
        await message.answer("👆 Выберите расположение субтитров кнопкой выше или /cancel.")
    else:
        await message.answer(
            "🎬 Пришлите <b>видео</b> (файлом, роликом, кружком) или <b>ссылку на видео</b>, "
            "и я сделаю для него субтитры!"
        )


# =============================================================================
# СЕКЦИЯ 9. АДМИН-ПАНЕЛЬ
# =============================================================================

admin_router = Router(name="admin_panel")


def check_admin_access(user_id: int | None, config: BotConfig) -> bool:
    """Проверяет, входит ли пользователь в список администраторов."""
    return user_id is not None and user_id in config.admin_ids


def format_stats_report(stats: dict[str, Any]) -> str:
    """Форматирует сводный отчёт статистики для админ-панели."""
    total_rendered = stats["total_rendered"]
    breakdown_lines: list[str] = []

    if stats["style_breakdown"]:
        for entry in stats["style_breakdown"]:
            key = entry["style_key"]
            count = entry["count"]
            preset_name = get_style_preset(key)["name"]
            share = (
                (count / total_rendered) * PERCENT_MULTIPLIER
                if total_rendered > 0
                else 0.0
            )
            breakdown_lines.append(
                f"  • {preset_name}: <b>{count}</b> ({share:.1f}%)"
            )
    else:
        breakdown_lines.append("  • <i>Пока нет вшитых видео</i>")

    breakdown_block = "\n".join(breakdown_lines)
    return (
        "📊 <b>Статистика бота</b>\n\n"
        f"👥 Пользователей: <b>{stats['total_users']}</b> "
        f"(с безлимитом: <b>{stats['unlimited_users']}</b>)\n"
        f"🎬 Видео принято в обработку: <b>{stats['total_videos']}</b>\n"
        f"📝 Сгенерировано .srt: <b>{stats['total_srt']}</b> "
        f"(отредактировано: <b>{stats['total_srt_edited']}</b>)\n"
        f"✅ Готовых видео вшито: <b>{total_rendered}</b>\n\n"
        "⏱ <b>Среднее время обработки:</b>\n"
        f"  • Всего (распознавание + вшивание): <b>{stats['avg_total_sec']:.1f} сек</b>\n"
        f"  • Распознавание речи: <b>{stats['avg_stt_sec']:.1f} сек</b>\n"
        f"  • Вшивание субтитров: <b>{stats['avg_render_sec']:.1f} сек</b>\n\n"
        f"🎨 <b>Разбивка по стилям:</b>\n{breakdown_block}"
    )


def format_user_card(
    user_row: dict[str, Any],
    counts: dict[str, int],
    config: BotConfig,
) -> str:
    """Форматирует карточку пользователя для просмотра и управления лимитами."""
    uid = int(user_row["user_id"])
    username = f"@{user_row['username']}" if user_row.get("username") else "—"
    full_name = html.escape(str(user_row.get("full_name") or "Без имени"))
    limits = resolve_user_limits(user_row, uid, config)
    created = str(user_row.get("created_at") or "")[:ISO_DATE_PREFIX_LEN]

    return (
        "👤 <b>Карточка пользователя</b>\n\n"
        f"🆔 ID: <code>{uid}</code>\n"
        f"👤 Имя: {full_name}\n"
        f"🔗 Username: {html.escape(username)}\n"
        f"🎟 Статус доступа: <b>{html.escape(limits.label)}</b>\n"
        f"📅 В боте с: <code>{html.escape(created)}</code>\n"
        f"🎬 Видео: <b>{counts['total_jobs']}</b> · "
        f"📝 .srt: <b>{counts['srt_count']}</b> · "
        f"✅ Вшито: <b>{counts['rendered_count']}</b>"
    )


@admin_router.message(Command("admin"), StateFilter("*"))
async def handle_admin_command(
    message: Message,
    state: FSMContext,
    config: BotConfig,
    active_processes: dict[int, ActiveProcessEntry],
) -> None:
    """Открывает главное меню админ-панели."""
    uid = message.from_user.id if message.from_user else None
    if not check_admin_access(uid, config):
        await message.answer("⛔️ У вас нет прав доступа к админ-панели.")
        return

    await cancel_user_process(active_processes, uid)
    await reset_user_session(state, config, mark_cancelled=True)
    await message.answer(
        "🛠 <b>Админ-панель</b>\n\n"
        "Выберите раздел для просмотра статистики или управления лимитами пользователей:",
        reply_markup=build_admin_keyboard(),
    )


@admin_router.callback_query(F.data == "adm:menu", StateFilter("*"))
async def handle_admin_menu_callback(
    callback: CallbackQuery,
    state: FSMContext,
    config: BotConfig,
) -> None:
    """Возвращает администратора в главное меню админ-панели."""
    uid = callback.from_user.id if callback.from_user else None
    if not check_admin_access(uid, config) or not callback.message:
        await callback.answer("Нет доступа", show_alert=True)
        return

    await state.clear()
    await callback.answer()
    await callback.message.edit_text(
        "🛠 <b>Админ-панель</b>\n\n"
        "Выберите раздел для просмотра статистики или управления лимитами пользователей:",
        reply_markup=build_admin_keyboard(),
    )


@admin_router.callback_query(F.data == "adm:stats", StateFilter("*"))
async def handle_admin_stats_callback(
    callback: CallbackQuery,
    config: BotConfig,
) -> None:
    """Показывает актуальную статистику использования бота."""
    uid = callback.from_user.id if callback.from_user else None
    if not check_admin_access(uid, config) or not callback.message:
        await callback.answer("Нет доступа", show_alert=True)
        return

    stats = await fetch_admin_stats(config.db_path)
    await callback.answer("Обновлено")
    await callback.message.edit_text(
        format_stats_report(stats),
        reply_markup=InlineKeyboardMarkup(
            inline_keyboard=[
                [
                    InlineKeyboardButton(
                        text="🔄 Обновить", callback_data="adm:stats"
                    ),
                    InlineKeyboardButton(
                        text="⬅️ В меню", callback_data="adm:menu"
                    ),
                ]
            ]
        ),
    )


@admin_router.callback_query(F.data == "adm:unlimited_list", StateFilter("*"))
async def handle_admin_unlimited_callback(
    callback: CallbackQuery,
    config: BotConfig,
) -> None:
    """Показывает список пользователей с выданным безлимитом."""
    uid = callback.from_user.id if callback.from_user else None
    if not check_admin_access(uid, config) or not callback.message:
        await callback.answer("Нет доступа", show_alert=True)
        return

    users = await list_unlimited_users(config.db_path)
    await callback.answer()
    if not users:
        await callback.message.edit_text(
            "📋 <b>Пользователи с безлимитом</b>\n\n"
            "Пока никому не выдан ручной безлимит.",
            reply_markup=InlineKeyboardMarkup(
                inline_keyboard=[
                    [InlineKeyboardButton(text="⬅️ В меню", callback_data="adm:menu")]
                ]
            ),
        )
        return

    lines = ["📋 <b>Пользователи с безлимитом:</b>\n"]
    for u in users:
        handle = f"@{u['username']}" if u.get("username") else "без username"
        name = html.escape(str(u.get("full_name") or ""))
        lines.append(f"• <code>{u['user_id']}</code> ({html.escape(handle)}) {name}")
    lines.append("\nНажмите на пользователя ниже, чтобы вернуть стандартный лимит:")

    await callback.message.edit_text(
        "\n".join(lines),
        reply_markup=build_unlimited_keyboard(users),
    )


@admin_router.callback_query(F.data.startswith("adm:prompt:"), StateFilter("*"))
async def handle_admin_prompt_callback(
    callback: CallbackQuery,
    state: FSMContext,
    config: BotConfig,
) -> None:
    """Переводит администратора в режим ввода ID или @username целевого пользователя."""
    uid = callback.from_user.id if callback.from_user else None
    if not check_admin_access(uid, config) or not callback.message or not callback.data:
        await callback.answer("Нет доступа", show_alert=True)
        return

    action = callback.data.split(":", 2)[2]
    prompt_titles = {
        ADMIN_ACTION_GRANT: "👑 <b>Выдача безлимита</b>\nОтправьте Telegram ID или @username пользователя:",
        ADMIN_ACTION_REVOKE: "🔒 <b>Снятие безлимита</b>\nОтправьте Telegram ID или @username пользователя:",
        ADMIN_ACTION_LOOKUP: "🔍 <b>Поиск пользователя</b>\nОтправьте Telegram ID или @username пользователя:",
    }

    await state.set_state(AdminFlow.waiting_target_user)
    await state.update_data(admin_action=action)
    await callback.answer()
    await callback.message.edit_text(
        prompt_titles.get(action, "Отправьте ID или @username пользователя:"),
        reply_markup=InlineKeyboardMarkup(
            inline_keyboard=[
                [InlineKeyboardButton(text="⬅️ Отмена", callback_data="adm:menu")]
            ]
        ),
    )


@admin_router.message(
    F.text & ~F.text.startswith("/"),
    StateFilter(AdminFlow.waiting_target_user),
)
async def handle_admin_target_message(
    message: Message,
    state: FSMContext,
    config: BotConfig,
) -> None:
    """Обрабатывает введённый администратором ID или @username и применяет действие."""
    uid = message.from_user.id if message.from_user else None
    if not check_admin_access(uid, config) or not message.text:
        await state.clear()
        return

    data = await state.get_data()
    action = str(data.get("admin_action", ADMIN_ACTION_LOOKUP))
    query = message.text.strip()
    user_row = await find_user(config.db_path, query)

    # Разрешаем выдать безлимит заранее по числовому ID, даже если пользователь ещё не писал боту
    if user_row is None and action == ADMIN_ACTION_GRANT and query.isdigit():
        user_row = await set_user_unlimited(config.db_path, int(query), True)
        await state.clear()
        counts = await fetch_user_job_counts(config.db_path, int(query))
        await message.answer(
            "✅ Безлимит выдан заранее (пользователь ещё не запускал бота).\n\n"
            f"{format_user_card(user_row, counts, config)}",
            reply_markup=build_user_card_keyboard(int(query), True),
        )
        return

    if user_row is None:
        await message.answer(
            f"⚠️ Пользователь <code>{html.escape(query)}</code> не найден в базе.\n"
            "Для выдачи безлимита новому пользователю укажите его числовой Telegram ID.",
            reply_markup=InlineKeyboardMarkup(
                inline_keyboard=[
                    [InlineKeyboardButton(text="⬅️ В меню", callback_data="adm:menu")]
                ]
            ),
        )
        return

    target_id = int(user_row["user_id"])
    notice = ""
    if action == ADMIN_ACTION_GRANT:
        user_row = await set_user_unlimited(config.db_path, target_id, True)
        notice = "✅ <b>Безлимит по длительности видео выдан.</b>\n\n"
    elif action == ADMIN_ACTION_REVOKE:
        user_row = await set_user_unlimited(config.db_path, target_id, False)
        notice = "🔒 <b>Безлимит снят, возвращён стандартный лимит.</b>\n\n"

    await state.clear()
    counts = await fetch_user_job_counts(config.db_path, target_id)
    await message.answer(
        f"{notice}{format_user_card(user_row, counts, config)}",
        reply_markup=build_user_card_keyboard(
            target_id, bool(user_row.get("is_unlimited"))
        ),
    )


@admin_router.callback_query(F.data.startswith("adm:toggle:"), StateFilter("*"))
async def handle_admin_toggle_callback(
    callback: CallbackQuery,
    config: BotConfig,
) -> None:
    """Переключает статус безлимита пользователя одной кнопкой из карточки или списка."""
    uid = callback.from_user.id if callback.from_user else None
    if not check_admin_access(uid, config) or not callback.message or not callback.data:
        await callback.answer("Нет доступа", show_alert=True)
        return

    parts = callback.data.split(":")
    if len(parts) != TOGGLE_CALLBACK_PARTS or not parts[2].isdigit():
        await callback.answer("Некорректные параметры", show_alert=True)
        return

    target_id = int(parts[2])
    new_unlimited = parts[3] == "1"
    user_row = await set_user_unlimited(config.db_path, target_id, new_unlimited)
    counts = await fetch_user_job_counts(config.db_path, target_id)

    status_note = "Безлимит выдан" if new_unlimited else "Безлимит снят"
    await callback.answer(status_note)
    await callback.message.edit_text(
        format_user_card(user_row, counts, config),
        reply_markup=build_user_card_keyboard(target_id, new_unlimited),
    )


# =============================================================================
# СЕКЦИЯ 10. ЗАПУСК И ЖИЗНЕННЫЙ ЦИКЛ
# =============================================================================


def verify_ffmpeg_binaries() -> None:
    """Проверяет доступность обязательных системных утилит (ffmpeg, ffprobe, yt-dlp)."""
    missing = [
        binary for binary in ("ffmpeg", "ffprobe", "yt-dlp") if not shutil.which(binary)
    ]
    if missing:
        raise RuntimeError(
            f"Не найдены обязательные системные утилиты: {', '.join(missing)}"
        )


def create_bot_instance(config: BotConfig) -> Bot:
    """Создаёт экземпляр Bot с поддержкой опционального локального Bot API Server."""
    session = (
        AiohttpSession(api=TelegramAPIServer.from_base(config.telegram_api_base_url))
        if config.telegram_api_base_url
        else AiohttpSession()
    )
    return Bot(
        token=config.bot_token,
        session=session,
        default=DefaultBotProperties(parse_mode=ParseMode.HTML),
    )


def create_dispatcher(config: BotConfig) -> Dispatcher:
    """Собирает Dispatcher, подключает роутеры и общие зависимости."""
    dp = Dispatcher(storage=MemoryStorage())
    dp["config"] = config
    dp["stt_semaphore"] = asyncio.Semaphore(config.max_concurrent_stt)
    dp["render_semaphore"] = asyncio.Semaphore(config.max_concurrent_renders)
    dp["active_processes"] = {}

    # Роутер админ-панели регистрируется раньше пользовательского,
    # чтобы команды /admin и ввод в админке имели приоритет.
    dp.include_router(admin_router)
    dp.include_router(user_router)
    return dp


async def run_cleanup_scheduler(temp_dir: Path) -> None:
    """Фоновая задача периодической очистки устаревших временных директорий."""
    while True:
        await asyncio.sleep(CLEANUP_INTERVAL_SECONDS)
        removed = await asyncio.to_thread(purge_stale_dirs, temp_dir)
        if removed:
            logger.info("Очищено устаревших временных сессий: %d", removed)


async def run_bot() -> None:
    """Инициализирует инфраструктуру и запускает polling Telegram-бота."""
    config = load_config()
    configure_runtime_env(config.whisper_cpu_threads)
    verify_ffmpeg_binaries()

    ensure_directory(config.temp_dir)
    ensure_directory(config.models_dir)
    await init_database(config.db_path)

    removed_locks = clear_stale_hf_locks(config.models_dir)
    if removed_locks:
        logger.info("Удалено зависших HF lock-файлов при старте: %d", removed_locks)

    removed_at_start = purge_stale_dirs(config.temp_dir)
    if removed_at_start:
        logger.info("Удалено старых временных сессий при старте: %d", removed_at_start)

    if config.whisper_preload:
        await asyncio.to_thread(load_whisper_model, config)

    bot = create_bot_instance(config)
    dp = create_dispatcher(config)
    cleanup_task = asyncio.create_task(run_cleanup_scheduler(config.temp_dir))

    logger.info(
        "Бот запущен | модель=%s (%s/%s, beam=%d, threads=%d) | "
        "ffmpeg=%s (threads=%d, stall=%dс, max=%dс) | админов=%d | лимит=%d сек",
        config.whisper_model,
        config.whisper_device,
        config.whisper_compute_type,
        config.whisper_beam_size,
        config.whisper_cpu_threads,
        config.ffmpeg_preset,
        config.ffmpeg_threads,
        config.render_stall_timeout_sec,
        config.render_max_timeout_sec,
        len(config.admin_ids),
        config.max_free_duration_sec,
    )
    try:
        await dp.start_polling(bot, allowed_updates=dp.resolve_used_update_types())
    finally:
        cleanup_task.cancel()
        with suppress(asyncio.CancelledError):
            await cleanup_task
        active_map: dict[int, ActiveProcessEntry] = dp["active_processes"]
        for entry in list(active_map.values()):
            await terminate_process(entry.proc)
        await bot.session.close()


if __name__ == "__main__":
    if len(sys.argv) == STT_WORKER_CLI_ARGC and sys.argv[1] == STT_WORKER_CLI_FLAG:
        sys.exit(run_stt_worker_cli(Path(sys.argv[2])))
    asyncio.run(run_bot())
