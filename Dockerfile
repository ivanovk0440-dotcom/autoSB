FROM python:3.12-slim-trixie

ENV PYTHONUNBUFFERED=1 \
    PYTHONDONTWRITEBYTECODE=1 \
    PIP_NO_CACHE_DIR=1 \
    DEBIAN_FRONTEND=noninteractive

# Устанавливаем FFmpeg (с libass), fontconfig и фиксированный набор шрифтов
# с полной поддержкой кириллицы, чтобы субтитры рендерились идентично везде.
RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    ffmpeg \
    fontconfig \
    fonts-dejavu-core \
    fonts-inter \
    fonts-jetbrains-mono \
    fonts-montserrat \
    fonts-noto-core \
    fonts-roboto \
    && fc-cache -fv \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /app

COPY requirements.txt ./
RUN pip install --no-cache-dir -r requirements.txt

COPY bot.py ./

RUN useradd --create-home --shell /bin/bash botuser \
    && mkdir -p /app/data /app/tmp /app/models \
    && chown -R botuser:botuser /app

USER botuser

CMD ["python", "bot.py"]
