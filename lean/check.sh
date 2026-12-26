#!/bin/sh
set -e
cd "$(dirname "$0")"
if [ -n "$PYTHON" ]; then
  exec "$PYTHON" -B scripts/verify.py "$@"
elif command -v python3.12 >/dev/null 2>&1; then
  exec python3.12 -B scripts/verify.py "$@"
else
  exec python3 -B scripts/verify.py "$@"
fi
