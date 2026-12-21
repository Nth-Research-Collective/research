#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -E -s -B generate_code.py | python3 -E -s -B verify_code.py .
