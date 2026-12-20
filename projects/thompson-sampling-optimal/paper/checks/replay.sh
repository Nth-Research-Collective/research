#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -I verify_thompson_linear.py
python3 -O -I verify_thompson_linear.py
