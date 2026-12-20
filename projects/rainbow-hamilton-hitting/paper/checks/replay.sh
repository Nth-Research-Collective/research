#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
for item in core reverse local join partial stopping paths residual stress_tests adaptive_and_k4
do
  python3 -I "$item.py" > "$work/$item.txt"
  diff -u "reference/$item.txt" "$work/$item.txt"
  cat "$work/$item.txt"
done
printf '%s\n' 'PASS   All ten reference outputs matched.'
