#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
for item in lift_checks count_checks planting limits ham_exact
do
  python3 -E -s "$item.py" > "$work/$item.txt"
  diff -u "reference/$item.txt" "$work/$item.txt"
  cat "$work/$item.txt"
done
printf '%s\n' 'PASS   All five reference outputs matched.'
