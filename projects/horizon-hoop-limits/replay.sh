#!/bin/sh
# Replays the quick runs. FULL=1 sh replay.sh also runs the two long runs.
# Plain python3 is used because the programs import intervals.py from their own folder.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
echo "== upper/intervals.py (about 1 s)"
(cd upper && python3 intervals.py)
echo "== upper/ray_bound.py: (C1), (C2), (C3) (about 25 s)"
(cd upper && python3 ray_bound.py)
echo "== upper/level_bound.py ends 1: (C4), third set (about 35 s)"
(cd upper && python3 level_bound.py ends 1)
echo "== lower/check_metric.py 4: (C5) (about 21 s)"
(cd lower && python3 check_metric.py 4)
if [ "${FULL:-0}" = 1 ]; then
  echo "== optional: upper/level_bound.py first 2: (C4), first set (about 3.5 min)"
  (cd upper && python3 level_bound.py first 2)
  echo "== optional: upper/level_bound.py second 4: (C4), second set (about 15 min)"
  (cd upper && python3 level_bound.py second 4)
  echo "REPLAY PASSED: all five programs proved their statements (C1) to (C5)."
else
  echo "REPLAY PASSED (quick runs). Not run: level_bound.py first 2 (about 3.5 min) and second 4 (about 15 min). Run FULL=1 sh replay.sh for them."
fi
