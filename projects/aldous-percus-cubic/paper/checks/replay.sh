#!/bin/sh
set -eu

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export PYTHONHASHSEED=0
python3 -I -c 'import sys; assert sys.version_info >= (3,10) and __debug__'

TMP=$(mktemp)
trap 'rm -f "$TMP"' EXIT

for name in constants assignment_checks tree_checks path_checks limit_checks two_stage_checks continuous_dual partial_map second_best_check concentration_checks cycle_witness verify_rounding certify table; do
    echo "[$name]"
    python3 -I "$name.py" > "$TMP"
    cat "$TMP"
    diff -u "reference/$name.txt" "$TMP"
done

echo "All fourteen verification scripts passed."
