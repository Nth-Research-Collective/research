#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
run() { echo "### $*"; python3 -I -B -c 'import runpy,sys; sys.path.insert(0,"."); sys.argv=sys.argv[1:]; runpy.run_path(sys.argv[0], run_name="__main__")' "$@"; }
run check_exact.py
run check_folding.py
run check_torus.py hard
run check_torus.py grid
run check_torus.py soft
run crossing_exact.py
run canonical_projection_exact.py
run check_source.py
echo "ALL CHECKS PASSED"
