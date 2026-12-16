#!/bin/sh
set -eu
exec uv run --no-project --python 3.12 --with sympy==1.14.0 --with mpmath==1.3.0 python -B "$(dirname "$0")/REPLAY.py" "$@"
