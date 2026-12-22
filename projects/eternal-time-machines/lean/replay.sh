#!/usr/bin/env bash
# Usage: LEAN_PROJECT=<Lake project with the toolchain and mathlib commit in STATEMENTS.md> bash replay.sh
# Inside the research repository LEAN_PROJECT defaults to formal/lean_project. The files are found next to this script.
set -euo pipefail
camp=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$camp" rev-parse --show-toplevel 2>/dev/null || true)
project="${LEAN_PROJECT:-$root/formal/lean_project}"
[ -d "$project" ] || { echo "Set LEAN_PROJECT to a Lake project with mathlib (see STATEMENTS.md)." >&2; exit 2; }
lake="${LAKE:-$HOME/.elan/bin/lake}"
cd "$project"
export LEAN_PATH="$camp${LEAN_PATH:+:$LEAN_PATH}"
lean_one() { nice -n 10 "$lake" env lean -j1 -DwarningAsError=true "--root=$camp" "$@"; }
lean_one -o "$camp/Challenge.olean" "$camp/Challenge.lean"
lean_one -o "$camp/Solution.olean" "$camp/Solution.lean"
lean_one "$camp/Verify.lean"
