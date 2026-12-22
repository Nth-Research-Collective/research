#!/bin/sh
# Compile the modules in dependency order, one at a time.
# Usage: sh build.sh [module ...]   (default: every module in MODULES)
# A module is skipped when its .olean and log are newer than its source and
# than the .olean of each local import. Set CLEAN=1 to rebuild everything.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
# The Lake project is this folder. Inside the lab repository, the shared project is used.
project=${LEAN_PROJECT:-"$here"}
[ -n "${LEAN_PROJECT:-}" ] || [ -d "$here/.lake" ] || [ ! -d "$here/../../../formal/lean_project" ] || project="$here/../../../formal/lean_project"
out=${LEAN_OUT:-"$here/.olean"}
mkdir -p "$out"
export PATH="$HOME/.elan/bin:$PATH"
mods=${*:-$(cat "$here/MODULES")}
lp=$(cd "$project" && nice -n 10 lake env printenv LEAN_PATH)
# Compile with relative file names, so that logs carry no local paths.
cd "$here"
for m in $mods; do
  stale=${CLEAN:-0}
  [ -f "$out/$m.olean" ] && [ "$out/$m.olean" -nt "$here/$m.lean" ] || stale=1
  for d in $(sed -n 's/^import \([A-Za-z0-9]*\)$/\1/p' "$here/$m.lean"); do
    [ -f "$here/$d.lean" ] || continue
    [ "$out/$m.olean" -nt "$out/$d.olean" ] || stale=1
  done
  [ "$stale" = 0 ] && { echo "== $m (unchanged)"; continue; }
  echo "== $m"
  rm -f "$out/$m.olean"
  LEAN_PATH="$out:$lp" nice -n 10 lean -j1 --root=. -o "$out/$m.olean" "$m.lean" > "$out/$m.log" 2>&1 \
    || { cat "$out/$m.log"; echo "FAILED $m"; exit 1; }
  cat "$out/$m.log"
done
