#!/bin/sh
# Clean rebuild of every module with a provenance header.
# Usage: sh record_build.sh LOGFILE
set -u
here=$(cd "$(dirname "$0")" && pwd)
# The Lake project is this folder. Inside the lab repository, the shared project is used.
project=${LEAN_PROJECT:-"$here"}
[ -n "${LEAN_PROJECT:-}" ] || [ -d "$here/.lake" ] || [ ! -d "$here/../../../formal/lean_project" ] || project="$here/../../../formal/lean_project"
log=$1
export PATH="$HOME/.elan/bin:$PATH"
out=$(mktemp -d "${TMPDIR:-/tmp}/bec-lean.XXXXXX")
mods=$(cat "$here/MODULES")
{
  echo "command: LEAN_OUT=<empty directory> CLEAN=1 sh lean/build.sh"
  echo "started: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  (cd "$project" && lean --version)
  echo "mathlib commit: $(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)"
  echo "sha256 of the Lake project files and of every source:"
  (cd "$project" && shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json)
  (cd "$here" && shasum -a 256 MODULES build.sh $(for m in $mods; do echo "$m.lean"; done))
  echo "forbidden constructs (sorry, admit, native_decide, axiom, unsafe, implemented_by, extern, csimp, macro, elab, notation):"
  (cd "$here" && grep -nwE 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|csimp|macro|macro_rules|elab|syntax|notation|run_cmd|set_option' $(for m in $mods; do echo "$m.lean"; done)) || echo "none found"
  echo "build output:"
  LEAN_OUT="$out" CLEAN=1 sh "$here/build.sh"
  code=$?
  echo "exit code: $code"
  echo "modules built: $(ls "$out"/*.olean | wc -l | tr -d ' ') of $(echo $mods | wc -w | tr -d ' ')"
  echo "finished: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
} > "$log" 2>&1
rm -rf "$out"
exit "$code"
