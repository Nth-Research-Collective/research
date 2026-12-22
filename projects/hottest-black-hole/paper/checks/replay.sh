#!/bin/sh
# Compile the statement, the proof and the two controls with Lean 4.32.2.
set -eu
cd "$(dirname "$0")"
here=$(pwd)

expected=73da16fa9e340f526d1b601230a2bb2fd779f603e4eeb060798dc1ebf36b8f60
if command -v shasum >/dev/null 2>&1; then
  actual=$(shasum -a 256 Challenge.lean | cut -d ' ' -f 1)
else
  actual=$(sha256sum Challenge.lean | cut -d ' ' -f 1)
fi
[ "$actual" = "$expected" ] || { echo "Challenge.lean changed: $actual" >&2; exit 1; }

[ -d .lake/packages/mathlib ] || lake exe cache get
[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 905b95818eb32af7874a58b427f50c1711a5e96c ] ||
  { echo "wrong mathlib commit" >&2; exit 1; }

build=$(mktemp -d)
trap 'rm -r -- "$build"' EXIT
lake env lean --version
lake env lean -DwarningAsError=true --root="$here" -o "$build/Challenge.olean" "$here/Challenge.lean"
lake env lean -DwarningAsError=true --root="$here" -o "$build/Solution.olean" "$here/Solution.lean"
LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true --root="$here" "$here/Check.lean"
echo "PASS: Lean replay"
