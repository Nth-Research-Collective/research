#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
project=${1:-$here/../../../formal/lean_project}
project=$(cd -- "$project" && pwd)
expected_mathlib=905b95818eb32af7874a58b427f50c1711a5e96c
expected_challenge=3c3221de06afb9e580ea33c7018fc077ec45fd8e2f255234a173748a8c2dc297

if [[ $(git -C "$project/.lake/packages/mathlib" rev-parse HEAD) != "$expected_mathlib" ]]; then
  printf '%s\n' 'Unexpected Mathlib commit.' >&2
  exit 1
fi
if [[ $(shasum -a 256 "$here/Challenge.lean" | cut -d' ' -f1) != "$expected_challenge" ]]; then
  printf '%s\n' 'Unexpected frozen statement hash.' >&2
  exit 1
fi

out=$(mktemp -d "${TMPDIR:-/tmp}/cold-cauchy-lean.XXXXXXXX")
printf 'Fresh output directory: %s\n' "$out"
export LEAN_SRC="$here" LEAN_OUT="$out"
lake -d "$project" env bash -eu -c '
  export LEAN_PATH="$LEAN_OUT:$LEAN_PATH"
  version=$(lean --version)
  printf "%s\n" "$version"
  [[ "$version" == *"version 4.32.2,"* ]]
  lean -j1 --root="$LEAN_SRC" -o "$LEAN_OUT/Challenge.olean" "$LEAN_SRC/Challenge.lean"
  shasum -a 256 "$LEAN_SRC/Challenge.lean" "$LEAN_OUT/Challenge.olean"
  lean -j1 --root="$LEAN_SRC" -o "$LEAN_OUT/Solution.olean" "$LEAN_SRC/Solution.lean"
  lean -j1 --root="$LEAN_SRC" -o "$LEAN_OUT/Control.olean" "$LEAN_SRC/Control.lean"
  lean -j1 --root="$LEAN_SRC" "$LEAN_SRC/Check.lean"
  shasum -a 256 "$LEAN_SRC/Solution.lean" "$LEAN_SRC/Control.lean" "$LEAN_SRC/Check.lean"
'
