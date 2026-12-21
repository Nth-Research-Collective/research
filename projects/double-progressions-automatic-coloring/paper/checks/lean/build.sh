#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
lean="${ELAN_HOME:-$HOME/.elan}/bin/lean"
toolchain=+leanprover/lean4:v4.34.1
out=$(mktemp -d "${TMPDIR:-/tmp}/double-ap-lean.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out"
"$lean" "$toolchain" --version
cd "$here"
"$lean" "$toolchain" -j1 -o "$out/Challenge.olean" Challenge.lean
cd ../candidate
"$lean" "$toolchain" -s65536 -j1 -o "$out/DoubleAP.olean" DoubleAP.lean
cd "$here"
"$lean" "$toolchain" -j1 -o "$out/Solution.olean" Solution.lean
"$lean" "$toolchain" -j1 Audit.lean
