#!/bin/bash
set -euo pipefail

# Run with --partial only during development. The default requires the answer.
case "${1:-}" in
  ''|--partial) ;;
  *) exit 2 ;;
esac
here=$(dirname -- "${BASH_SOURCE[0]}")
initiative=$(cd -- "$here/.." && pwd -P)
project=$(cd -- "$here" && pwd -P)
source_dir="$initiative/candidate/formal"
out=$(mktemp -d "${TMPDIR:-/tmp}/gk-lean.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
cd -- "$project"
lake="$HOME/.elan/bin/lake"

expected=6e66c4e510c96489637cbda9862bdd2d50b4a52c0ded3e50fa5ec252f45d4fb9
printf '%s  %s\n' "$expected" "$source_dir/Challenge.lean" | shasum -a 256 -c
expected_mathlib=905b95818eb32af7874a58b427f50c1711a5e96c
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$expected_mathlib"
printf 'Mathlib %s\n' "$expected_mathlib"
nice -n 10 "$lake" env lean --version

# The axiom check also checks imported proof dependencies, not just this scan.
if grep -rnE --include='*.lean' \
    '\b(sorry|native_decide|sorryAx)\b|^[[:space:]]*(private[[:space:]]+)?axiom\b|\bby[[:space:]]+admit\b|^[[:space:]]*admit[[:space:]]*$' \
    "$source_dir"; then
  exit 1
fi

export LEAN_PATH="$out"
modules=(Challenge Semidecision Reachable StationLocal DispatchLocal SenderLocal
         Computability HardnessSource CounterStock ReceiverLocal ReceiverFrame ControllerSpec SenderWindow
          SenderHandoff DetectorLocal DetectorGrid MainGrid DetectorRouting FirstReport FrameClosure
          ReceiverRepeat ReceiverFirst FirstDelivery SenderFirst SenderFirstEnd FirstFrame
          SenderLaterEnd LaterFrame RunTransition
          CircuitGadgets CircuitIR LowerCorrect ControllerCorrect CircuitNetwork CircuitRouting
          CircuitLayer CircuitAuxRouting PairLocalFrame NetworkFrame NetworkSim
          RegisterCompiler CompilePrimrec)
for module in "${modules[@]:1}"; do test -f "$source_dir/$module.lean"; done
build() {
  printf 'Lean %s\n' "$1"
  nice -n 10 "$lake" env lean -j1 -DwarningAsError=true --root="$source_dir" \
    -o "$out/$1.olean" "$source_dir/$1.lean"
}
for module in "${modules[@]}"; do build "$module"; done

if [[ ! -f "$source_dir/Solution.lean" ]]; then
  printf '%s\n' 'NOT CHECKED: #print axioms Solution.answer (no Solution.lean)'
  [[ "${1:-}" == --partial ]]
  exit
fi

build Solution
printf '%s\n' 'import Challenge' 'import Solution' \
  'example : Challenge.frozen := @Solution.answer' \
  '#print axioms Solution.answer' > "$out/CheckAnswer.lean"
result=$(nice -n 10 "$lake" env lean -j1 -DwarningAsError=true \
  --root="$out" "$out/CheckAnswer.lean") || { printf '%s\n' "$result"; exit 1; }
printf '%s\n' "$result"
if [[ "$result" != "'Solution.answer' does not depend on any axioms" ]]; then
  printf '%s\n' "$result" | python3 -c '
import re, sys
m = re.fullmatch(r"\x27Solution\.answer\x27 depends on axioms: \[([^\]]*)\]\s*", sys.stdin.read())
allowed = {"propext", "Classical.choice", "Quot.sound"}
sys.exit(0 if m and set(m[1].split(", ")) <= allowed else 1)
'
fi
