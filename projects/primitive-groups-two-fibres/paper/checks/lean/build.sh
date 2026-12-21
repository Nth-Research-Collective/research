#!/usr/bin/env bash
set -euo pipefail

base=$(dirname "$0")
base=$(cd "$base" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
cd "$base/../candidate"
build="$PWD/.lake/two-fibres-proof"
mkdir -p "$build"

# Emit the unchanged candidate proof with universe-polymorphic type binders.
# Check the seed bytes before using them and never edit the seed in place.
python3 - "$build/TwoFibresCore.lean" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys

seed = Path("Primitive.lean").read_bytes()
if sha256(seed).hexdigest() != "a52017586bee68636f9138d16b122878afc0395e84605db2bb7eef7665053e5e":
    raise SystemExit("Unexpected candidate Primitive.lean")
text = seed.decode().replace("namespace TwoClasses\n", "namespace TwoClasses\nuniverse u\n", 1)
if text.count("Q : Type}") != 1 or text.count("Q : Type)") != 2:
    raise SystemExit("Unexpected candidate type binders")
text = text.replace("Q : Type}", "Q : Type u}").replace("Q : Type)", "Q : Type u)")
Path(sys.argv[1]).write_text(text, encoding="utf-8")
PY

export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean --version
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
# Challenge is compiled first, without any solution imports.
lake env lean -DwarningAsError=true --root="$base" -o "$build/Challenge.olean" "$base/Challenge.lean"
lake env lean -DwarningAsError=true --root="$build" -o "$build/TwoFibresCore.olean" "$build/TwoFibresCore.lean"
lake env lean -DwarningAsError=true --root="$base" -o "$build/Solution.olean" "$base/Solution.lean"
lake env lean -DwarningAsError=true --root="$base" "$base/Match.lean"
