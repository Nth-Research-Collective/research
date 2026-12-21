#!/usr/bin/env python3
"""Rebuild the frozen graph balancing theorem with the pinned Lean toolchain."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

SOURCE = Path(__file__).resolve().parent / "lean"
TOOLCHAIN = "leanprover/lean4:v4.34.1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
FROZEN = "5d098d8ee67c83c31de943ee902874889c50925d0ba5949cc85ee74523c677bf"
AXIOMS = "[propext, Classical.choice, Quot.sound]"
FORBIDDEN = re.compile(
    r"\b(sorry|admit|native_decide|unsafe|axiom)\b|@\[\s*(implemented_by|extern|csimp)\b"
)


def capture(command, **options):
    return subprocess.check_output(command, text=True, **options).strip()


def verify(project):
    if hashlib.sha256((SOURCE / "Challenge.lean").read_bytes()).hexdigest() != FROZEN:
        raise ValueError("Challenge.lean does not match the frozen statement")
    if (SOURCE / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("lean-toolchain does not match the pin")
    config = tomllib.loads((SOURCE / "lakefile.toml").read_text())
    modules = config["defaultTargets"]
    if modules[:2] != ["Challenge", "ScopeCheck"] or modules[-2:] != ["Solution", "FinalCheck"]:
        raise ValueError("Replay must check the reference before the solution")
    for module in modules:
        if FORBIDDEN.search((SOURCE / f"{module}.lean").read_text()):
            raise ValueError(f"Forbidden proof method or override in {module}.lean")

    mathlib = project / ".lake" / "packages" / "mathlib"
    if not mathlib.is_dir():
        raise ValueError("Install the pinned Mathlib first. See the setup commands in README.md.")
    rev = capture(["git", "-C", str(mathlib), "rev-parse", "HEAD"])
    if rev != MATHLIB:
        raise ValueError(f"Expected Mathlib {MATHLIB}, found {rev}")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    env = {key: value for key, value in os.environ.items() if key not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
    cmd = [lake, f"+{TOOLCHAIN}", "env"]
    lean = capture(cmd + ["which", "lean"], cwd=project, env=env)
    dependencies = capture(cmd + ["printenv", "LEAN_PATH"], cwd=project, env=env)
    version = capture([lean, "--version"], cwd=project, env=env)
    if "version 4.34.1," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    print(version, flush=True)

    with tempfile.TemporaryDirectory(prefix="graph-balancing-") as out:
        env["LEAN_PATH"] = os.pathsep.join((out, dependencies))
        for module in modules:
            result = subprocess.run(
                [lean, "-j1", f"--root={SOURCE}", "-o", str(Path(out) / f"{module}.olean"),
                 str(SOURCE / f"{module}.lean")],
                cwd=project, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(result.stdout, end="", flush=True)
            if result.returncode or "sorryAx" in result.stdout:
                raise ValueError(f"Lean rejected {module}.lean")
            if module == "Solution":
                for name in ("Solution.round_correct", "Solution.answer"):
                    if f"'{name}' depends on axioms: {AXIOMS}" not in result.stdout.splitlines():
                        raise ValueError(f"Unexpected or absent axiom report for {name}")
    print("PASS: Solution.answer inhabits Challenge.frozen.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-project", type=Path, default=SOURCE,
                        help="optional Lake project with the same pinned Mathlib cache")
    args = parser.parse_args()
    try:
        verify(args.mathlib_project.resolve())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
