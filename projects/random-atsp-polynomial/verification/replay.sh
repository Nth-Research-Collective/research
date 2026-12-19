#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec python3 -E -s -B - <<'PY'
"""Run every check in its own program directory and compare saved outputs."""
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys

suites = (
    ("tworound", ("check_solver.py", "check_anchored.py", "check_reverse.py")),
    ("repair", ("check_solver.py",)),
    ("verify", ("check.py",)),
    ("treecheck", ("check_tree.py",)),
    ("auditcheck", ("check_overlap.py",)),
)
for directory, scripts in suites:
    print(f"== {directory} ==", flush=True)
    folder = Path(directory)
    expected = (folder / "expected.txt").read_text(encoding="utf-8")
    actual = ""
    for script in scripts:
        result = subprocess.run(
            [sys.executable, "-E", "-s", "-B", script],
            cwd=folder, stdout=subprocess.PIPE, text=True, encoding="utf-8"
        )
        print(result.stdout, end="", flush=True)
        if result.returncode:
            sys.exit(f"FAILED {folder / script} (exit {result.returncode})")
        actual += result.stdout
    if actual != expected:
        print("".join(unified_diff(
            expected.splitlines(keepends=True), actual.splitlines(keepends=True),
            fromfile=str(folder / "expected.txt"), tofile=directory + " replay"
        )), file=sys.stderr)
        sys.exit(f"FAILED output mismatch in {directory}")
print("PASS  all seven check programs matched the reference outputs")
PY
