#!/usr/bin/env python3
"""Run both finite checks under the current Python interpreter."""

from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    for name in ("check_control.py", "check_cells.py"):
        subprocess.run([sys.executable, "-I", "-B", str(root / name)], check=True)
    print("PASS all finite checks")


if __name__ == "__main__":
    main()
