#!/usr/bin/env python3
"""Run all stdlib replay verifiers for the lossless priority-network paper."""

from pathlib import Path
import subprocess
import sys

SCRIPTS = (
    "check_counter_pair.py",
    "check_compiled_network.py",
    "check_fifo_extension.py",
)


def main():
    here = Path(__file__).resolve().parent
    for name in SCRIPTS:
        subprocess.run([sys.executable, "-I", "-B", str(here / name)], check=True)
    print("ALL REPLAY CHECKS PASSED")


if __name__ == "__main__":
    main()
