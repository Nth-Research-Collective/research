"""Build or run the exact finite checks for the FCFS delay proof."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent
CHECKS = {
    "check_tails.py": (
        "candidate/check_tails.py",
        "378af78a8c336aadb7e4a4dd7a8879b100fc9afcc9dba6fed845f0ef24bc18db",
    ),
    "verify_foundations.py": (
        "controls/verify_foundations.py",
        "f9a2aeaaafb97b832e7e7f1b04ef626d68e1e71e4ff6069c6c0bbfbb6a22ed81",
    ),
}


def checked_bytes(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"Checksum mismatch: {path.name}")
    return data


def build(output):
    files = {
        name: checked_bytes(HERE.parent / local, digest)
        for name, (local, digest) in CHECKS.items()
    }
    for name in ("README.md", "verify.py"):
        files[name] = (HERE / name).read_bytes()

    with ZipFile(output, "x") as archive:
        for name, data in sorted(files.items()):
            archive.writestr(ZipInfo(name), data)
    print(f"SHA-256 {sha256(output.read_bytes()).hexdigest()}  {output.name}")


def replay():
    for name, (_, digest) in CHECKS.items():
        checked_bytes(HERE / name, digest)

    for name in CHECKS:
        subprocess.run([sys.executable, "-I", "-B", str(HERE / name)], check=True, cwd=HERE)
    print("PASS: all finite controls. The paper contains the analytic proof.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, metavar="ZIP", help="build from the research worktree")
    args = parser.parse_args()
    try:
        if args.build is None:
            replay()
        else:
            build(args.build)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
