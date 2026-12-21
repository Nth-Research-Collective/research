#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT INT TERM
export PYTHONDONTWRITEBYTECODE=1
unzip -q "$here/two-way-ambiguity-replay.zip" -d "$tmp"
cd "$tmp"
python3 -I -B replay/verify.py
