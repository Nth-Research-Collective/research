#!/usr/bin/env python3
"""Build the bounded candidate flight in scratch without editing its input."""

from hashlib import sha256
from pathlib import Path
from subprocess import run
from shutil import copy2
from tempfile import TemporaryDirectory
import argparse
import sys

cli=argparse.ArgumentParser()
cli.add_argument('archive',type=Path)
cli.add_argument('--nodes',type=Path)
cli.add_argument('--check-chord',action='store_true')
args=cli.parse_args()
source = args.archive / 'ellipsoid.cpp'
raw = source.read_bytes()
assert sha256(raw).hexdigest() == '26f7e6c7959955d7e161d7c2f63d11facc4415754f031cb5bc5a1fbe6c24e276'
text=raw.decode()
# The Taylor defect proof uses 16*dt^2 < rad^3. Retain that test.
# Only change the geometric floors and upper binary length test.
for before,after in (('assert(z>0.3);','assert(z>0.28);'),('u+e1<1.43','u+e1<1.5'),('rad>.301','rad>.281')):
    assert text.count(before)==1
    text=text.replace(before,after)
wrapper = Path(__file__).resolve().with_name('round5_case3_flight.cpp')
with TemporaryDirectory(prefix='gk-case3-') as t:
    p=Path(t)
    (p/'ellipsoid_case3_base.cpp').write_text(text)
    (p/'flight.cpp').write_bytes(wrapper.read_bytes())
    run(['g++','-std=c++17','-O3','-fno-fast-math','-ffp-contract=off','-frounding-math',
         'flight.cpp','-o','flight'],cwd=p,check=True)
    run(['./flight'],cwd=p,check=True)
    if args.check_chord:
        run([sys.executable,'-B',str(wrapper.with_name('check_round5_case3_chord.py')),
             str(p/'case3_nodes.txt'),str(args.archive.resolve())],cwd=p,check=True)
    if args.nodes:
        target = args.nodes.resolve()
        assert not target.exists()
        copy2(p/'case3_nodes.txt',target)
