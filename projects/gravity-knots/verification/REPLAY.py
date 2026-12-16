#!/usr/bin/env python3
"""Check package hashes, then run every finite certificate in fresh scratch."""
from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path, PurePosixPath
from tempfile import TemporaryDirectory
from urllib.request import urlopen
from zipfile import ZipFile
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ZENODO_URL = 'https://zenodo.org/records/25309037/files/gravity-knots-certificates-v1.zip?download=1'
ZENODO_SHA256 = '7328585491bbf2ce0ffdfac6300501367bb6607bbc5aeae0a82357b1bb1c10d8'
ZENODO_SIZE = 1031916
INPUT_MEMBER = 'inputs/Major-Theorem-Checks.zip'
INPUT_SHA256 = '00f7064c2537d81ec66a39917a1dc26c7092a8ac8a88b8bde71c68d3560b8aa4'


def check_manifest():
    expected = {}
    for line in (ROOT / 'SHA256SUMS').read_text().splitlines():
        h, name = line.split('  ', 1)
        if name in expected or PurePosixPath(name).is_absolute() or '..' in PurePosixPath(name).parts:
            raise ValueError('Invalid manifest path')
        expected[name] = h
    actual = {str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file()}
    if actual != set(expected) | {'SHA256SUMS'}:
        raise ValueError('Package file list differs from manifest')
    for name, wanted in expected.items():
        if sha256((ROOT / name).read_bytes()).hexdigest() != wanted:
            raise ValueError('Hash mismatch: ' + name)
    print('PASS package hashes', flush=True)



def read_published_input(archive_path):
    if archive_path is None:
        try:
            with urlopen(ZENODO_URL, timeout=30) as response:
                archive = response.read(ZENODO_SIZE + 1)
        except OSError as error:
            raise RuntimeError(
                'Zenodo download failed. Download the published ZIP in a browser and pass its path to REPLAY.sh.'
            ) from error
    else:
        with archive_path.open('rb') as source:
            archive = source.read(ZENODO_SIZE + 1)
    if sha256(archive).hexdigest() != ZENODO_SHA256:
        raise ValueError('Hash mismatch: gravity-knots-certificates-v1.zip')
    with ZipFile(BytesIO(archive)) as published:
        inner = published.read(INPUT_MEMBER)
    if sha256(inner).hexdigest() != INPUT_SHA256:
        raise ValueError('Hash mismatch: ' + INPUT_MEMBER)
    print('PASS published archive and input hashes', flush=True)
    return inner


def run(*args, cwd):
    print('RUN', ' '.join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), cwd=cwd, check=True)


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('archive', nargs='?', type=Path, help='path to a downloaded Zenodo ZIP')
    args = parser.parse_args()
    import sympy, mpmath
    if sympy.__version__ != '1.14.0' or mpmath.__version__ != '1.3.0':
        raise RuntimeError('Dependency versions differ')
    check_manifest()
    inner = read_published_input(args.archive)
    with TemporaryDirectory(prefix='scattering-replay-') as t:
        work = Path(t)
        with ZipFile(BytesIO(inner)) as z:
            for info in z.infolist():
                p = PurePosixPath(info.filename)
                if p.is_absolute() or '..' in p.parts:
                    raise ValueError('Unsafe ZIP path')
            z.extractall(work)
        r5 = work / 'Major-Theorem-Checks'
        scripts = work / 'checks'
        shutil.copytree(ROOT / 'checks', scripts)
        py = sys.executable
        run(py, '-B', r5 / 'replay.py', cwd=work)
        run(py, '-B', scripts / 'check_round5_knot_flux.py', r5, cwd=work)
        run(py, '-B', scripts / 'check_round5_exact_knot_type.py', r5, cwd=work)
        run(py, '-B', scripts / 'replay_round5_case3_flight.py', r5, '--check-chord', cwd=work)
        for name in ('check_round5_radial_flux_excision.py', 'check_concentration_primitive.py', 'check_period_knot_controls.py'):
            run(py, '-B', scripts / name, cwd=work)
        r3 = work / 'round3'
        shutil.copytree(ROOT / 'round3', r3)
        result = subprocess.run([py, '-B', 'checks.py'], cwd=r3, check=True, stdout=subprocess.PIPE, text=True)
        got = result.stdout.splitlines()
        expected = (r3 / 'checks.out').read_text().splitlines()
        if not got or got[1:] != expected[1:]:
            raise RuntimeError('Round 3 checks transcript differs')
        print('PASS Round 3 arithmetic transcript, except version header', flush=True)
    print('PASS all packaged certificate replays', flush=True)


if __name__ == '__main__':
    main()
