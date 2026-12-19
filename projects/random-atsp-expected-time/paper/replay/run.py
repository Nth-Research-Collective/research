"""Compare the output of every check with the supplied references, offline."""

from difflib import unified_diff
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
GROUPS = {
    'prices': 5, 'stages': 7, 'assignment': 9, 'mean': 5,
    'tworound': 3, 'repair': 1, 'verify': 1, 'treecheck': 1, 'auditcheck': 1,
    'shared': 1, 'prescribed': 1,
}


def programs(folder):
    if folder.name == 'tworound':
        # Preserve the order of the concatenated reference output.
        return ['check_solver.py', 'check_anchored.py', 'check_reverse.py']
    return sorted(p.name for p in folder.glob('check*.py'))


def validate_files():
    indexed = set()
    for line in (ROOT / 'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines():
        digest, name = line.split('  ', 1)
        source = ROOT / name
        if not source.is_file() or sha256(source.read_bytes()).hexdigest() != digest:
            raise SystemExit(f'Checksum mismatch: {name}')
        indexed.add(name)
    required = {'run.py', 'tworound/atsp.py', 'repair/atsp.py'}
    for group, count in GROUPS.items():
        scripts = programs(ROOT / group)
        if len(scripts) != count:
            raise SystemExit(f'{group}: expected {count} programs, got {len(scripts)}')
        required.update(f'{group}/{name}' for name in scripts + ['expected.txt'])
    if required != indexed:
        raise SystemExit(f'Unexpected manifest entries or omissions: {sorted(indexed ^ required)}')


def run(group):
    folder = ROOT / group
    observed = []
    for name in programs(folder):
        observed.append(subprocess.check_output(
            [sys.executable, '-E', '-s', '-B', name], cwd=folder, encoding='utf-8'
        ))
    reference = (folder / 'expected.txt').read_text(encoding='utf-8')
    output = ''.join(observed)
    if output != reference:
        delta = unified_diff(reference.splitlines(True), output.splitlines(True),
                             f'{group}/expected.txt', f'{group}/observed')
        sys.stderr.writelines(delta)
        raise SystemExit(f'Output mismatch: {group}')
    print(f'PASS {group}: {len(observed)}', flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 1:
        raise SystemExit('Usage: python3 run.py')
    validate_files()
    for group in GROUPS:
        run(group)
    print(f'PASS all {sum(GROUPS.values())} checks matched {len(GROUPS)} references')
