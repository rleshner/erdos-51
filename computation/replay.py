"""Rebuild the full two-fresh-prime certificate in a temporary directory."""

from hashlib import sha256
import json
from pathlib import Path
from shutil import copy2
from subprocess import run
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
SOURCES = (
    'record_marker_gap.py', 'double_squarefree_search.py', 'double_squarefree_refine.py',
    'double_squarefree_seconds.cpp', 'double_squarefree_windows.py', 'least_preimage.py',
    'crosscheck.py',
)
SURVIVORS = (
    ('pass1.txt', '28f684e7da8cf09bce3ba10ec960b7f25180a86d6630047b7c5ad1fbbfe0b5b4'),
    ('pass2.txt', '5b1c37f588a9ec8ddb8000c3732fc66aaf71ef5eda6db556dd1ce12960cc2491'),
)


def read_json(path):
    return json.loads(path.read_text())


def main():
    with TemporaryDirectory() as directory:
        work = Path(directory)
        for name in SOURCES:
            copy2(ROOT / name, work / name)

        def python(script, *args):
            run([sys.executable, '-B', script, *args], cwd=work, check=True)

        python('double_squarefree_search.py')
        python('double_squarefree_refine.py')
        stage = read_json(work / 'double_squarefree_stage1.json')
        refine = read_json(work / 'double_squarefree_refined.json')
        lo = stage['limit'] + 1
        hi = max(upper for _, upper in refine['windows'])

        binary = work / 'seconds'
        run(['c++', '-std=c++17', '-O3', 'double_squarefree_seconds.cpp', '-o', binary],
            cwd=work, check=True)
        previous = []
        for name, digest in SURVIVORS:
            path = work / name
            with path.open('wb') as output:
                run([binary, str(lo), str(hi), *previous], cwd=work, stdout=output, check=True)
            if sha256(path.read_bytes()).hexdigest() != digest:
                raise ArithmeticError(f'Unexpected survivor list in {name}')
            previous = [name]

        python('double_squarefree_windows.py', '--source', SURVIVORS[-1][0])
        result = read_json(work / 'double_squarefree_windows.json')
        if result['winners'] or len(result['exact']) != 37:
            raise ArithmeticError('Unexpected winners or exceptional pairs')
        python('crosscheck.py')
        for suffix in ('stage1', 'refined', 'windows'):
            name = f'double_squarefree_{suffix}.json'
            if read_json(work / name) != read_json(ROOT / name):
                raise ArithmeticError(f'Rebuilt records disagree with {name}')
    print('Confirmed the unique maximizing unordered pair {12658967, 687830867}.')


if __name__ == '__main__':
    main()
