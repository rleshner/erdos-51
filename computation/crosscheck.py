"""Check the archived or freshly generated exceptional minima in this directory."""

import json
from pathlib import Path

from double_squarefree_refine import BASE_A, U, V, factor_small, merged, require, target_factors
from least_preimage import least_preimage
from record_marker_gap import least_preimage as minimum_dp


def main():
    root = Path(__file__).resolve().parent
    singles = json.loads((root / 'double_squarefree_refined.json').read_text())['zeros']
    pairs = json.loads((root / 'double_squarefree_windows.json').read_text())['exact']
    require(len(singles) == 77 and len(pairs) == 37, 'unexpected exception counts')
    for row in singles:
        require(least_preimage(target_factors(row['p'])) == row['m'], 'single minimum mismatch')
    for row in pairs:
        factors = merged(target_factors(row['p']), factor_small(row['r'] - 1))
        require(least_preimage(factors) == row['m'], 'pair minimum mismatch')
    p, r = 12_658_967, 687_830_867
    factors = merged(target_factors(p), factor_small(r - 1))
    require(BASE_A * (p - 1) * (r - 1) == V, 'incorrect endpoint target')
    require(least_preimage(factors) == minimum_dp(factors) == U, 'endpoint minimum mismatch')
    print(f'Confirmed all {len(singles)} single minima, {len(pairs)} pair minima and the endpoint.')


if __name__ == '__main__':
    main()
