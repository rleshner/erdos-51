"""Exhaust the squarefree extensions n*p*r, for two distinct fresh primes p<r.

Stage 1 records the exceptions to two single-block inherited witnesses.
Run from this directory with Python 3.8+ and record_marker_gap.py.
"""
import argparse
import json
from itertools import combinations
from math import gcd, prod
from pathlib import Path
from record_marker_gap import (BASE_PRIMES, BASE_N, BASE_A, BASE_A_FACTORS,
    REFERENCE_NUMERATOR as U, REFERENCE_DENOMINATOR as V, base_blocks,
    divisors, factor_small, least_preimage, primes_through, require,
    successor_is_prime, target_factors)

HERE = Path(__file__).parent
OLD = set(BASE_PRIMES)
BLOCKS = base_blocks()
require(len({c for _,c,_ in BLOCKS}) == len(BLOCKS), 'old subset totients overlap')
TRIAL = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)


def limit_from_trivial():
    low, high = 1, 10**9
    def possible(x):
        return BASE_N*x*x*V > BASE_A*(x-1)**2*U
    require(possible(low) and not possible(high), "incomplete bisection bracket")
    while low+1 < high:
        middle = (low+high)//2
        if possible(middle):
            low = middle
        else:
            high = middle
    return low


def prime_d(d, basis):
    q = d+1
    for t in TRIAL:
        if q % t == 0:
            return q == t
    if pow(2, d, q) != 1:
        return False
    return successor_is_prime(d, basis)


def robust_direct(p, other_floor, basis=None, stop=2, strict=False):
    """A pair of Q's among the outputs rules out every fresh other >= other_floor.

    Each witness m=(n/k)*Q has phi(m)=a*(p-1). Its prime factors outside
    the base consist of at most Q, so only the single collision Q can matter.
    """
    count = 0
    for k, c, old_basis in BLOCKS:
        d = c*(p-1)
        Q = d+1
        m = (BASE_N//k)*Q
        left = m*other_floor*V
        right = BASE_A*(p-1)*(other_floor-1)*U
        if left > right or (strict and left == right):
            continue
        if Q <= BASE_PRIMES[-1] and (BASE_N//k)%Q == 0:
            continue
        for t in TRIAL:
            if Q % t == 0:
                passes = Q == t
                break
        else:
            passes = pow(2,d,Q) == 1
        if not passes:
            continue
        if basis is None:
            basis = tuple(factor_small(p-1))
        if not successor_is_prime(d, (*old_basis, *basis)):
            continue
        yield Q
        count += 1
        if count == stop:
            break


def stage1():
    require(prod(BASE_PRIMES)==BASE_N and prod(q-1 for q in BASE_PRIMES)==BASE_A,
            "incorrect eight-prime base")
    require(all(factor_small(q)=={q:1} for q in BASE_PRIMES), "nonprime base factor")
    limit = limit_from_trivial()
    # If the smaller prime is 2, then phi(2*n*r)=a*(r-1). For r>limit,
    # the one-factor bound is strictly smaller than the squared bound.
    require(BASE_N*(limit+1)**2*V <= BASE_A*limit**2*U, 'cutoff is too small')
    counts = [0,0,0]
    special = []
    covered = 0
    for p in primes_through(limit):
        if p in OLD:
            continue
        if p == 2:
            # This totient equals phi(n*r). All such single extensions are
            # checked here as well: r>limit uses n*r, every r<=limit with
            # a robust witness has m/(a*(r-1))<U/V, and the zero-witness
            # minima in the refinement are independently required to be <U/V.
            continue
        qs = list(robust_direct(p,p))
        counts[len(qs)] += 1
        if len(qs) < 2:
            special.append([p, qs])
        covered += 1
        if covered % 200000 == 0:
            print(f"smaller primes {covered:,} through {p:,}, residual {len(special)}", flush=True)
    doc = dict(limit=limit, counts=counts, special=special)
    (HERE/'double_squarefree_stage1.json').write_text(json.dumps(doc,indent=1)+'\n')
    print(limit, counts, len(special), flush=True)


if __name__ == '__main__':
    stage1()
