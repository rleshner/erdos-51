"""Block replacements and the exact minimum dynamic program, from record_marker_gap.py."""

from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod


BASE_PRIMES = (3, 5, 17, 47, 347, 1187, 1367, 5387)
BASE_N = 36_352_453_051_260_285
BASE_A = 17_776_474_638_307_328
REFERENCE_NUMERATOR = 316_529_106_053_289_771_704_124_156_440_865
REFERENCE_DENOMINATOR = 154_783_809_649_342_591_634_564_440_506_368
SMALL_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)

def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@lru_cache(maxsize=1024)
def factor_small(n):
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors[n] = 1
    return factors


def divisors(factors):
    return sorted(prod(terms) for terms in product(
        *([r**j for j in range(e + 1)] for r, e in factors.items())
    ))


def successor_is_prime(d, basis):
    """Lucas order certificate for d+1 using known primes dividing d.

    Composite answers have a proper divisor or a failed Fermat congruence.
    Once each prime r|d passes the order check, every prime divisor of d+1
    is 1 modulo d. An inconclusive search raises an error.
    """
    n = d + 1
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    for r in SMALL_PRIMES:
        if n % r == 0:
            return n == r
    remaining = d
    pending = []
    for r in basis:
        if remaining % r == 0:
            pending.append(r)
            while remaining % r == 0:
                remaining //= r
    require(remaining == 1, f"incomplete predecessor factorization for {n}")
    for b in range(2, min(500, n)):
        if pow(b, d, n) != 1:
            return False
        pending = [r for r in pending if gcd(pow(b, d // r, n) - 1, n) != 1]
        if not pending:
            return True
    raise ArithmeticError(f"no conclusive certificate for {n}")


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes((limit - d*d) // d + 1)
    return (p for p in range(2, limit + 1) if sieve[p])


def base_blocks():
    blocks = []
    for size in range(1, len(BASE_PRIMES) + 1):
        for ss in combinations(BASE_PRIMES, size):
            k = prod(ss)
            c = prod(q - 1 for q in ss)
            basis = tuple(sorted(set().union(*(factor_small(q - 1) for q in ss))))
            blocks.append((k, c, basis))
    return blocks


def target_factors(p):
    factors = factor_small(p - 1).copy()
    for r, e in BASE_A_FACTORS.items():
        factors[r] = factors.get(r, 0) + e
    return factors


def least_preimage(factors):
    """Prime-power dynamic program with the numerical minimum at each totient divisor."""
    a = prod(r**e for r, e in factors.items())
    best = {1: 1}
    for d in divisors(factors):
        if not successor_is_prime(d, factors):
            continue
        q = d + 1
        options = []
        u, v = q, d
        while a % v == 0:
            options.append((u, v))
            u *= q
            v *= q
        updated = best.copy()
        for value, m in best.items():
            for u, v in options:
                new_value = value * v
                if a % new_value == 0:
                    new_m = m * u
                    updated[new_value] = min(updated.get(new_value, new_m), new_m)
        best = updated
    return best[a]


BASE_A_FACTORS = {}
for prime in BASE_PRIMES:
    for divisor_prime, exponent in factor_small(prime - 1).items():
        BASE_A_FACTORS[divisor_prime] = BASE_A_FACTORS.get(divisor_prime, 0) + exponent
