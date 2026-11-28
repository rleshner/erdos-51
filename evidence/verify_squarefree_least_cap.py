"""Certify the finite coefficient savings and exponential bounds in SquarefreeLeastCap.md."""

from fractions import Fraction
from math import gcd, isqrt, prod


def coefficient_savings(limit=10**7, scale=10**14):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p) // p + 1)
    wheel = prod(p for p in range(3, 98, 2) if prime[p])
    unrestricted = 0
    exceptional = 0
    sparse = 0
    for r in range(3, limit + 1, 2):
        if not prime[r]:
            continue
        coefficient = 2
        while coefficient < 2*r:
            candidate = coefficient*r + 1
            if gcd(wheel, candidate) == 1 or (candidate <= 97 and prime[candidate]):
                break
            coefficient *= 2
        # A composite odd part with least nonexceptional prime r can intervene
        # once the cofactor is >= r, or >= 7 if it has an exceptional divisor.
        bound = min(coefficient, 2*r)
        unrestricted += scale * (bound - 2) // (2*r*bound)
        sparse_bound = min(bound, 42)
        sparse += scale * (sparse_bound - 2) // (2*r*sparse_bound)
        bound = min(bound, 14)
        exceptional += scale * (bound - 2) // (2*r*bound)
    return tuple(Fraction(n, scale) for n in (unrestricted, exceptional, sparse))


def exp_upper(x, terms=20):
    """Taylor polynomial through degree terms and an upper geometric tail."""
    term = total = Fraction(1)
    for k in range(1, terms + 1):
        term *= x/k
        total += term
    ratio = x/(terms + 2)
    assert 0 <= ratio < 1
    return total + term*x/(terms + 1)/(1 - ratio)


def verify():
    # Primes used in the exact first-height substitutions (including overlaps).
    for p in (7, 11, 19, 23, 101, 127, 137, 251, 271, 2971):
        assert all(p % t for t in range(2, isqrt(p) + 1))
    ordinary, exceptional, sparse = coefficient_savings()
    assert ordinary > Fraction(60387, 100000)
    assert exceptional > Fraction(56278, 100000)
    # For P <= 6/5 and primes >= 7, W <= P^(5/4) < 1.256.
    assert Fraction(6, 5)**5 < Fraction(1256, 1000)**4
    base_log = Fraction(2386, 1000)
    squarefree = Fraction(512, 255) * exp_upper(base_log - Fraction(60387, 100000))
    repeated = Fraction(32, 15) * exp_upper(
        base_log - Fraction(56278, 100000) + Fraction(2, 15) + Fraction(256, 5000))
    assert squarefree < Fraction(11932, 1000)
    assert repeated < Fraction(159, 10)
    # If the repeated primes outside 3,5 have product <= 21/20,
    # each is >= 21. Unlike the previous case, labels 3 and 5 can repeat.
    assert sparse > Fraction(59, 100)
    assert Fraction(21, 20)**5 < Fraction(1063, 1000)**4
    sparse_log = base_log - Fraction(59, 100) + Fraction(1, 30) + Fraction(63, 5000)
    absent = Fraction(512, 255) * exp_upper(sparse_log + Fraction(1, 12) + Fraction(1, 18)
                                               + Fraction(1, 40) + Fraction(1, 70))
    present = Fraction(256, 85) * exp_upper(
        sparse_log - Fraction(1, 6) - Fraction(1, 10)
        + Fraction(1, 40) + Fraction(1, 70) + Fraction(1, 100))
    assert max(absent, present) < Fraction(153, 10)
    print(f"Third saving on the 10^-14 grid: {sparse * 10**14}.")
    print("Ratio < 15.3 for valuations at 3 and 5 at most 3 and remaining "
          "repeated-prime product <= 21/20.")
    print(f"Integer saving certificates on the 10^-14 grid: "
          f"{ordinary * 10**14} and {exceptional * 10**14}.")
    print("Least-preimage ratio < 11.932 for squarefree odd parts, and < 15.9 "
          "under the repeated-prime product bound 6/5.")


if __name__ == "__main__":
    verify()
