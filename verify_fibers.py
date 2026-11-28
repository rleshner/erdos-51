"""Reproduce the three least-preimage examples in the Erdős 51 report.

Run `python3 verify_fibers.py` with Python 3.8 or later (standard library).
Every odd prime q in a preimage of a satisfies q - 1 | a. Given the prime
factorization of a, we can certify all eligible q and enumerate all choices
of their exponents. The largest-prime recursion below obtains each odd
preimage once. The power of 2 is then handled separately.
"""

from functools import lru_cache
from math import gcd, isqrt, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def prime_successor(d, factors):
    """Certify q=d+1. Here `factors` contains all prime divisors of d."""
    q = d + 1
    if q == 2:
        return True
    if q % 2 == 0:
        return False
    needed = {p for p in factors if d % p == 0}
    for b in range(2, min(q, 256)):
        if pow(b, d, q) != 1:
            return False
        for p in tuple(needed):
            g = gcd(pow(b, d // p, q) - 1, q)
            if 1 < g < q:
                return False
            if g == 1:
                needed.remove(p)
        # Lucas's criterion: every prime divisor of q is 1 modulo d.
        if not needed:
            return True
    raise ArithmeticError(f"Primality undecided for {q}; increase the base limit")


def inverse_fiber(factors):
    check(all(e >= 1 and trial_prime(p) for p, e in factors.items()),
          "Invalid input factorization")
    target = prod(p**e for p, e in factors.items())
    divisors = [1]
    for p, e in factors.items():
        divisors = [d * p**j for d in divisors for j in range(e + 1)]
    primes = sorted(d + 1 for d in divisors if d % 2 == 0 and prime_successor(d, factors))

    @lru_cache(None)
    def odd_preimages(a, stop):
        if a == 1:
            return (1,)
        result = []
        for i in range(stop):
            q = primes[i]
            if q - 1 > a:
                break
            if a % (q - 1):
                continue
            remaining = a // (q - 1)
            power = q
            while True:
                result.extend(power * n for n in odd_preimages(remaining, i))
                if remaining % q:
                    break
                remaining //= q
                power *= q
        return tuple(result)

    odd = odd_preimages(target, len(primes))
    result = list(odd) + [2 * n for n in odd]
    for j in range(1, factors.get(2, 0) + 1):
        result.extend(2**(j + 1) * n for n in odd_preimages(target // 2**j, len(primes)))
    return sorted(result)


def main():
    base = [255, 256, 272, 320, 340, 384, 408, 480, 510]
    check(inverse_fiber({2: 7}) == base, "Unexpected fiber at 128")
    factors = {2: 12, 23: 1, 173: 1, 593: 1, 683: 1, 2693: 1}
    multiplier = 142558639416707
    targets = (17776474638307328, 225031788046194762702848, 154783809649342591634564440506368)
    minima = (36352453051260285, 460184503544953256225595, 316529106053289771704124156440865)
    for i, marker in enumerate((None, 6329483, 343915433)):
        if marker is not None:
            factors[2] += 1
            factors[marker] = 1
            multiplier *= 2 * marker + 1
        target = prod(p**e for p, e in factors.items())
        check(target == targets[i], "Wrong target factorization")
        fiber = inverse_fiber(factors)
        check(fiber == [multiplier * n for n in base], f"Unexpected fiber at {target}")
        check(fiber[0] == minima[i], f"Unexpected minimum at {target}")
        print(f"F({target}) = {multiplier} * F(128); minimum {fiber[0]}")
    print(f"F(128) = {base}")

    # One member of the infinite three-prime family in the report, at t = 3.
    p = 10156607
    n = 47 * 167 * p**4
    check(inverse_fiber({2: 3, 23: 1, 47: 1, 83: 1, 167: 1, 647: 1, p: 3}) == [n, 2 * n],
          "Three-prime example failed")
    print(f"At t = 3 the three-prime family has exactly the preimages {n} and {2 * n}.")


if __name__ == "__main__":
    main()
