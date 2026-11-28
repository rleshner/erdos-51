"""Independent least-preimage branch-and-bound check for the factored targets.

Adapted from the project utilities least_preimage.py and verify_marker_gains.py.
The complete factorization of each positive target is supplied by the caller.
"""

from functools import lru_cache
from math import gcd, isqrt, prod


@lru_cache(None)
def trial_prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def prime_successor(d, factors):
    """Decide d+1, with prime divisors of d known. Failure to certify raises an error."""
    n = d + 1
    if n <= 2:
        return n == 2
    if n % 2 == 0:
        return False
    todo = {p for p in factors if d % p == 0}
    remaining = d
    for p in todo:
        if not trial_prime(p):
            raise ValueError("factor basis contains a composite")
        while remaining % p == 0:
            remaining //= p
    if remaining != 1:
        raise ValueError("factorization of the predecessor is incomplete")
    for v in range(2, min(n, 120)):
        if gcd(n, v) > 1 or pow(v, d, n) != 1:
            return False
        todo = {p for p in todo if gcd(pow(v, d // p, n) - 1, n) != 1}
        if not todo:
            return True
    raise ValueError(f"neither a prime nor a composite certificate obtained at {n}")


SMALL_PRIMES = frozenset(p for p in range(2, 100) if trial_prime(p))
SMALL_PRIME_PRODUCT = prod(SMALL_PRIMES)


def least_preimage(factors):
    """Return the least preimage for a factored positive target, or None."""
    if any(type(p) is not int or type(e) is not int or e < 1 or not trial_prime(p)
           for p, e in factors.items()):
        raise ValueError("expected prime bases and positive integer exponents")
    target = prod(p**e for p, e in factors.items())
    basis = tuple(sorted(factors, reverse=True))

    def possible_prime(p):
        return p in SMALL_PRIMES or gcd(p, SMALL_PRIME_PRODUCT) == 1

    @lru_cache(None)
    def is_prime(p):
        if p < 100:
            return p in SMALL_PRIMES
        if not possible_prime(p):
            return False
        # A divisor of the original target supplies the complete factorization of p-1.
        try:
            return prime_successor(p - 1, basis)
        except ValueError:
            # The project limits its Lucas witness search. If it runs out,
            # use an exact, potentially slow fallback on the validated input.
            return trial_prime(p)

    @lru_cache(None)
    def factor_divisor(value):
        powers = []
        for p in basis:
            if value == 1:
                break
            exponent = 0
            while value % p == 0:
                value //= p
                exponent += 1
            if exponent:
                powers.append((p, exponent))
        return tuple(powers)

    @lru_cache(None)
    def divisors_of(value):
        divisors = [1]
        for p, exponent in factor_divisor(value):
            previous = list(divisors)
            power = 1
            for _ in range(exponent):
                power *= p
                divisors.extend(d * power for d in previous)
        return divisors

    @lru_cache(None)
    def minimum(a, cap, bound):
        """Least preimage below bound whose prime factors are at most cap."""
        if a == 1:
            return 1 if bound > 1 else None
        if a % 2 or cap < 2 or bound <= a + 1:
            return None
        if cap == a + 1 and is_prime(a + 1):
            return a + 1

        powers = factor_divisor(a)
        largest, exponent = powers[0]
        if largest > cap:
            return None
        # Handle all pure prime powers first. If e >= 2, p is in the
        # target basis and e-1 is its exact valuation in a. Largest p wins.
        best = None
        for p, h in powers:
            if p <= cap and (p - 1) * p**h == a:
                candidate = p**(h + 1)
                if candidate < bound:
                    best = bound = candidate
                break
        # Any other minimum has at least two prime powers of even totient:
        # an isolated 2 can be deleted from twice an odd preimage.
        if a % 4:
            return best

        if cap == a + 1 and exponent == 1 and a % (largest - 1):
            # The unique copy of largest must come from q-1. Here q>largest,
            # so q cannot divide a and cannot occur twice. The residual is
            # largest-free, which also excludes q from its entire fiber.
            for residual in divisors_of(a // (2 * largest)):
                q = a // residual + 1
                if (residual > 1 and residual % 2) or not possible_prime(q):
                    continue
                tail = minimum(residual, residual + 1, (bound + q - 1) // q)
                if tail is not None and is_prime(q):
                    best = bound = q * tail
            return best

        # Split n=q^e*m at its largest prime, with phi(m)>1. Put w=a/(q-1).
        # Then q^e*phi(m)=a+w and m>=phi(m)+1, so n>=a+w+q^e.
        # Both w and q-1 must be even. Visit the best lower bounds first.
        branches = []
        for divisor in divisors_of(a // 4):
            w = 2 * divisor
            q = a // w + 1
            if largest <= q <= cap and a + w + q < bound and possible_prime(q):
                branches.append((a + w + q, w, q))
        for lower, w, q in sorted(branches):
            if lower >= bound:
                break
            if not is_prime(q):
                continue
            power = q
            residual = w
            while True:
                if a + w + power >= bound:
                    break
                tail = minimum(residual, min(q - 1, residual + 1), (bound + power - 1) // power)
                if tail is not None:
                    best = bound = power * tail
                if residual % q:
                    break
                residual //= q
                power *= q
        return best

    # Odd primes in n each consume a factor of two in phi(n). With k distinct
    # primes the ratio n/phi(n) is at most the telescoping product (k+1)/1.
    bound = (2 + factors.get(2, 0)) * target + 1
    try:
        return minimum(target, target + 1, bound)
    finally:
        minimum.cache_clear()
        divisors_of.cache_clear()
        factor_divisor.cache_clear()
        is_prime.cache_clear()
