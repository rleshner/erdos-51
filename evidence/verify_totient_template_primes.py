"""Check the template-prime Euler bound and finite height thresholds."""

from fractions import Fraction
from math import isqrt, prod


def template_data(limit):
    """Return template primes through limit+1 and template counts through limit."""
    primes = bytearray([1]) * (limit + 2)
    primes[:2] = bytes(2)
    for p in range(2, isqrt(limit + 1) + 1):
        if primes[p]:
            primes[p * p::p] = bytes((limit + 1 - p * p) // p + 1)

    counts = {1 << j: 1 for j in range(limit.bit_length())}
    admitted = []
    for p in range(3, limit + 2, 2):
        if not primes[p] or p - 1 not in counts:
            continue
        admitted.append(p)
        power_cost = p * (p - 1)
        if power_cost > limit:
            continue
        earlier = list(counts.items())
        while power_cost <= limit:
            for a, ways in earlier:
                value = a * power_cost
                if value <= limit:
                    counts[value] = counts.get(value, 0) + ways
            power_cost *= p
    return admitted, counts, primes


def template_primes(limit):
    """Return the sorted members of the recursive set through limit."""
    if limit < 3:
        return []
    return template_data(limit - 1)[0]


def verify_product(admitted, counts, limit):
    finite_templates = prod(1 + Fraction(1, (p - 1) ** 2) for p in admitted)
    # For odd primes above our cutoff, use all integers and an integral tail.
    upper_templates = finite_templates / (1 - Fraction(1, limit - 1))
    nonempty = 2 * (upper_templates - 1)
    counted = sum(Fraction(ways, n) for n, ways in counts.items() if n & (n - 1))
    tail = nonempty - counted
    assert 0 < tail < Fraction(97, 100000)
    known = prod(Fraction(p, p - 1) for p in admitted if (p - 1) & (p - 2))
    # The Fermat product is at most 2.  exp(tail) <= 1/(1-tail).
    upper = 2 * known / (1 - tail)
    assert upper < Fraction(3211, 1000)
    assert 2 * upper * Fraction(249, 100) < 16
    print(f'template primes, counted predecessors: {len(admitted)}, {len(counts)}')
    print(f'upper bounds for log tail and entire product: {float(tail):.10f}, {float(upper):.10f}')


def verify_smooth_predecessors():
    limit = 10 ** 7
    admitted, _, primes = template_data(limit)
    extra = [p for p in range(3, 62, 2) if primes[p] and p not in admitted]
    assert extra == [11, 23, 29, 31, 47, 53, 59, 61]
    scale = 10 ** 20
    for added, expected in (([], Fraction(111, 10)), (extra, Fraction(394, 25))):
        labels = sorted(admitted + added)
        target_euler = Fraction(3211, 1000) * prod(Fraction(p, p - 1) for p in added)
        lower_weight = 0
        upper_product = scale
        count = 0

        def scan(odd, start):
            nonlocal lower_weight, upper_product, count
            n = 2 * odd
            while n <= limit:
                lower_weight += scale // n
                if primes[n + 1]:
                    count += 1
                    upper_product += (upper_product + n - 1) // n
                n *= 2
            for i in range(start, len(labels)):
                child = odd * labels[i]
                if 2 * child > limit:
                    break
                scan(child, i)

        scan(1, 0)
        tail = target_euler - Fraction(lower_weight, scale)
        assert 0 < tail < 1
        exp_tail = 1 + tail + tail * tail / (2 * (1 - tail / 3))
        bound = 2 * Fraction(upper_product, scale) * exp_tail
        assert bound < expected
        if not added:
            assert bound < Fraction(11046, 1000)
            extra_log = Fraction(3211, 9000)
            exp_extra = 1 + extra_log + extra_log ** 2 / (2 * (1 - extra_log / 3))
            assert bound * exp_extra < 16
        print(f'additional target labels {added}: {count} finite prime successors, '
              f'all-preimage bound {float(bound):.8f}')


def verify_support_frontiers(admitted, prime_table):
    scale = 10 ** 20
    budget = 1362
    excluded = set(admitted)
    rank_lo = rank_hi = scale
    rank_thresholds = {}
    eligible = []
    cost_one = 0
    bounds = [(2, 1), (249, 100)]
    for p in range(3, len(prime_table), 2):
        if not prime_table[p] or p in excluded:
            continue
        eligible.append(p)
        for num, den in bounds:
            if num in rank_thresholds:
                continue
            next_lo = rank_lo * p // (p - 1)
            if den * next_lo > num * scale:
                assert den * rank_hi <= num * scale
                rank_thresholds[num] = len(eligible)
        rank_lo = rank_lo * p // (p - 1)
        rank_hi = (rank_hi * p + p - 2) // (p - 1)
        cost_one += p % 4 == 3
        if cost_one == budget:
            break
    assert cost_one == budget and rank_thresholds == {2: 157, 249: 874}

    # Outward-rounded product intervals give rigorous extrema at each cost.
    lower = [scale] * (budget + 1)
    upper = lower.copy()
    for p in eligible:
        cost = ((p - 1) & -(p - 1)).bit_length() - 1
        for h in range(budget, cost - 1, -1):
            lower[h] = max(lower[h], lower[h - cost] * p // (p - 1))
            upper[h] = max(upper[h], (upper[h - cost] * p + p - 2) // (p - 1))
    for (num, den), first in zip(bounds, (226, 1362)):
        assert den * upper[first - 1] < num * scale < den * lower[first]
        print(f'ratio {num}/{den}: first rank {rank_thresholds[num]}, first height {first}; '
              f'neighboring support maxima {upper[first-1]/scale:.10f}, {lower[first]/scale:.10f}')
    print(f'prime cutoff for the height calculation: {eligible[-1]}')


if __name__ == '__main__':
    predecessor_limit = 10 ** 6
    admitted, counts, prime_table = template_data(predecessor_limit)
    assert len(admitted) == 411 and len(counts) == 1514
    assert 11 not in admitted and 43 in admitted and 157 in admitted
    verify_product(admitted, counts, predecessor_limit)
    verify_smooth_predecessors()
    verify_support_frontiers(admitted, prime_table)
