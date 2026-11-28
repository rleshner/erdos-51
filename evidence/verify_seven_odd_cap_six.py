"""Verify the finite inequalities in SevenOddCapSix.md using exact arithmetic."""
from collections import Counter
from fractions import Fraction
from math import isqrt, prod

CUTOFF = 100_000
SCALE = 1 << 60
BASE = (3, 5, 7, 11, 13, 17, 19)


def euler_product(labels):
    return prod((Fraction(p, p - 1) for p in labels), start=Fraction(1))


LIMIT = euler_product(BASE)
EIGHT_SCREEN = Fraction(2999, 1000)
REGULAR_EIGHT_BOUND = Fraction(147407, 49152)


def two_height(x):
    return (x & -x).bit_length() - 1


def odd_part(x):
    return x >> two_height(x)


def supported(x, primes):
    for p in primes:
        while x % p == 0:
            x //= p
    return x == 1


def prime_table(top):
    table = bytearray([1]) * (top + 1)
    table[0:2] = b'\0\0'
    for p in range(2, isqrt(top) + 1):
        if table[p]:
            count = (top - p*p) // p + 1
            table[p*p::p] = bytes(count)
    return table


def predecessor_list(labels, prime):
    odds = [(1, 0)]
    for i, p in enumerate(labels):
        new = []
        for u, mask in odds:
            v = u * p
            while 2 * v <= CUTOFF:
                new.append((v, mask | (1 << i)))
                v *= p
        odds.extend(new)
    entries = []
    for u, mask in odds:
        d = 2 * u
        k = 1
        while d <= CUTOFF:
            candidate = prime[d+1] and d+1 not in labels
            entries.append((d, mask, k, candidate))
            d *= 2
            k += 1
    return entries


def affordable_groups(labels, retained_mask, retained):
    donors = prod(p for p in retained if supported(odd_part(p-1), retained))
    groups = []
    for mask in range(1 << len(labels)):
        if mask & retained_mask:
            continue
        group = [p for i, p in enumerate(labels) if mask & (1 << i)]
        if donors % prod(odd_part(p-1) for p in group) == 0:
            groups.append((mask, sum(two_height(p-1) for p in group)))
    # Any single affordable group gives an upper bound. Only the maximal ones
    # are needed for the numerical certificate.
    return [(mask, h) for mask, h in groups
            if not any(mask != other and mask & other == mask for other, _ in groups)]


def charge(value, pred):
    # Upper rounding for multiplication by (pred + 1) / pred.
    return value + (value + pred - 1) // pred


def prefix_bound(labels, prime, record_threshold):
    entries = predecessor_list(labels, prime)
    full = euler_product(labels)
    maximum = Fraction(1)
    feasible_count = 0
    high = {}
    for retained_mask in range(1 << len(labels)):
        retained = tuple(p for i, p in enumerate(labels) if retained_mask & (1 << i))
        if not all(supported(odd_part(p-1), labels) for p in retained):
            continue
        feasible_count += 1
        base = euler_product(retained)
        relevant = [(d, mask & ~retained_mask, k, is_prime)
                    for d, mask, k, is_prime in entries if mask & ~retained_mask]
        # Subtract all candidate weights to the cutoff, including composites.
        # Beyond the cutoff all remaining candidates count, with no budget.
        body = sum(SCALE // d for d, _, _, _ in relevant)
        tail = full - base - Fraction(body, SCALE)
        if not 0 <= tail < 1:
            raise ArithmeticError("tail outside the geometric bound")
        best_upper = None
        for group, height in affordable_groups(labels, retained_mask, retained):
            unbudgeted = SCALE
            dp = [SCALE] * (height + 1)
            for d, required, k, is_prime in relevant:
                if not is_prime:
                    continue
                if required & ~group:
                    unbudgeted = charge(unbudgeted, d)
                else:
                    for j in range(height, k-1, -1):
                        dp[j] = max(dp[j], charge(dp[j-k], d))
            upper = base * Fraction(unbudgeted * dp[height], SCALE**2) / (1 - tail)
            best_upper = upper if best_upper is None else min(upper, best_upper)
        if best_upper >= record_threshold:
            missing = tuple(p for p in labels if p not in retained)
            high[missing] = best_upper
        maximum = max(maximum, best_upper)
    return maximum, feasible_count, high


def exp_upper(x):
    # For 0 <= x < 3 each Taylor term starting at degree two is at most
    # x/3 times its predecessor from the following term onward.
    if not 0 <= x < 3:
        raise ValueError("argument outside the Taylor bound")
    return 1 + x + x*x / (2 * (1 - x/3))


def verify_prefixes(slots, limit, prime):
    counts = Counter()
    retained_cases = 0
    biggest = 0
    equality = []
    exceptional = {}

    def visit(labels):
        nonlocal retained_cases, biggest
        bound, cases, high = prefix_bound(labels, prime, limit)
        counts[len(labels)] += 1
        retained_cases += cases
        if bound > limit or (slots == 8 and bound == limit):
            if slots != 8 or len(labels) != 8 or not high:
                raise ArithmeticError(f"prefix bound failed on {labels}: {bound}")
            exceptional[labels] = high
            return
        if bound == limit:
            equality.append(labels)
        if len(labels) == slots:
            return
        r = labels[-1] + 1 if labels else 3
        while r <= CUTOFF:
            if prime[r]:
                biggest = max(biggest, r)
                remaining = slots - len(labels)
                delta = euler_product(labels) * (Fraction(r, r - 1)**remaining - 1)
                if delta < 3 and bound * exp_upper(delta) < limit:
                    return
                visit((*labels, r))
            r += 1
        raise ArithmeticError("tail not certified before end of known primes")

    visit(())
    print(f"Prefix counts for {slots} labels:", [counts[i] for i in range(slots+1)])
    print("Feasible retained-base cases:", retained_cases)
    print("Largest next prime tested:", biggest)
    if equality:
        print("Finite prefix bound equals", limit, "at", equality)
    return exceptional


def verify():
    prime = prime_table(CUTOFF + 1)
    verify_prefixes(7, LIMIT, prime)
    if LIMIT * exp_upper(LIMIT / 125) >= 3:
        raise ArithmeticError("tail factor 126/125 failed")
    print("Global rational bound for seven odd labels:", 2 * LIMIT)
    print("Bound with tail Euler product at most 126/125 is strictly below six.")
    exceptions = verify_prefixes(8, EIGHT_SCREEN, prime)
    # One regular tuple exceeds 2.999. Its sole surviving upper estimate is
    # its full-support Euler product, strictly below three.
    last_regular = (3, 5, 7, 11, 13, 17, 23, 29)
    if exceptions.pop(last_regular, None) != {(): REGULAR_EIGHT_BOUND}:
        raise ArithmeticError("the near-threshold regular tuple did not match")
    if euler_product(last_regular) != REGULAR_EIGHT_BOUND or EIGHT_SCREEN >= REGULAR_EIGHT_BOUND:
        raise ArithmeticError("regular eight-label upper bound mismatch")
    heaviest = euler_product((*BASE, 23))
    if REGULAR_EIGHT_BOUND * exp_upper(heaviest / 10_000) >= 3:
        raise ArithmeticError("regular eight-label tail factor 10001/10000 failed")
    print("Regular eight-label prefix bound:", REGULAR_EIGHT_BOUND)
    print("Regular prefix with tail Euler product at most 10001/10000 stays below six.")
    expected = {(*BASE, 23): {(), (19,), (23,)},
                (*BASE, 29): {()},
                (*BASE, 31): {()},
                (*BASE, 37): {(), (37,)}}
    if {labels: set(high) for labels, high in exceptions.items()} != expected:
        raise ArithmeticError(f"unexpected eight-label exceptions: {exceptions}")
    for labels, cases in exceptions.items():
        for missing, upper in cases.items():
            if not missing:
                if upper != euler_product(labels):
                    raise ArithmeticError("full-support ratio mismatch")
                continue
            r, = missing
            # For r=19 or 37 the written proof can donate 9 unless a replacement
            # with 31 has already brought the ratio strictly below 3.
            if r in (19, 37) and Fraction(31, 45) * upper >= 3:
                raise ArithmeticError("31 replacement does not bring the ratio below three")
            saturated_bound = euler_product(p for p in labels if p != r) * prod(
                Fraction(2*r*j+1, 2*r*j) for j in range(1, two_height(r-1)+1))
            if saturated_bound >= 3:
                raise ArithmeticError("single missing prime was not ruled out")
    print("Four eight-label exceptions, with last prime:", [labels[-1] for labels in exceptions])
    print("First-height minima at least three in the exceptions require the full support.")


if __name__ == "__main__":
    verify()
