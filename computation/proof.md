# Exact maximum for two added primes

Let n be the product of 3, 5, 17, 47, 347, 1187, 1367 and 5387, and let a=φ(n)=17,776,474,638,307,328. For every pair of distinct primes p,r not dividing n, write D=a(p−1)(r−1). Then

    min{x : φ(x)=D}/D ≤ 316529106053289771704124156440865 / 154783809649342591634564440506368.

Up to interchanging the two primes, equality occurs exactly at p=12,658,967 and r=687,830,867. This establishes an exact maximum on all squarefree two-prime extensions of this specific n. The finite exclusion test is computational, with exact integer and prime checks. Equality at the displayed pair has a separate Lean certificate in the accompanying `Erdos51Progress.lean`.

## Reduction to a finite search

Write T=U/V for the displayed ratio and assume p<r. Since p/(p−1) decreases, npr itself rules out a strict improvement when (n/a)(p/(p−1))²≤T. Integer bisection bounds the smaller prime by 24,860,398. If p=2 then D=a(r−1), handled by the single-extension comparisons. For r above the displayed cutoff, (n/a)r/(r−1) is strictly smaller than the squared bound at r, which is at most T. For r at or below it, every robust witness for r alone has ratio at most T(r−1)/r<T, and the other eligible odd r have explicitly checked minima below T. For p>24,860,398 with p<r, the analogous strict step is r/(r−1)<p/(p−1).

For an odd smaller prime p, remove a nonempty old block of product k, totient c. If Q=1+c(p−1) is prime and coprime to n/k, m=(n/k)Q has totient a(p−1). Accept the witness when

    m p V ≤ a(p−1)² U.

For a second prime r≥p, multiplication by r then works unless r=Q, since r is fresh. Two distinct such Q's eliminate all r for that p with strict inequality, since r>p. The program checks all 255 old-block totients are distinct. Among 1,557,768 possible odd first primes, 1,557,106 admit two witnesses, 585 admit one, and 77 admit none.

For each of the 77 compute the full least preimage m of d=a(p−1) by dynamic programming on prime powers. The run checks mV<dU in each case. Whenever r does not divide m, the witness mr rules out strict improvement unless

    r ≤ floor((Ud−1)/(Ud−Vm)).

Equality in the inherited bound for r not dividing m can occur only if r=Ud/(Ud−Vm). Among all 77 exact rows, this quotient is an integer greater than p only at the stated maximizing pair. The finitely many prime divisors of m above this cutoff and the 585 single-witness collisions are all checked. Of the resulting 704 explicit pair checks, 691 have a reverse block acting on r, and the other 13 collapse blocks of p and r together. The only nonempty first-prime intervals from the inequality are below.

| Smaller prime p | Inclusive upper bound for r |
| --- | --- |
| 12,658,967 | 687,830,866 |
| 15,088,127 | 70,561,894 |
| 15,318,767 | 65,920,323 |
| 24,312,767 | 25,433,267 |

## Certifying the remaining intervals

For these p and r a prime Q=1+c(r−1) for any nonempty old block suffices. Indeed Q>r>p and may replace both r and that block in npr while retaining p. For any old prime h in the block, c/k≤(h−1)/h and c≥h−1. The bound p−h>p/(r−1) gives ((h−1)/h)(1+1/(c(r−1)))p/(p−1)<1. It follows that the replacement preimage has ratio below n/a.

For r≤24,860,398 the existing first-prime scan already identifies every failure of this test in the intervals. From 24,860,399 to 687,830,866, an Eratosthenes sieve enumerates 34,097,262 primes. The native program certifies suitable Q using Lucas's full-factorization order criterion. The certified divisors of Q−1 come from the old block and exact sieving of r−1. Modular exponentiation uses 64-bit Montgomery reduction and 128-bit exact products, with Q<2⁶¹. Uncertified cases are retained. The first pass leaves 484,476 primes. A second pass with more Lucas bases leaves 16,517 for the Python check.

The Python check certifies 12,763 additional reverse replacements across both ranges. For the 3,803 remaining second primes there are 4,239 eligible ordered pairs. In 4,202 cases a prime 1+c(p−1)(r−1) replaces both new primes and an old block, possibly empty. The other 37 have exact inverse-totient minima strictly below T. The explicit two-prime witnesses in all passes are checked with strict integer comparisons, and the reverse-block sieve gives a strict bound below n/a as above. The 77 single-prime minima and 37 pair minima are also cross-checked using the included independent `least_preimage.py` implementation. The minimum at the known endpoint is checked independently too.
