# Proofs and arithmetic for Erdős problem 51

For a positive attained totient $a$, let $L(a)$ be its least preimage and $R(a)=L(a)/a$. These notes give the written arguments behind the upper-bound and first-crossing results in the accompanying report. The analytic estimates use the published sieve and prime-distribution theorems cited in the proofs.

## The global reduction

| Read in order | What the proof gives |
| --- | --- |
| [From all totients to first-height witnesses](ResidualTransfer.md) | Reduction to the missing-predecessor weight $H$ of one least preimage. A common bound $H\le h$ gives $R(a)\le 2K_{\mathcal Q}K_0 e^{2h}$ for every attained $a$, with $K_{\mathcal Q}<3.211$. |
| [Removing blocks of prime powers](BlockPeeling.md) | Leastness and first height survive eligible deletions. A two-linear-form sieve bounds the total Euler-product loss, independently of the length of the descent. |
| [A conditional bound from shifted primes](ConditionalShiftedPrimeSupply.md) | At each fixed height, a normalized count equals $1/40$ times a reciprocal sum over heavy parent targets. A finite liminf at unboundedly many heights for one common threshold would give a global bound. |
| [Reciprocal sums at first crossings](FirstCrossingReciprocalSum.md) | At almost every threshold the first crossings have finite reciprocal mass across all heights. Descendants of an already-heavy parent can still have divergent reciprocal mass. |

## Bounds on specified families

| Family | Result |
| --- | --- |
| [At most seven or eight distinct odd prime divisors of the target](SevenOddCapSix.md) | $R(a)\le323323/55296$ for seven or fewer, and $R(a)\le676039/110592$ for eight or fewer. All target exponents are unrestricted. |
| [Squarefree odd part of the target](SquarefreeLeastCap.md) | $L(a)<11.932a$. A related sieve bounds every preimage by $44a$. The note also gives explicit bounds when specified odd primes repeat. |
| [An infinite three-prime family](VaryingTriple.md) | Two preimages for every positive exponent parameter congruent to 3 modulo 4. |
| [All primorial exponents between two and a fixed integer](PrimorialReplacement.md) | Uniform limsup at most $5$ for $R(\varphi(\prod_{p\le y}p^{e_p}))$. The construction replaces many small bases while preserving the exact totient. |
| [Growing primorial exponents](LogarithmicPrimorialPowers.md) | The same limsup bound for $2\le e_p\le g(y)$ whenever $g(y)=o(\log y)$. The logarithmic-scale result records its prime ceiling and dependence on the desired constant. |

## Replaying the numerical steps

Run these commands from this directory with Python 3.10 or later. Each program includes its finite search and uses the standard library. The proof notes justify the reductions and the estimates outside the searched ranges.

```sh
python3 verify_totient_template_primes.py
python3 verify_seven_odd_cap_six.py
python3 verify_squarefree_least_cap.py
```

The first program recovers 411 admitted primes and a product below $3.210773337$. The second checks 6,094 seven-label cases and 43,524 eight-label cases. The third certifies the savings used in the squarefree bound on a rational grid. The [two stopping examples](FirstCrossingReciprocalSum.md#a-smaller-set-where-the-pointwise-bound-is-still-needed) include a separate replay using the report's complete fiber enumerator.
