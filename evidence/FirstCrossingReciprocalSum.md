# A reciprocal-sum bound for first crossings at all heights

For an attained totient $a$, write $L(a)=\min\{n:\varphi(n)=a\}$, $R(a)=L(a)/a$, and $d=\operatorname{oddpart}(a)$. There is an unconditional upper bound for the part of the [prime-supply estimate](ConditionalShiftedPrimeSupply.md) where a target first exceeds a threshold. It works across all heights at once. A target staying above a threshold inherited from a smaller target is the remaining case.

## Deleting the prime that supplies the largest odd factor

For $d>1$ put $r=P^+(d)$, its largest prime, and $f(r)=\operatorname{oddpart}(r-1)$. Stop the descent at $a$ when
$$
                    r^2\mid d\quad\text{or}\quad f(r)\mid d/r.           \tag{1}
$$
Also stop at $d=1$. At every other attained $a$, every preimage $w$ has exactly one prime base $p$ with $r\mid p-1$. This base occurs once. Indeed $r$ itself cannot divide $w$, since $f(r)\nmid d/r$, $(f(r),r)=1$, and hence $r-1\nmid a$. The single copy of $r$ in $a$ must come from a predecessor. The resulting $p\ge 2r+1$ exceeds every prime divisor of $a$, so $p^2\nmid w$. Different members of the fiber can use different suppliers.

Take the supplier in $w=L(a)$, and define the parent $b=a/(p-1)$. Then
$$
                 L(a)=p L(b),\qquad R(a)=\frac p{p-1}R(b).              \tag{2}
$$
In fact $r\nmid b$, so $p$ divides no preimage of any divisor of $b$. A smaller preimage of $b$ could therefore replace $w/p$, contradicting leastness. If $a$ is at first height, every witness at a lower row for $b$ would lift in the same way to a lower row for $a$. If the entire fiber at $a$ avoids $\mathcal Q$, the same lifting proves full-fiber avoidance at $b$. Thus residual targets have residual parents. [First-height and fiber definitions](ResidualTransfer.md#missing-predecessor-weight)

Write $H_a=H(L(a))$ on residual targets, with $H(w)$ the sum of $\log(s/(s-1))$ over bases $s\mid w$ whose predecessor has an odd prime factor absent from $w$. The removed base $p$ contributes because $r$ is absent. No retained base has $p$ in its predecessor, since $p\nmid a$. Consequently
$$
           H_a-H_b=\log\frac p{p-1}\le\frac1{2r}.                      \tag{3}
$$
The same difference formula holds for $\log R$ on all attained targets by (2).

## A convergent sum independent of height

For this estimate only, give every stopping target in (1) the comparison value zero. On other targets use the parent's weight. Write $G_a=H_a$ on residual targets, $G_{\rm prev}(a)$ for that comparison value, and $\Delta_a=G_a-G_{\rm prev}(a)$. Set $G_1=0$. For every fixed $0\le\theta<1$,
$$
       \sum_{\substack{a\ {\rm residual}\\d>1}}
                 \frac{r^\theta}{d}\,\Delta_a <\infty .                \tag{4}
$$
The denominator is the **odd part** of the target. In particular (4) weights a target of height $k$ by $2^k/a$ even when the heights are unbounded.

To prove it put $M(r)=\prod_{\ell\le r,\ \ell\ {\rm prime}}(1-1/\ell)^{-1}$. This is the sum of $1/n$ over integers all of whose prime factors are at most $r$. A fixed power of $1+\log r$ bounds $M(r)$. An elementary proof uses $s=1+1/\log r$, so $1/\ell\le e/\ell^s$ for $\ell\le r$. Taking logarithms gives $M(r)\le\zeta(s)^6\le(1+\log r)^6$. For any preimage, its distinct predecessors are $r$-smooth and $\log(p/(p-1))\le1/(p-1)$. Thus $G_a\le M(r)$, also for $G_a=\log R(a)$, including the possible base 2.

There is at most one first-height target for each odd part $d$. At fixed $r$, the sum of $1/d$ over eligible odd parts is at most $M(r)/r$. For the two alternatives in (1), the bounds improve to $M(r)/r^2$ and $M(r)/(r f(r))$, since the indicated divisors must divide $d$. Equations (1) and (3) therefore bound the contribution to (4) at $r$ by
$$
       r^\theta\left(\frac{M(r)}{2r^2}
             +\frac{M(r)^2}{r^2}
             +\frac{M(r)^2}{r f(r)}\right).
$$
The first two terms are summable. For the last write $r=1+2^j m$ with $m=f(r)$ odd and $j\ge1$. Dropping primality bounds the sum by a constant times
$$
       \sum_{j\ge1}\sum_{m\ge1}
         \frac{(1+j+\log(2m))^{12}}{2^{(1-\theta)j}m^{2-\theta}},
$$
which converges. This proves (4). The stopping targets alone even have finite $\sum r^\theta/d$, by the same estimate without the weight $G_a$.

There is also a version for **all attained targets** with $G_a=\log R(a)$. Use $1/a$ in (4), since the sum over heights at a fixed $d$ costs at most $2/d$. This includes $d=1$ if we give those targets the comparison value zero and use $r=2$. In that case all predecessors are powers of two and the Euler weight is bounded by $\sum_{j\ge0}2^{-j}=2$.

## What this proves about the threshold

Call $a$ a crossing of $h\ge0$ when $G_{\rm prev}(a)\le h<G_a$. The interval of levels crossed has length $\Delta_a$. Integrating the crossing sum and interchanging nonnegative terms gives (4) exactly. Two consequences follow.

* For almost every fixed $h>0$, the sum of $1/d$ over **all residual crossings**, at all heights together, is finite. Every positive interval contains such a common threshold. This includes the first target above $h$ on every descent path when read from its stopping target outward.
* For **every** specified $h\ge0$ and $\eta>0$, the sum of $1/d$ over crossings with $G_a\ge h+\eta$ is at most the constant in (4) at $\theta=0$ divided by $\eta$. In particular their sum of $1/a$ at height $k$ is $O(2^{-k}/\eta)$, with an absolute implied constant. Both conclusions hold with the extra weight $r^\theta$ for any fixed $\theta<1$. The all-attained version gives the corresponding conclusions with $1/a$ for the actual log ratio. For example the sum of $1/a$ over targets that move from a comparison ratio at most 15 to a ratio above 16 is finite.

In fact the exceptional thresholds for the unweighted crossing sum have **Hausdorff dimension zero**. For every $\alpha>0$, the proof of (4) gives $\sum_a\Delta_a^\alpha/d<\infty$. The ordinary terms at $r$ cost $O_\alpha(M(r)/r^{1+\alpha})$, and the stopping terms only gain fixed powers of $1+\log r$. To see the dimension conclusion, group the threshold intervals by lengths $2^{-j-1}<\Delta_a\le2^{-j}$, with $j\ge1$. Every such interval hits at most three grid cells of length $2^{-j}$. The number of cells hit by intervals of combined reciprocal weight above $1/j^2$ is at most $3j^2\sum_a 1/d$ over this length group. A point with divergent crossing sum must lie in such cells infinitely often, since intervals longer than $1/2$ have finite total weight. For every $s>\alpha>0$ the total $s$-dimensional covering cost from groups $j\ge J$ is thus bounded by a constant times $\sum_{j\ge J}j^2 2^{-j(s-\alpha)}\sum_{a\ {\rm in\ group}\ j}\Delta_a^\alpha/d$, which tends to zero. Taking arbitrarily small $s$ proves the claim.

There is a pointwise control along each path as well. At ordinary steps the successive labels $r$ strictly decrease. Each removed $p$ uses its own $r\mid p-1$. The uniform assigned-divisor estimate consequently bounds the sum of all these log increments by an absolute constant $B$, regardless of path length. Its dyadic proof bounds the part from $r>Y$ by $O((1+\log\log Y)^3/\log Y)$ for $Y\ge3$. Thus a uniform bound for ratios at the stopping targets would give a universal bound, at a multiplicative cost of at most $e^B$. [Assigned-divisor estimate with $J=1$](BlockPeeling.md#a-uniform-estimate-for-assigned-prime-divisors)

## A smaller set where the pointwise bound is still needed

One can continue through many of the stops in (1) by inspecting the actual least preimage $w$. Put
$$
       J(r)=\left\lceil\exp\left(\frac{\log r}{(1+\log\log(3r))^2}\right)\right\rceil,
       \qquad S=\{p\mid w:p\ {\rm prime},\ r\mid p-1\}.
$$
Every member of $S$ exceeds $r$ and occurs only once. If $|S|\le J(r)$, delete $S$. Also delete the full power of $r$ if $r^2\mid w$. Write $u$ for what remains and $t=\varphi(u)$. Then $r\nmid t$. The deletion is valid whenever $r^2\nmid w$ or $r-1\nmid t$. Every deleted base in $S$ has $r$ in its predecessor, so it cannot occur in any preimage of any divisor of $t$. When $r$ itself was deleted, the last condition gives the same exclusion for $r$. The argument for (2) applies to the whole block. At least one base was deleted, since $r\mid a$ must come from $S$ or from a repeated $r$.

The total log Euler cost of the deletions along any path has an absolute bound. For the bases $p\in S$, each successive $r$ is used at most $J(r)$ times. The level-one dyadic estimate for this very $J$ bounds $\sum_{(r,p)}1/(p-1)$ absolutely. For the occasional deletion of $r$ itself, choose a prime power $\ell^j\mid r-1$ with $v_\ell(t)<j$. Reversing the path increases the totient by divisibility, and restoring the block crosses valuation level $j$ at $\ell$. A pair $(\ell,j)$ can be charged only once. The terms with $j\ge2$ cost at most $\sum_\ell\sum_{j\ge2}\ell^{-j}<\infty$; at $j=1$ the assigned-divisor estimate applies. [Variable capacity at level one](BlockPeeling.md#cost-across-the-entire-sequence) · [Distinct valuation charges](BlockPeeling.md#bounding-the-total-change-in-ratio)

Consequently, if $R(a)$ is unbounded, it is already unbounded on residual stopping targets with $r$ tending to infinity and with at least one of the following properties. The residual transfer has absolute cost, and $r$ bounded would bound $\log R(a)$ by $M(r)$. [Residual transfer](ResidualTransfer.md#the-admitted-primes)

* More than $J(r)$ distinct bases of $L(a)$ have $r$ in their predecessors. In particular $r^{J(r)+1}\mid d$.
* The base $r$ occurs at least twice in $L(a)$, and $r-1$ still divides $\varphi(u)$ after removing its full power and **every** base supplying $r$ through a predecessor. In particular $r(r-1)^2\mid a$.

Either class could contain an isolated target of very large ratio. Their reciprocal sums converge by (1), since they are subsets of its stopping targets.

Both stopping conditions actually occur. For $a=5{,}256{,}144=2^4 3^3 23^3$, the least preimage is $47\cdot139\cdot829$. All three predecessors contain 23 and $J(23)=2$. For $a=931{,}700=2^2 5^2\cdot7\cdot11^3$, the least preimage is $11^4\cdot71$. Here $S$ is empty and $11-1\mid\varphi(71)=70$, so the repeated base genuinely stops the second deletion. Both targets have just the displayed preimage and its double, an empty half-target fiber, and no template prime in either preimage. Their ratios are below $9/8$. Thus eliminating a stopping condition outright would discard actual residual witnesses.

From the submission directory, run the following with Python 3 to replay both examples. The inverse routine enumerates every predecessor divisor. The template table checks all potential witness bases through 829. [Inverse enumerator](../verify_fibers.py) · [Template recursion](verify_totient_template_primes.py)

```python
from verify_fibers import inverse_fiber
from evidence.verify_totient_template_primes import template_primes

templates = set(template_primes(829))
for factors, bases, least in [
    ({2: 4, 3: 3, 23: 3}, {47, 139, 829}, 47 * 139 * 829),
    ({2: 2, 5: 2, 7: 1, 11: 3}, {11, 71}, 11**4 * 71),
]:
    assert inverse_fiber(factors) == [least, 2 * least]
    assert not inverse_fiber({**factors, 2: factors[2] - 1})
    assert templates.isdisjoint(bases)
```

## Why the full prime-supply estimate is still open

A finite reciprocal sum allows an individual heavy stopping target. Once a residual target $b$ is above $h$, almost all primes $p\equiv67\bmod132$ give $F(b(p-1))=pF(b)$, where $F(a)$ is the full fiber. These targets remain above $h$, and their reciprocals diverge. This effect remains if one requires the actual parent in (2) to be $b$. The stopping targets cost finite reciprocal sum by (4)'s proof. Also, primes $p$ for which every factor of $p-1$ is at most the largest prime dividing $2b$ have finite reciprocal sum by the smooth Euler product. Outside those exceptions the largest odd target factor divides $p-1$ and exceeds every prime dividing $b$. Consequently (2) removes exactly $p$. [Density-one lifting and the original count](ConditionalShiftedPrimeSupply.md#why-a-single-heavy-seed-violates-the-estimate) · [Erdős, proof of Theorem 4](https://www.renyi.hu/~p_erdos/1958-18.pdf#page=6)

For a concrete distinction, $b=10$ has residual least witness 11 and $H_{10}=\log(11/10)$. At $h=H_{10}$ the same extensions give crossings of arbitrarily small size whose reciprocal sum **diverges**. At $0<h<H_{10}$ their weight is inherited and they contribute to the full heavy-target sum without crossing the threshold. This explains both the almost-everywhere qualification for crossings of unrestricted size and the gap between (4) and a disproof.

For a finite arithmetic example, $638220=2^2\cdot3\cdot5\cdot11\cdot967$ has $f(967)=483\nmid165$. Its unique supplier in the least preimage is $63823$, giving $L(638220)=63823\cdot11$ and parent 10. [Full-fiber calculation](ConditionalShiftedPrimeSupply.md#a-finite-replay)
