# Removing several prime powers from a least totient preimage

Let $\rho(n)=n/\varphi(n)$, with $\rho(1)=1$. A totient is at first height if its odd part is attained with no smaller power of two. Write $\ell(a)$ for the least preimage of an attained target $a$. Each attained target $a$ has a first-height odd least witness $n$ for its odd part with $\ell(a)/a\le2\rho(n)$. This follows by inserting a power of two into an odd witness for the first height. Thus unboundedness in Erdős #51 is equivalent to unboundedness among odd first-height least preimages. [First-height reduction](ResidualTransfer.md#first-height)

## A reduction with an absolute ratio bound

For primes $r$ put
$$
 G(r)=\left\lceil\exp\!\left(\frac{\log r}{(1+\log\log(3r))^2}\right)\right\rceil.
$$
**Theorem.** Every odd first-height least preimage $n$ has a divisor $m$ which is again an odd first-height least preimage and satisfies $\rho(m)\le \rho(n)\le C \rho(m)$ for an absolute constant $C$. One can choose $m$ with the following two properties.

1. Every prime $p\mid m$ satisfies $(p-1)^2\mid\varphi(m)$.
2. For every prime $r$ and integer $j\ge1$, form the set $B=\{p\mid m:p\text{ prime},\ r^j\mid p-1\}$. If $1\le |B|\le G(r)$, then
$$
  j\ \le\ \max(v_r(m)-1,0)+\sum_{p\mid m,\ p\text{ prime},\ p\notin B}v_r(p-1).          \tag{1}
$$

In particular, an odd prime $r\mid\varphi(m)$ with $r^2\nmid m$ must divide **more than $G(r)$ distinct predecessors** of primes in this same $m$. Take $j=1$ in (1). This holds simultaneously for all such $r$, after replacements preserving leastness. A bound on $\rho(m)$ on this restricted class would disprove Erdős #51. Establishing such a bound remains open.

For example $7^3\cdot43=14{,}749$ is the least preimage of $12{,}348$, at first height. Neither full prime power can be removed by the earlier one-prime rule: $6\mid\varphi(43)=42$ and $42\mid\varphi(7^3)=294$. Yet 3 divides both predecessors, 6 and 42, and no factor 3 remains in the totient after removing the two powers. With $r=3,j=1$ the new rule removes both.

### Why leastness survives

At a current witness $w$, form $B$ as in (1) and write $w=du$, where $d$ is the product of the full prime powers belonging to $B$. The right side of (1), evaluated at $w$, equals $v_r(\varphi(u))$. If it is smaller than $j$, no prime $p\in B$ can divide any preimage of any divisor of $\varphi(u)$, since $r^j\mid p-1$. Hence any such preimage $s$ is coprime to $d$. A smaller preimage of $\varphi(u)$ would make $ds<w$ a preimage of $\varphi(w)$. A preimage of $\varphi(u)/2^t$ for $t\ge1$ would make $ds$ a preimage of $\varphi(w)/2^t$. Both contradict the defining properties of $w$. Replace $w$ by $u$. Every step removes at least one prime base.

Stop when (1) holds whenever $1\le|B|\le G(r)$. This also gives property 1. If a single full power $p^e\parallel m$ failed the earlier test, so $p-1\nmid\varphi(m/p^e)$, there would be a prime power $r^j\mid p-1$ absent from $\varphi(m/p^e)$. No other predecessor could be divisible by $r^j$, so $B=\{p\}$ would still be removable. The equivalence with $(p-1)^2\mid\varphi(m)$ follows by coprimality of $p$ and $p-1$.

### Cost across the entire sequence

Replay the removed blocks in reverse, starting from $m$. A block assigned $(r,j)$ starts with an $r$-valuation below $j$ in the current totient and raises it to at least $j$. The totients grow by divisibility. For fixed $r$, successive assigned levels $j$ therefore increase strictly. Since $\log(p/(p-1))\le1/(p-1)$, it suffices to bound this reciprocal weight of the removed primes.

At levels $j\ge2$, each assigned pair $(r,j)$ contributes at most $G(r)/r^j$, giving total at most $\sum_r G(r)/(r(r-1))<\infty$, since $G(r)=r^{o(1)}$.

At level 1 each prime $r$ has at most one block, of size at most $G(r)$. Group $r$ in $Y<r\le2Y$ for dyadic $Y\ge2$, treating $r=2$ separately. Write $p=kr+1$, put $g_Y=\max_{Y<r\le2Y}G(r)$ over primes (or 1 for an empty interval), and set $K_Y=g_Y(\log(2Y))^2$. The weight for $k>K_Y$ is $O(1/\log^2(2Y))$, using at most $2Yg_Y$ assignments. For smaller even $k$, the uniform two-linear-form upper sieve bounds the number of possible primes $r,kr+1$ by
$$
  O\!\left(\frac{Y}{\log^2(2Y)}\frac{k}{\varphi(k)}\right).
$$
An odd $k$ cannot give an odd prime $p$. The small-$k$ weight is therefore at most $O((1+\log K_Y)/\log^2(2Y))$, using $\sum_{k\le t}1/\varphi(k)\ll1+\log t$. The constants in the sieve bound are uniform in $k$; the local factors and interval remainder are given in the estimate below. [Local sieve factors](#the-two-linear-form-estimate) · [Ford, *Sieve Methods*, Theorem 3.6](https://ford126.web.illinois.edu/sieve2023.pdf)

Writing $Y=2^i$, the last bound is $O(1/[i(1+\log i)^2]+\log(2i)/i^2)$. Both series converge. Exponentiating the resulting absolute bound on the total log ratio loss proves the theorem.

## The two-linear-form estimate

For even $k$ and a dyadic interval $Y<r\le2Y$, the two linear forms $r,kr+1$ are simultaneously prime at most $O(Y(k/\varphi(k))/(\log(2Y))^2)$ times, with an absolute implied constant. At odd primes dividing $k$ the sieve excludes one residue, and at other odd primes it excludes two. The local correction $(s-1)/(s-2)$ at an odd prime $s\mid k$ differs from $s/(s-1)$ by a factor $1+O(s^{-2})$. A dimension-two upper sieve therefore gives the displayed bound. Its error is uniform in the coefficients because each squarefree modulus $d$ carries at most $2^{\omega(d)}$ forbidden residue classes. Moreover $\sum_{k\le t}1/\varphi(k)\ll1+\log t$ follows by expanding $k/\varphi(k)=\sum_{d\mid k}\mu^2(d)/\varphi(d)$ and using the convergence of $\sum_d\mu^2(d)/(d\varphi(d))$. [Ford, *Sieve Methods*, Theorem 3.6](https://ford126.web.illinois.edu/sieve2023.pdf)

## A uniform estimate for assigned prime divisors

Consider a finite collection of pairs of primes $(q,p)$ with $q\mid p-1$, in which each $q$ occurs at most $J$ times. There is an absolute constant $B$ such that

$$
\sum_{(q,p)}\frac{1}{p-1}\le BJ.
\tag{1}
$$

To see this, write $p=kq+1$, where $k$ is a positive integer. For $q<16$, the sum is at most $J\sum_{q<16}1/q$. Group the remaining $q$'s into intervals $X\le q<2X$ with $X=2^j\ge16$. Pairs with $k>(\log X)^2$ contribute at most $J/(\log X)^2$ on each interval, since it contains at most $X$ possible integers $q$.

For $k\le(\log X)^2$, odd $k$ gives no pairs in these intervals. For even $k$, apply Ford and Pollack's Lemma 2.1 to the two linear forms $u$ and $ku+1$ at $x=2X$. In their notation the product of the leading coefficients times the determinant is $E=k\ne0$. The implied constant depends only on the number of forms, here two. Their upper bound gives

$$
\#\{X\le q<2X:q\text{ and }kq+1\text{ are prime}\}
\ll \frac{X\left(1+\log\log(k+2)\right)^2}{(\log X)^2}.
$$

The extra $1$ keeps the displayed bound positive at small $k$. [Ford and Pollack, *On common values of $\varphi(n)$ and $\sigma(m)$, II*, Lemma 2.1](https://www.pollack-math.net/commonII.pdf)

Weight each possible pair by at most $1/(kX)$, allowing at most $J$ copies even if the collection has repetitions. Summation over $k\le(\log X)^2$ contributes at most

$$
\ll J\,\frac{(1+\log\log X)^3}{(\log X)^2}
$$

per interval. Here $k\le X$ and the sum of $1/k$ up to $(\log X)^2$ is $O(1+\log\log X)$. Both interval bounds are summable over $X=2^j$ because $\sum_{j\ge4}(1+\log j)^3/j^2<\infty$. This proves (1), with $B$ independent of the collection and $J$.

## Removing one prime power

Call $m$ terminal when $(p-1)^2\mid\varphi(m)$ for each prime $p\mid m$.

Suppose $p^e$ is the full power of $p$ dividing $n$, and write $n=p^e r$. If $p-1\nmid\varphi(r)$, then $p$ divides no preimage of $\varphi(r)$. Indeed, $\varphi(s)$ is divisible by $p-1$ whenever $p\mid s$. If $n$ is a least preimage and some $s<r$ had $\varphi(s)=\varphi(r)$, it would follow that $p\nmid s$. Multiplicativity would give $\varphi(p^e s)=\varphi(n)$ and $p^e s<n$, a contradiction. Therefore $r$ is a least preimage as well.

Repeatedly make any removal with $p-1\nmid\varphi(r)$. Each removal decreases the number of distinct prime divisors, so the process ends. The final integer $m$ is terminal because

$$
\varphi(n)=(p-1)p^{e-1}\varphi(r),\qquad
(p-1)^2\mid\varphi(n)\ \Longleftrightarrow\ p-1\mid\varphi(r).
$$

The equivalence uses $\gcd(p,p-1)=1$ and applies at each intermediate integer. The prime $2$ never meets the removal condition.

## Bounding the total change in ratio

Reverse the removals to get $m=m_0,m_1,\ldots,m_s=n$, where $m_i=m_{i-1}p_i^{e_i}$, $p_i\nmid m_{i-1}$, and $p_i-1\nmid\varphi(m_{i-1})$. For each $i$ choose a prime $q_i$ with

$$
h_i=v_{q_i}(p_i-1)>v_{q_i}(\varphi(m_{i-1})).
$$

For each fixed $q$, the exponents $h_i$ assigned to $q$ increase strictly. Indeed, adjoining $p_i^{e_i}$ multiplies the current totient by $p_i^{e_i-1}(p_i-1)$, and all later totients are multiples of the result. Thus the indices with $h_i=1$ use each $q$ at most once. Their sum of $1/(p_i-1)$ is at most $B$ by (1). For the remaining indices, each pair $(q,h)$ occurs at most once and $p_i-1\ge q_i^{h_i}$, so

$$
\sum_{i:h_i\ge2}\frac1{p_i-1}
\le\sum_{q\ {\rm prime}}\sum_{h\ge2}q^{-h}
\le\sum_{d=2}^{\infty}\frac1{d(d-1)}=1.
$$

Euler's product for the totient now gives

$$
0\le \log\frac{\rho(n)}{\rho(m)}
=\sum_i \log\left(1+\frac1{p_i-1}\right)
\le B+1.
$$

Hence $C=\exp(B+1)$ works for every terminating order, including an empty sequence of removals. If $\rho(n)$ is unbounded among least preimages, the resulting terminal least preimages also have unbounded ratio. Only finitely many totient values lie below any fixed cutoff, and each value has a single least preimage. We can therefore select an increasing sequence of values with ratios tending to infinity, as required in #51. The converse follows by taking the terminal least preimages themselves.
