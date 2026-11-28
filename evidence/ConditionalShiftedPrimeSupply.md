# A conditional disproof from a second shifted-prime divisor

Write $L(a)=\min\{n:\varphi(n)=a\}$ for an attained positive integer and $F(a)=\{n:\varphi(n)=a\}$. Call $a$ residual if it is the first attained power of two times its odd part and its entire fiber avoids the project's removable odd primes $\mathcal Q$. Its least preimage $w=L(a)$ is odd, and $3\nmid w$. Its missing-predecessor weight is
$$
 H(w)=\sum_{\substack{r\mid w,\ r\ {\rm prime}\\
           \exists\,\ell\mid r-1:\ \ell\ {\rm odd\ prime},\ \ell\nmid w}}
           \log\frac r{r-1}.
$$
The joined reduction proves that a uniform bound $H(w)\le h$ on residual witnesses implies $L(a)\le 2K_{\mathcal Q}K_0 e^{2h}a$ on every attained target. Here $K_{\mathcal Q}<3.211$, and $K_0$ bounds the Euler product after two deletions. [Joined reduction and constants](ResidualTransfer.md#missing-predecessor-weight)

## The prime-supply hypothesis

Use natural logarithms and put $y=\max(3,\log\log(16X))$. Fix a finite $h$. For height $k\ge2$, consider residual targets $X<T\le2X$ with $v_2(T)=k$ and $H(L(T))>h$. Count those for which **exactly one** prime $p>y$ satisfies $p-1\mid T$. Denote the count by $E_k(X,h)$.

**Conditional theorem.** Suppose that for an unbounded set of fixed heights $k$,
$$
              \liminf_{X\to\infty}\frac{\log X}{X}E_k(X,h)<\infty.       \tag{1}
$$
Then $L(a)\le 2K_{\mathcal Q}K_0 e^{2h}a$ for every attained $a$. Conversely, if any finite universal bound exists, (1) holds for some finite $h$. The implied constant and the sequence of scales in (1) can depend on $k$. The second prime can be any $1+d$ with $d\mid T$. Its occurrence in a preimage and the attainability of $T/d$ are immaterial.

In fact one may count an even smaller set in (1). Require the unique prime to satisfy $p\equiv67\bmod132$, $b=T/(p-1)\le y$, $F(T)=pF(b)$, and $b$ itself to be residual of weight $H(L(b))>h$. One may also count primes with $p-1\mid D_kT$, where $D_k$ is any positive integer fixed at that height. In this version the distinguished prime still satisfies $p-1\mid T$, and uniqueness is tested against the whole list for $D_kT$.

## A test using only small inverse-totient inputs

There is a version of (1) that only needs the inverse-totient data for $b\le y$. Let $\mathcal B_{k-1}(h)$ consist of the residual $b$ with $v_2(b)=k-1$ and $H(L(b))>h$. For each $b\le y$ in this set, inspect primes $p\equiv67\bmod132$ such that $X<b(p-1)\le2X$. Count a pair $(b,p)$ when there is **no** prime
$$
             q>y,\qquad q\ne p,\qquad q-1\mid D_k b(p-1).               \tag{2}
$$
Call the count $S_k(X,h)$. At the large target the test consists entirely of divisor enumeration and primality. For large $X$, $p>y$; a counted target determines its unique large prime and therefore its $b$.

**Exact counting identity.** For each fixed $k,h,D_k$, in the extended nonnegative reals,
$$
       \lim_{X\to\infty}\frac{\log X}{X}S_k(X,h)
        =\frac1{40}\sum_{b\in\mathcal B_{k-1}(h)}\frac1b.               \tag{3}
$$
The identity still holds if only the pairs satisfying $F(b(p-1))=pF(b)$ are counted. A finite liminf for $S_k$ at an unbounded set of heights suffices in place of (1).

For the proof, fix one $b$. The prime number theorem in the progression gives $(1+o(1))X/(40b\log X)$ choices of $p$, since $\varphi(132)=40$. Theorem 3 of Luca, Pizarro-Madariaga and Pomerance bounds the number of primes $p\le x$ for which $up+v$ has a divisor $q-1$ with $q>y$ prime and $q\ne p$ by $O_{u,v}(\pi(x)/(\log y)^c)$ for an absolute $c>0$. Take $u=D_k b,\ v=-D_k b,\ x=2X/b+1$. For this fixed $b$, the discarded count is $o(X/(b\log X))$. Erdős's fixed-target theorem also gives the full-fiber identity for a relative-density-one set of primes $p$. These two discards remain negligible within the fixed progression and the dyadic interval. [Luca, Pizarro-Madariaga and Pomerance, Theorem 3](https://math.dartmouth.edu/~carlp/irreg.pdf#page=4) · [Erdős, proof of Theorem 4](https://www.renyi.hu/~p_erdos/1958-18.pdf#page=6)

Uniformly for $b\le y$, the elementary prime-count upper bound at $2X/b+1$ is $O(X/(b\log X))$. If the series in (3) converges, this bounds its tail and justifies passing to the limit. If it diverges, apply the fixed-$b$ asymptotic to any finite subset and then increase that subset. This order of limits allows all constants in the shifted-prime theorem to depend on $b$.

## Why a single heavy seed violates the estimate

Suppose a residual seed $a$ of height $i$ satisfies $H(L(a))\ge h$. Fix **any** $k\ge i+2$, and put $s=k-1-i$. Take primes
$$
                  r\equiv 1+33\cdot2^s\pmod {33\cdot2^{s+1}}
$$
beyond all bases of the seed witnesses, with $F(a(r-1))=rF(a)$. This reduced progression has positive prime density, and the full-fiber condition discards a relative-density-zero set. In particular the reciprocals of the remaining $r$'s diverge by partial summation.

Each $b=a(r-1)$ is at height $k-1$ and has least witness $rL(a)$. An odd full-fiber multiplier preserves first height because it preserves the absence of multiples of four in the fiber. Also $11\mid r-1$ keeps $r$ outside $\mathcal Q$, which omits 11 and is closed under odd prime divisors of predecessors. Old bases keep every old missing predecessor divisor, while $3\mid r-1$ and 3 is still absent. Thus $H(L(b))=H(L(a))+\log(r/(r-1))>h$, including at equality in the seed. The distinct $b$'s belong to $\mathcal B_{k-1}(h)$ and their reciprocals diverge. [First-height criterion and template removal](ResidualTransfer.md)

Equation (3) now gives an infinite normalized count even after imposing the full-fiber identity on the last prime $p$. For each fixed $b$ take $p$ larger than its witness bases. The same argument for $p\equiv67\bmod132$ shows that $T=b(p-1)$ is residual at height $k$ and has strictly greater weight than $b$. Its unique large prime identifies $p$, so different counted targets from any fixed finite list of $b$'s are distinct. This proves divergence for the restricted count and for $E_k$ with $D_k=1$. Consequently (1), or its small-input version, forces $H(L(a))<h$ at every residual seed. The joined reduction proves the bound. Conversely, $L(a)/a\le C$ implies $H(L(a))\le\log C$ on this class, and every count vanishes for $h>\log C$.

## Sharpness and a prescribed numerical cap

Two is the minimum useful number of large primes in this cardinality test. The version asking for just one has an unconditional exceptional count $X^{o(1)}$ for **all** attained $T\in(X,2X]$. Indeed if no $p>y$ has $p-1\mid T$, every base of any preimage is at most $y$. The prime-power formula makes $T$ itself $y$-smooth. There are at most $(1+\log_2(2X))^{\pi(y)}=X^{o(1)}$ such integers. Conversely (3) shows why requiring a second prime for most extensions of *each individual* heavy $b$ cannot work. For every fixed $b$, almost every prime extension in the progression has no competing $q$ satisfying (2). The open estimate is boundedness of their **aggregate** at one common weight threshold. [Shifted-prime divisor estimate](https://math.dartmouth.edu/~carlp/irreg.pdf#page=4)

For a specified constant $C\ge1$ there is also an exact-cap version. In the small-input test use **all attained** $b$ at $v_2(b)=k-1$ with $L(b)>Cb$. Keep (2) and the same count and normalization. The finite-liminf hypothesis at unbounded heights is equivalent to $L(a)\le Ca$ for every attained $a$. Identity (3) holds with this new set of $b$'s. If a seed violates the cap, the first lift gives $R(a(r-1))=rR(a)/(r-1)>C$, where $R(a)=L(a)/a$, and again supplies a divergent reciprocal sum at every $k-1>v_2(a)$. If the cap holds, the set of $b$'s is empty. In particular $C=16$ is an explicit instance of the hypothesis. No estimate at that value, or at any finite common threshold, is proved here.

The exact-cap hypothesis can be stated entirely in terms of divisors and primes. At each $b\le y$ take subsets $A$ of the primes $r$ with $r-1\mid b$, including 2 as an available prime. Keep $A$ when $u=b/\prod_{r\in A}(r-1)$ is integral and every prime divisor of $u$ belongs to $A$. A kept set gives the preimage $u\prod_{r\in A}r$, and every preimage arises this way by taking its prime support. Thus $b$ qualifies precisely when at least one set is kept and every kept set satisfies $\prod_{r\in A}r/(r-1)>C$. This supplies the small-input predicate for (3) without referring to an unknown least preimage.

An unconditional upper bound now covers the targets that first cross a common weight threshold in the descent by the largest odd prime. At almost every threshold their reciprocal sum converges across all heights together, even when the denominator is reduced to the odd part of the target. Crossings by a fixed positive margin satisfy the bound at every threshold. One already-heavy seed can still give descendants with a divergent reciprocal sum. [Proof and the remaining case](FirstCrossingReciprocalSum.md)

## A finite replay

Take $b=10,\ p=63823=1+66\cdot967$, and $T=b(p-1)=638220$. For the illustrative fixed cutoff 661 the only prime $q>661$ with $q-1\mid T$ is $p$. Checking the 48 divisors gives the full list
$$
   2,3,5,7,11,13,23,31,61,67,331,661,63823.
$$
The fibers are $F(10)=\{11,22\}$ and $F(638220)=\{702053,1404106\}=63823 F(10)$. Both lower integral dyadic rows of $T$ have empty fibers. The example illustrates one isolated extension. [Complete fiber enumerator](../verify_fibers.py)
