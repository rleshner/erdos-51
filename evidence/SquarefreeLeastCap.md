# An explicit least-preimage bound for targets with few repeated odd factors

Write $L(a)=\min\{n\ge1:\varphi(n)=a\}$ for a positive attained totient. Let $E$ be the odd primes $s$ for which $s^2\mid a$, and put $P=\prod_{s\in E}s/(s-1)$.

* If the odd part of $a$ is squarefree, then $L(a)<11.932a$.
* If $P\le6/5$, then $L(a)<15.9a$.
* If both 3 and 5 occur to exponent at most three in the target, and the corresponding product over the remaining repeated odd primes is at most $21/20$, then $L(a)<15.3a$.

The second bound permits arbitrary exponents on the primes in $E$ and arbitrarily many distinct odd prime factors elsewhere. In particular, it covers every target whose only repeated odd prime is at least 7. At the first attained height for a given odd part, all three constants may be divided by two.

## The first-height witness

Write $a=2^t d$ with $d$ odd. Let $b=2^h d$ be the least attained target of this form and $w=L(b)$. Then $w$ is odd. An even least witness could be halved to a smaller witness or stripped of its two-part to reach a lower row. At any higher row $2^{h+j}d$, the integer $2^{j+1}w$ has the required totient. Thus $L(a)/a\le2w/\varphi(w)$. [First-height lifting proof](ResidualTransfer.md#first-height)

If $v_p(d)\le1$ for $p=3,5,17$, that individual $p$ cannot divide $w$. Indeed, a singleton $p$ can be deleted since $p-1$ is a power of two. A repeated $p$ must occur exactly twice since $p^{e-1}\mid\varphi(w)$ for $p^e\mid w$. Use the following substitutions.

| Prime power removed | Prime inserted | Totient before | Totient after |
|---:|---:|---:|---:|
| 9 | 7 | 6 | 6 |
| 25 | 11 | 20 | 10 |
| 289 | 137 | 272 | 136 |

In each row the replacement prime has predecessor divisible by $p$, so it cannot already divide $w$. Otherwise $p^2\mid b$. The first replacement gives a smaller same-target witness, and the other two give a lower row.

All odd primes whose predecessor is a power of two are of the form $1+2^{2^i}$. Their Euler factors have total product at most $2$, by the finite identity $\prod_{i=0}^j(1+2^{-2^i})=2(1-2^{-2^{j+1}})$. For a squarefree odd part, omitting 3, 5 and 17 bounds this contribution to $w/\varphi(w)$ by $256/255$. For $P\le6/5$, neither 3 nor 5 can repeat, giving the bound $16/15$.

## Counting the other prime bases

For each remaining prime $p\mid w$, write $p-1=2^k u d'$, where $k\ge1$, $u$ is supported on $E$ and $d'$ is odd and coprime to every member of $E$. The log Euler cost of a base is at most $1/(p-1)$.

If $d'=1$, then $u>1$. Since $3\notin E$, for each such $u$ one parity of $k$ makes $1+2^k u$ a multiple of three greater than three. The other parity has total weight at most $2/3$ in $\sum_{k\ge1}2^{-k}$. Thus these bases cost at most $2(P-1)/3$.

For $d'>1$ let $r$ be its smallest prime factor. Each $r$ occurs at most once as a label since $r\notin E$, and $\prod_{p\mid w}(p-1)\mid b$ over prime bases. Take $X=e^{100}$. The following estimates include all prime sizes, with the explicit prime-pair sieve uniform in $k,u$. [Explicit sieve estimates](#an-explicit-bound-for-two-prime-values) · [Summation over exceptional factors](#an-estimate-valid-for-any-choice-of-exceptional-primes) · [Montgomery and Vaughan, Corollary 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2)

* For $r\le X$ the initial bound is $\sum_{3\le r\le X,\ r\text{ prime}}1/(2r)<2.185$. This includes even those prime labels that do not occur.
* For $r>X$ with composite $d'$, use $d'\ge r^2$, giving total cost less than $0.001$.
* For $r>X$ with $d'=r$, the sum is at most $W/5$, where $W=\prod_{s\in E}(s-1)/(s-2)$. Indeed, for fixed $k,u$, the sum of $1/r$ over prime pairs $r,2^kur+1$ is at most $\frac15\prod_{s\mid u}(s-1)/(s-2)$. Weight by $1/(2^k u)$ and sum. Each $s\in E$ contributes a local factor $1+\frac{s-1}{s-2}\sum_{j\ge1}s^{-j}=(s-1)/(s-2)$.

## Certifying the saving on small labels

For every odd prime $r\le10^7$, test $1+2^k r$ for divisibility by the odd primes through 97. Reject a candidate only when a proper prime divisor is found. Let $b_r$ be the lesser of $2r$ and the first surviving coefficient $2^k$, $k\ge1$, using $2r$ when none survives below it. When $E$ is empty, every prime assigned to $r$ has $p-1\ge b_r r$. For $d'=r$ this follows from the test, and a composite $d'$ costs at least $2r^2$. Under $P\le6/5$, every $s\in E$ is at least 7. Thus the same lower bound holds with $b'_r=\min(b_r,14)$, because $u>1$ implies $p-1\ge14r$.

Subtract $1/(2r)-1/(b_r r)$, or its counterpart using $b'_r$, from the initial small-label sum. This subtraction is valid for absent labels too, since the resulting allowance is positive. Rounding *down* each individual saving on a grid of $10^{-14}$, the sums exceed $0.60387$ and $0.56278$, respectively. No prime search beyond this finite interval is assumed. [Integer certificate](verify_squarefree_least_cap.py)

For $E=\varnothing$ this gives
$$
  \frac{L(a)}a \le \frac{512}{255}\exp(2.386-0.60387)<11.932 .
$$
For $P\le6/5$, Bernoulli's inequality and $s\ge7$ give
$$
  \frac{s-1}{s-2}=1+\frac1{s-2}
   \le 1+\frac{5}{4(s-1)}
   \le \left(\frac{s}{s-1}\right)^{5/4}.
$$
Consequently $W\le(6/5)^{5/4}<1.256$. Adding the contribution from $d'=1$ gives
$$
 \frac{L(a)}a \le \frac{32}{15}
  \exp\!\left(2.386-0.56278+\frac{2}{15}+\frac{0.256}{5}\right)<15.9 .
$$
The verifier uses exact rational upper bounds on the exponential series. The general cap of 16 still requires control of targets with $P>6/5$.

## When 3 and 5 both repeat

Suppose $v_3(a),v_5(a)\le3$. Let $E'$ contain the other odd primes whose squares divide $a$. Then
$$
   \prod_{s\in E'}\frac{s}{s-1}\le\frac{21}{20}
        \quad\Longrightarrow\quad L(a)<15.3a.
$$
In particular this covers all targets with odd part $3^i5^j d$, where $0\le i,j\le3$ and $d$ is squarefree and coprime to 15. Even when $E'$ is nonempty its members may have arbitrarily large exponents.

Every $s\in E'$ is at least 21. In particular 7, 11 and 17 each have target valuation at most one. Continue to write $w$ for the least witness at first height. The first structural step above excludes 17. Two more steps show that 5 is absent and that 3, if present, occurs exactly to the fourth power.

* A singleton 5 can be deleted. If $5^2\parallel w$, the substitution $25\mapsto11$ forces 11 to be present. If it occurred once, replacing $w$ by $5w/11$ would halve the totient. Thus $11^2\parallel w$, since $11^2\nmid a$. Now replace $25\cdot121$ by $125\cdot23$. Both totients are 2,200 and the new factor is smaller. The prime 23 is fresh because its predecessor would supply a second copy of 11. If $5^3\parallel w$, use $125\mapsto101$, preserving totient 100 with a smaller witness. A collision would require four factors of 5 in $a$. If $5^4\parallel w$, use $625\mapsto251$, lowering totient 500 to 250. A collision would require six factors of 5. Higher exponents already exceed the target's budget.
* A singleton 3 can be deleted. If $3^2\parallel w$, the substitution $9\mapsto7$ forces 7 to be present. A singleton 7 would allow $w\mapsto3w/7$ with half the totient, so $7^2\parallel w$. Now $9\cdot49\mapsto127$ lowers totient 252 to 126. A collision would supply a second copy of 7 in $a$. For $3^3\parallel w$, replacing 27 by 19 preserves totient 18 and decreases the witness. A collision would require four factors of 3. The only remaining possibility with $3\mid w$ is $3^4\parallel w$; its contribution already uses the entire budget of three factors of 3 in $a$.

Apply the counting argument with $E'$ in place of $E$, retaining only the smallest prime assigned to each label $r$. Because every exceptional prime is at least 21, the small-label saving uses $\min(b_r,42)$. The verifier gives a saving exceeding $0.590$. The exceptional smooth terms cost at most $2(P-1)/3\le1/30$, where $P$ now denotes the product on $E'$, and $W\le P^{5/4}<1.063$. Thus the base exponent for the logarithmic cost, before allowing duplicate labels, is at most
$$
                 B=2.386-0.590+1/30+0.063/5.
$$

If 3 is absent, the only labels that can repeat are 3 and 5. Each can label at most three bases. For label 3 the predecessors are distinct multiples of 6, so the second and third contribute at most $1/12+1/18$. A base assigned to 5 has a predecessor divisible by 10 and coprime to 3, because 3 would take precedence as a label. The first three primes meeting those conditions are 11, 41 and 71. The extra cost for label 5 is at most $1/40+1/70$. This gives the ratio bound $(512/255)\exp(B+1/12+1/18+1/40+1/70)<15.3$.

If 3 occurs, then $3^4\parallel w$, and no prime predecessor of $w$ is divisible by 3. Moreover 11 cannot occur. Its exponent could only be one or two since $11^2\nmid a$. Replacing $81\cdot11$ by 271 lowers totient 540 to 270. Replacing $81\cdot121$ by 2,971 lowers totient 5,940 to 2,970. Both replacements are prime and their predecessors are divisible by 27, so neither can already be present. These two factorizations exclude 11 at either exponent.

Subtract the complete allowances $1/6$ and $1/10$ for labels 3 and 5, since the first candidates 7 and 11 passed the original divisibility test. Every actual base assigned to 5 is now at least 41, and the next two are at least 71 and 101. With the Euler factor $3/2$ restored, the ratio at any height is therefore bounded by
$$
       (256/85)\exp(B-1/6-1/10+1/40+1/70+1/100)<15.3 .
$$
[Rational arithmetic checks](verify_squarefree_least_cap.py)

## The all-preimage bound for squarefree odd parts

Let $a=\varphi(n)$ with $n\ge1$. If the odd part of $a$ is squarefree, then
$$
                           n<44a.
$$
The bound applies to every preimage. The power of two and the number and size of the odd prime factors of $a$ are unrestricted. More generally, with $H_j=\sum_{i=1}^j1/i$,
$$
 \frac n a<44\exp\!\left(\frac12
       \sum_{\substack{r\mid a\\ r\ \mathrm{odd\ prime}}}
       \frac{H_{v_r(a)}-1}{r}\right).                                      \tag{1}
$$
In particular $n<100a$ whenever $\sum_{r\mid a,\ r\ {\rm odd\ prime}}\log(v_r(a))/r\le 8/5$, since $H_j-1\le\log j$ and $44e^{4/5}<100$. A different bound allows arbitrarily large exponents on many repeated primes without a multiplicity term. [Bound using only the primes that repeat](#an-estimate-valid-for-any-choice-of-exceptional-primes)

## An explicit bound for two prime values

Let $k\ge1$, let $s$ be any positive odd integer, and let $A_{k,s}(x)$ count primes $r\le x$ such that $2^ksr+1$ is also prime. Write $F(s)=\prod_{\ell\mid s,\ \ell\ {\rm prime}}(\ell-1)/(\ell-2)$, including $F(1)=1$. Uniformly in $k,s$, for $x\ge e^{100}$,
$$
               A_{k,s}(x)<20 F(s)\frac{x}{(\log x)^2}.                       \tag{2}
$$

Take $Q=\sqrt x/10$. After setting aside the $r\le Q$, the remaining integers avoid two residue classes modulo every odd prime $\ell\le Q$ not dividing $s$, namely zero and the root of $2^ksr+1$. They avoid zero modulo 2 and each prime dividing $s$. Put $\nu(\ell)=2$ in the two-class case and 1 otherwise. Let $g_s(d)$ vanish on nonsquarefree $d$, with $g_s(1)=1$ and $g_s(d)=\prod_{\ell\mid d}\nu(\ell)/(\ell-\nu(\ell))$ for squarefree $d$. Write $G_s(Q)=\sum_{d\le Q}g_s(d)$. Montgomery and Vaughan's arithmetic large sieve bounds the remaining count by
$$
                      \frac{\lfloor x\rfloor+\tfrac32 Q^2}{G_s(Q)} .
$$
In their Corollary 1 take $z=Q$, keep $q\le Q$ in the denominator sum, and lower-bound the local factors by those of the indicated forbidden classes. Each weight has denominator at most $\lfloor x\rfloor+\frac32Q^2$. Smaller $r$ cost at most $Q$. [Montgomery and Vaughan, *The large sieve*, Corollary 1, (1.7)–(1.8), p. 120](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2)

First take $s=1$. For odd $\ell$,
$$
 \sum_{e\ge1}\frac{e+1}{\ell^e}=\frac{2\ell-1}{(\ell-1)^2}
                      \le\frac2{\ell-2}=g_1(\ell).
$$
Consequently the sum of $\tau(u)/u$ over odd positive $u$ with given radical $d$ is at most $g_1(d)$. For $n=2^{2j+\delta}u$, $u$ odd, $\delta\in\{0,1\}$, one has
$$
 \frac{\tau(n)}n\le\frac{2j+1}{4^j}\frac{\tau(u)}u,\qquad
 2^\delta\operatorname{rad}(u)\le n .
$$
Since $g_1(2)=1$, summing over $j,\delta$ and the odd radicals yields
$$
 \sum_{n\le Q}\frac{\tau(n)}n
      \le\left(\sum_{j\ge0}\frac{2j+1}{4^j}\right)G_1(Q)
      =\frac{20}{9}G_1(Q).
$$
On the other hand, $\sum_{n\le Q}\tau(n)/n=\sum_{uv\le Q}1/(uv)\ge\sum_{u\le Q}\log(Q/u)/u\ge(\log Q)^2/2$. The last estimate integrates the nonnegative decreasing function $\log(Q/t)/t$ from 1 to $Q$. Thus $1/G_1(Q)\le40/(9\log^2 Q)$.

When changing one odd factor $\ell$ of $s$ from two forbidden classes to one, the denominator falls by a factor at most
$$
 \frac{1+2/(\ell-2)}{1+1/(\ell-1)}=\frac{\ell-1}{\ell-2}.
$$
Indeed, write that denominator as $U+g(\ell)V$, with $U$ and $V$ the sums on $\ell$-free integers through $Q$ and $Q/\ell$ respectively. Since $U\ge V$, the ratio before and after changing $g(\ell)$ is at most the displayed factor. Applying this successively proves $G_1(Q)\le F(s)G_s(Q)$.

Finally $\log Q\ge 0.476\log x$ for $x\ge e^{100}$, and $Q<0.01 x/\log^2x$ there, since $(\log x)^2/\sqrt{x}$ decreases. Combining the bounds gives (2) because
$$
         0.01+\frac{1.015\cdot40}{9(0.476)^2}<20.
$$
With $X=e^{100}$, partial summation therefore gives
$$
 \sum_{\substack{r>X\\ r,\ 2^ksr+1\ {\rm prime}}}\frac1r
       \le \int_X^\infty\frac{A_{k,s}(t)}{t^2}\,dt
       \le\frac{20F(s)}{\log X}=\frac{F(s)}5 .                             \tag{3}
$$

## Grouping the primes in a preimage

The base 2 contributes at most 2 to $n/\varphi(n)$. The odd primes $p\mid n$ with $p-1$ a power of 2 have the form $p=1+2^{2^i}$. Their combined Euler factors are less than 2 by the finite product identity $\prod_{i=0}^j(1+2^{-2^i})=2(1-2^{-2^{j+1}})$. Together these two classes cost less than 4.

For each remaining $p\mid n$, write $p-1=2^k u$ with $u>1$ odd, and assign $p$ to the least prime factor $r$ of $u$. Retain the smallest assigned $p$ for every $r$. The sum of $1/(p-1)$ over these retained primes is less than $2.386$, as follows.

* For labels $r\le X$, each retained $p$ contributes at most $1/(2r)$. Rosser and Schoenfeld give $\sum_{r\le x,\ r\ {\rm prime}}1/r<\log\log x+B+1/\log^2 x$, with $B<0.262$. Subtracting the term for 2 bounds this part by $\tfrac12(\log100+0.262+10^{-4}-\tfrac12)<2.185$. [Rosser and Schoenfeld, *Approximate formulas for some functions of prime numbers*, §3, Theorem 5 and (3.20)](https://doi.org/10.1215/ijm/1255631807)
* For $r>X$ with $u$ composite, $u\ge r^2$. Their sum is at most $\tfrac12\sum_{m>X}m^{-2}\le 1/(2\lfloor X\rfloor)<0.001$.
* For $r>X$ with $u=r$, use (3) at $s=1$ and sum with weights $2^{-k}$ over all $k\ge1$. This costs at most $1/5$.

There are at most $v_r(a)$ primes assigned to any $r$, since the product of all the distinct predecessors $p-1$ divides $\varphi(n)$. In the $j$-th position in increasing order of $p$, the integer $p-1$ is at least $2rj$, as these predecessors are distinct multiples of $2r$. The additional log Euler cost beyond the first representative is at most $(H_{v_r(a)}-1)/(2r)$, using $\log(p/(p-1))\le1/(p-1)$. This proves (1) because $4e^{2.386}<44$. On a squarefree odd part every such multiplicity is at most one.

## Allowing repeated odd factors

**Theorem.** Let $a$ be a positive totient and let $E$ be the set of odd primes whose square divides $a$. Put $P_E=\prod_{s\in E}s/(s-1)$, with empty product 1. If $P_E\le31/20$, every positive integer $n$ with $\varphi(n)=a$ satisfies $n<100a$. This includes every $a$ with at most one repeated odd prime, since $s/(s-1)\le3/2$ for every odd prime. The result allows unbounded powers of 2, arbitrary individual exponents on $E$, and arbitrarily many other odd prime divisors.

The numerical condition places no limit on the number of repeated primes. For example, any $h$ distinct primes above $10h+1$ have $P_E\le\exp(1/10)$. These sets occur for attained targets. Given such a prescribed set, put $b=2\prod_{s\in E}s^2$. Chen's theorem in the form of Ford's Lemma 1.2 gives arbitrarily large primes $p=1+bH$ with $H$ a product of at most two primes, all exceeding $\max E$. The lemma supplies $\gg_b x/\log^2x$ choices up to $x$, so the $O(\sqrt x)$ possibilities with $H$ a square can be discarded. Then $a=\varphi(p)$ has precisely $E$ as its repeated odd primes. [Ford, Lemma 1.2](https://www.ford126.web.illinois.edu/wwwpapers/sierp.pdf#page=3)

## An estimate valid for any choice of exceptional primes

Fix any finite set $E$ of odd primes, and put $W_E=\prod_{s\in E}(s-1)/(s-2)$. For any $a=\varphi(n)$ define
$$
 D=\frac12\sum_{\substack{r\mid a,\ r\notin E\\r\ {\rm odd\ prime}}}
          \frac{H_{v_r(a)}-1}{r},\qquad H_j=\sum_{i=1}^j\frac1i .
$$
We prove
$$
 \frac{n}{a} < 4\exp\!\left(P_E-1+2.186+\frac{W_E}{5}+D\right).          \tag{1}
$$
When $E$ includes all the repeated odd primes of $a$, the term $D$ vanishes exactly.

For $p\mid n$, the contribution to $n/a$ is $p/(p-1)$. The prime 2 contributes at most 2. The product over primes $p>2$ whose predecessor is a power of 2 is at most 2, since every such $p$ has form $1+2^{2^i}$ and $\prod_{i\ge0}(1+2^{-2^i})=2$. These two contributions give the factor 4. Each remaining prime contributes at most $1/(p-1)$ to the logarithm.

Write $p-1=2^k u d$ with $k\ge1$, where $u$ has all its prime divisors in $E$ and $d$ is odd and coprime to all of $E$. For $d=1$ we have $u>1$. Summing over all integers of this form bounds the total logarithmic contribution by
$$
  \sum_{k\ge1}2^{-k}\sum_{\substack{u>1\\s\mid u,\ s\ {\rm prime}\Rightarrow s\in E}}\frac1u
   = P_E-1.
$$

For $d>1$ assign $p$ to the least prime $r\mid d$. At most $v_r(a)$ primes can be assigned to a given $r$, since each distinct base contributes a factor $r$ through its predecessor in the formula for $\varphi(n)$. Keep the smallest assigned $p$ for each $r$. In increasing order the $j$-th assigned prime has $p-1\ge2rj$, since the predecessors are distinct multiples of $2r$. Consequently the combined logarithmic cost of all but the representatives is at most $D$. For a fixed witness the same argument uses just $v_r(\prod_{p\mid n,\ p\ {\rm prime}}(p-1))$ in place of $v_r(a)$, omitting zero valuations from the sum.

Take $X=e^{100}$. Representatives with $r\le X$ together cost less than $2.185$, by summing $1/(2r)$ over all odd primes $r\le X$. This uses the explicit bound for the sum of reciprocal primes. For $r>X$ with $d$ composite, $d\ge r^2$, including the case of a repeated factor. Each $r$ is now used at most once, so these terms cost at most $\sum_{m>X}1/(2m^2)\le1/(2\lfloor X\rfloor)<0.001$. [Rosser and Schoenfeld, Theorem 5, (3.18)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=8)

It remains to treat $d=r>X$. For fixed $k,u$, if $p=2^kur+1$ is prime, the uniform large-sieve bound and partial summation give
$$
 \sum_{\substack{r>X\\r,\ 2^kur+1\ {\rm prime}}}\frac1r
 \le \frac{20}{\log X}\prod_{s\mid u,\ s\ {\rm prime}}\frac{s-1}{s-2}.
$$
The bound uses the two omitted residue classes modulo each odd prime not dividing $u$ and one omitted class at each $s\mid 2u$. Its constant is uniform in $k,u$. [Explicit sieve bound and constants](#an-explicit-bound-for-two-prime-values) · [Montgomery and Vaughan, Corollary 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2)

To sum $1/(p-1)$, multiply this estimate by $1/(2^ku)$. The weights $2^{-k}$ sum to 1. Summing over all $E$-smooth $u$, the local factor at $s\in E$ is
$$
  1+\frac{s-1}{s-2}\sum_{e\ge1}s^{-e}
       =1+\frac1{s-2}=\frac{s-1}{s-2}.
$$
Thus this last contribution is at most $W_E/5$, proving (1).

For each $s\ge3$,
$$
 \frac{s-1}{s-2}\le \left(\frac{s}{s-1}\right)^2
$$
because $s^2(s-2)-(s-1)^3=s^2-3s+1>0$. Hence $W_E\le P_E^2$. Under the theorem's hypotheses, the exponent in (1) is at most $2.186+0.55+(1.55)^2/5=3.2165<\log 25$. This proves $n/a<100$. In the single-prime case $P_E\le3/2$ and $W_E\le2$; (1) gives $n/a<4e^{3.086}<88$.

The product $P_E$ can be unbounded when the odd part has squares at many small primes. Inequality (1) gives no fixed bound of 100 in that case.
