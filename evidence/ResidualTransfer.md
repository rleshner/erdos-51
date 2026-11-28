# From all totients to first-height witnesses

For an attained positive integer $a$, write $F(a)=\{n\ge1:\varphi(n)=a\}$, $L(a)=\min F(a)$, and $R(a)=L(a)/a$. For a witness $w$ put $\rho(w)=w/\varphi(w)$. The height of $a$ is $v_2(a)$.

## First height

Fix an odd $d$ for which some $2^k d$ is attained. Let $h$ be the smallest such $k$, and put $w=L(2^h d)$. Then $w$ is odd. Indeed, write an even $w$ as $2^e u$ with $u$ odd. If $e=1$, then $\varphi(u)=\varphi(w)$ and $u<w$. If $e\ge2$, then $\varphi(w)=2^{e-1}\varphi(u)$, so $\varphi(u)$ has odd part $d$ and strictly lower height.

Every higher row is attained. For each $t\ge1$, multiplicativity gives
$$
\varphi(2^{t+1}w)=2^{h+t}d,\qquad
\frac{L(2^{h+t}d)}{2^{h+t}d}
 \le \frac{2^{t+1}w}{2^{h+t}d}=2\rho(w).
$$
At height $h$ the ratio is $\rho(w)$ itself. This includes $d=1$, for which $h=0$ and $w=1$.

Equivalently, a target is at first height precisely when its fiber has no multiple of four. Removing the full power of two from such a multiple would reach a lower height. Conversely, if a lower row $2^i d$ is attained, take the odd witness at the first height and apply the displayed lift to the row in question.

## The admitted primes

Test odd primes $p$ in increasing order. Put $p$ in $\mathcal Q$ whenever some positive odd $U_p$ supported on previously admitted primes satisfies
$$
                  p-1=2^{j_p}\varphi(U_p),\qquad j_p\ge0 .
$$
The empty support allows $U_p=1$ and includes every Fermat prime. In particular $43\in\mathcal Q$ since $\varphi(7^2)=42$. At 157 a representation is $\varphi(13^2)=156$. The prime 11 is absent because 10 and 5 have no odd preimage supported on 3, 5, and 7 (10 has the odd preimage 11 itself).

**Theorem.** For every attained $a$ there is a first-height divisor $b\mid a$ such that every preimage of $b$ avoids $\mathcal Q$ and
$$
 R(a)\le2K_{\mathcal Q} R(b),\qquad
 K_{\mathcal Q}=\prod_{p\in\mathcal Q}\frac p{p-1}<3.211.
$$

Call a first-height target whose entire fiber avoids $\mathcal Q$ residual. The set $\mathcal Q$ is closed under taking odd prime divisors of a predecessor. In fact an odd divisor prime of $p-1=2^j\varphi(U_p)$ either divides an admitted base of $U_p$ or divides its predecessor. Induction on $p$ proves the assertion.

## Inserting previously admitted prime powers

For every odd $m$ and odd $U$ supported on admitted primes, there are an odd $z$ divisible by every prime of $mU$ and an integer $s\ge0$ such that
$$
                     2^s\varphi(z)=\varphi(m)\varphi(U).
$$
Prove this by induction on the largest allowable prime in $U$. Insert its full prime powers one by one, accumulating the dyadic exponents. For $r^e$ with $r\nmid m$, use $mr^e$ and zero dyadic loss. If $r\mid m$, replace $m$ by $mr^{e-1}$, multiplying its totient by $r^{e-1}$ while retaining $r$. The remaining factor is $r-1=2^{j_r}\varphi(U_r)$. Insert $U_r$ by the induction hypothesis, since its bases are strictly smaller than $r$. This retains all old bases and introduces every intended base. The factor $2^{j_r}$ and any further dyadic loss are recorded in $s$.

Start with a first-height target $t$ whose entire fiber avoids all previously processed primes. If $p\in\mathcal Q$ occurs, choose an odd witness $p^e u$ with $p\nmid u$, and set $t'=\varphi(u)$. Consider any odd $w$ with $\varphi(w)=t'/2^k,\ k\ge0$. If $p\nmid w$, then $p^e w$ realizes $t/2^k$; hence $k=0$, and $w$ avoids all the old exclusions. If $p\mid w$, the totient of $m=p^{e-1}w$ equals $t/[2^k(p-1)]$. Inserting $U_p$ gives a witness $z$ at $t/2^{k+j_p+s}$. A positive exponent contradicts first height. If the exponent is zero, $j_p=0$, and $U_p>1$ since $p$ is odd. The witness $z$ then contains a previously excluded prime. All collisions are impossible.

Thus $t'$ is at first height and every preimage avoids $p$ as well as the earlier exclusions. Even witnesses reduce to odd ones at the same or a lower height on removing their two-part. In particular $p^e L(t')$ witnesses $t$, giving $R(t)\le[p/(p-1)]R(t')$. Primes already absent cost nothing. Process admitted primes through one more than the initial target; any prime factor of any residual preimage is at most the residual target plus one. For an arbitrary $a$, first reduce to the first attained height at the same odd part, at ratio cost at most two. This proves the transfer.

## Squarefull representations and the absolute product

Every admitted $p$ has a representation $p-1=2^j\varphi(V)$ in which $V$ is odd and squarefull, and uses smaller admitted primes. To see this, expand the product of totients in any representation into prime-power factors. Process the bases $r$ in decreasing order. If there are $k$ occurrences $\varphi(r^{a_i})$, put $E=\sum_i(a_i-1)$. For $E\ge1$, reserve the single factor $\varphi(r^{E+1})$, and expand the remaining $k-1$ copies of $r-1$ using its defining representation. For $E=0$ expand all $k$ copies. Each expansion only introduces strictly smaller primes. The reserved prime powers are coprime to one another and have exponents at least two. This proves the assertion including arbitrarily many overlapping bases in the expansions.

Equivalently all membership tests have the form
$$
       p-1=2^j\prod_{r\in T}(r-1)r^{f_r},
       \qquad f_r\ge1,\qquad T\subset\mathcal Q\cap[3,p).
$$
For $T\ne\varnothing$, summing the reciprocal of the right side over all $j\ge0$, positive $f_r$, and finite choices of $T$ gives
$$
            W=2\left(\prod_{r\in\mathcal Q}
                        \left(1+\frac1{(r-1)^2}\right)-1\right).
$$
The sum converges even if all odd integers are allowed as $r$. It counts representations with multiplicity and includes composite successors. Every non-Fermat member contributes at least $1/(p-1)$ to this sum.

Here are the finite details for the numerical constant. Set $N=10^6$. Begin a counting table on $[1,N]$ with one representation at each power of two. For each odd prime $p\le N+1$, admit it exactly when the current table at $p-1$ is nonzero. Multiply its previous entries by each $(p-1)p^f\le N$, $f\ge1$, retaining old entries and adding the multiplicities. This is the squarefull membership formula. Let $W_N$ be the sum of the final multiplicities divided by their indices at indices which are not powers of two. There are 411 admitted primes through $N+1$, and 1,514 indices represented. For the omitted factors in $W$, sum $1/(r-1)^2$ over all integers $r>N+1$; it is less than $1/(N-1)$. The elementary inequalities $1+x\le e^x$ and $e^x\le1/(1-x)$ for $0\le x<1$ give
$$
  W\le 2\left(\frac{\prod_{r\in\mathcal Q,\ r\le N+1}(1+(r-1)^{-2})}
                     {1-1/(N-1)}-1\right).
$$
The verifier uses exact fractions to give $0\le W-W_N<0.00097$. The Fermat-prime product is at most two by the binary product identity. For other members through $N+1$ use their actual Euler product, and for all others use the tail $W-W_N$ as an upper bound for the sum of their log Euler factors. The resulting rational upper bound, with the exponential bounded once more by $1/(1-x)$, is below 3.211. [Numerical verifier](verify_totient_template_primes.py)

## Missing-predecessor weight

Let $w$ run through the odd least preimages of first-height targets whose whole fibers avoid $\mathcal Q$. In particular $3\nmid w$. Define
$$
 H(w)=\sum_{\substack{p\mid w,\ p\ \mathrm{prime}\\
          \exists\text{ odd prime }r\mid p-1:\ r\nmid w}}
                 \log\frac{p}{p-1}.
$$
**A finite universal bound exists if and only if $\sup_w H(w)<\infty$.** This requires a bound at a single witness, regardless of the number of possible removal rounds. It concerns the prime factors of an actual least preimage. The potentially large powers dividing its totient can have come entirely from other primes' predecessors.

To prove sufficiency, delete the full powers of all bases counted by $H(w)$, leaving $u$. Each deleted predecessor contains an odd prime $r$ absent from $w$. That $r$ is absent from $u$ and divides no surviving predecessor, so $r\nmid\varphi(u)$. Consequently none of the deleted bases occurs in any preimage of any divisor of $\varphi(u)$. Every witness at the same or a lower dyadic height lifts by the deleted block. This proves that $u$ is again a least first-height witness and that its whole fiber still avoids $\mathcal Q$. Repeat the same operation once at $u$, giving $v$. The exact Euler product identity is
$$
                  \rho(w)=\exp(H(w)+H(u))\rho(v).
$$

The residual product $\rho(v)$ is bounded absolutely. Every prime $p\equiv1\pmod3$ disappeared at the first deletion because 3 was absent. A survivor at the second deletion therefore cannot have any prime factor $r\equiv1\pmod3$ in its predecessor. Such survivor primes in $(x,2x]$ number $O(x/(\log x)^{3/2})$. Indeed sieve out the residue zero at every small prime and also the residue one at every small prime congruent to one modulo 3. The product of the surviving local proportions is $\ll(\log x)^{-3/2}$ for a sieve cutoff $x^\delta$ with fixed small $\delta>0$, by Mertens' theorem in progressions. For completeness, at squarefree $d$ the count of forbidden residue classes is at most $2^{\omega(d)}$, giving interval remainder of that order. Take Selberg sieve level $L=x^{1/4}$. The sum of weighted remainders is $O(\sum_{d\le L}6^{\omega(d)})=O(x^{1/2})$, since $6^{\omega(d)}\ll d$. The Selberg denominator through $\sqrt L$ captures a fixed positive fraction of the unrestricted product: under the normalized product measure a prime $p\le x^\delta$ is selected with probability at most $2/p$, so the expected log of the product is $O(\delta\log x)$; take $\delta$ small and apply Markov's inequality. Summing the reciprocals of the survivors over $x=2^j$ now costs $O(\sum_{j\ge1}j^{-3/2})<\infty$. Write $K_0$ for the resulting finite Euler product bound. [Williams, Mertens' theorem in progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) · [Ford, Selberg upper bound, Theorem 4.1](https://ford126.web.illinois.edu/sieve2023.pdf#page=45)

If $H(w)\le h$ for all these witnesses, the existing transfer gives $R(a)\le2K_{\mathcal Q}K_0 e^{2h}$ for every attained $a$. Conversely $H(w)\le\log\rho(w)$, so any universal bound yields a uniform bound on $H$.

The condition that $H(w)$ is uniformly bounded is open. [Equivalent counting condition](ConditionalShiftedPrimeSupply.md)
