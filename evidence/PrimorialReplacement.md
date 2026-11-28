# A bounded least-preimage ratio for primorials with bounded exponents at least two

Let $\ell(a)=\min\{m\ge1:\varphi(m)=a\}$ for positive attained totients. Fix an integer $K\ge2$. Uniformly over the exponents in
$$
 N=\prod_{p\le y}p^{e_p},\qquad 2\le e_p\le K,
$$
where the product runs over primes, one has
$$
 \limsup_{y\to\infty}\ \sup_{(e_p)}\frac{\ell(\varphi(N))}{\varphi(N)}\le 5.
$$
In particular this applies to squared primorials. Their own ratio $N/\varphi(N)$ grows like $e^\gamma\log y$. The proof below uses the Bombieri–Vinogradov theorem, the dimension-one lower-bound sieve, and the prime number theorem in fixed arithmetic progressions. It is a written proof. The quantifiers require a fixed exponent bound and every prime up to $y$ to appear at least twice.

## Primes with a usable predecessor

Fix $0<\delta<1/5$, and choose
$$
 \delta<\theta<(1-\delta)/4,\qquad z=y^\delta,\quad w=y^\theta.
$$
Throughout, constants may depend on $K,\delta,\theta$, and a fixed positive constant $C$ chosen below. For each even integer $b\le 2Cz$, let $B\le b<2B$ be its dyadic interval, so $B\ge2$, and put $X=By$. We want many primes
$$
 X/2<q\le X,\qquad q=1+b d,\qquad \text{every prime factor of }d\text{ exceeds }w. \tag{1}
$$
In particular $q>y$ and $d\le y$. For every fixed $M>0$, there is a constant $c>0$, independent of $B,b,y$, such that all but $O_M(B/(\log y)^M)$ of the even $b\in[B,2B)$ have at least $c y/(\log y)^2$ choices in (1). Only dyadic intervals up to $2Cz$ are needed.

To see this, write $I_X=\operatorname{Li}(X)-\operatorname{Li}(X/2)$ and
$$
 E_X(m)=\pi(X;m,1)-\pi(X/2;m,1)-I_X/\varphi(m).
$$
For each squarefree integer $k$, the count of underlying primes with $k\mid d$ is exactly $I_X/\varphi(bk)+E_X(bk)$. Relative to the main term $I_X/\varphi(b)$, the local densities are multiplicative on squarefree integers and are
$$
 g_b(s)=\begin{cases}1/s &s\mid b,\\1/(s-1)&s\nmid b\end{cases}
$$
at a prime $s$. Since $b$ is even, $g_b(2)=1/2$. For all odd $s$, the factor $1-g_b(s)$ differs from $1-1/s$ by a multiplicative factor between $1-1/(s-1)^2$ and one. Their product up to $w$ is therefore $\asymp1/\log w$ uniformly in $b$. The same comparison on intervals, with tail correction $1+O(1/u)$ above $u$, gives the uniform dimension-one sieve condition by Mertens' theorem.

Take a small fixed $\epsilon>0$ with $(1-\delta)/2-\epsilon>2\theta$, and set $D=\lfloor X^{1/2}/(2B y^\epsilon)\rfloor$. Then $2BD\le X^{1/2}y^{-\epsilon}$ and $\log D/\log w$ exceeds 2 by a fixed margin for large $y$. The dimension-one lower sieve with bounded weights supported on squarefree $k\le D$ gives at least
$$
  c_1\frac{I_X}{\varphi(b)\log w}
  -\sum_{k\le D}|E_X(bk)|
$$
primes as in (1), uniformly. This uses the positive lower sieve function for fixed sifting parameter above 2. The first term is at least $c_2 y/(\log y)^2$ since $b<2B$. [D. Koukoulopoulos, *The Distribution of Prime Numbers*, §19 on the dimension-one sifting limit and bounded sieve weights](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=211)

On summing the errors of this estimate within the dyadic interval one gets
$$
 \sum_{B\le b<2B}\sum_{k\le D}|E_X(bk)|
 \le \sum_{m\le 2BD}\tau(m)|E_X(m)|
 \ll_A X/(\log X)^A
$$
for every fixed $A>0$. For the last step, Bombieri–Vinogradov without the divisor weight gives arbitrary log savings because $2BD\le X^{1/2}y^{-\epsilon}$. The elementary bound $|E_X(m)|\ll X\tau(m)/m$ on this range implies $\sum_{m\le2BD}\tau(m)^2|E_X(m)|\ll X(\log X)^8$. Here $\tau(m)^3\le\tau_8(m)$, the eight-fold divisor function, and $\sum_{m\le X}\tau_8(m)/m\le(1+\log X)^8$. Cauchy–Schwarz then supplies the displayed weighted bound. Applying it with $A>M+3$ proves the exceptional-modulus estimate. Call the other even moduli good. [Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 18.9, Bombieri–Vinogradov](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

## Choosing the primes to remove and distributing the powers of two

For an odd prime $p\le Cz$, write $t_p=v_2(p-1)$ and $h_p=(p-1)/2^{t_p}$. Call $p$ good if $2p$ and all the even moduli $2^j h_p$ with $1\le j\le \max(1,t_p)$ are good. Each tested modulus is at most $2p$. For $p\in[P,2P)$, a given failing modulus $b$ rules out at most one $p$ through $2p=b$ and at most two through $h_p=\operatorname{oddpart}(b)$, since then $p=1+2^{t_p}\operatorname{oddpart}(b)$. Summing the preceding estimates over dyadic $B\le4P$ shows that only $O_M(P/(\log y)^M)$ primes in this interval fail. Consequently the failed primes up to $Cz$ have total reciprocal sum $o(1)$, and there are $O_M(Cz/(\log y)^M)$ of them. These bounds are independent of the exponents.

Let $S$ contain all good odd primes up to $z$ and all good primes in $(z,Cz]$ that are 1 modulo $2^{K+1}$. Choose $C$ sufficiently large in terms of $K$. Then, uniformly in the exponent choices,
$$
 \sum_{p\in S}(t_p-e_p)\ge0.
$$
Indeed the contribution from the first interval is at least $-(K-1)\pi(z)$, whereas every prime in the second contributes at least one. The prime number theorem in the fixed reduced class counts $((C-1)/2^K+o(1))\pi(z)$ such primes before the deletion of $o(\pi(z))$ failed primes. For example $C=1+(K+1)2^K$ suffices.

For each $p\in S$ request $e_p-1$ copies of the even modulus $2p$ and one further even modulus $2^{j_p}h_p$, with
$$
 1\le j_p\le \max(1,t_p-e_p+1).
$$
All these moduli are good. We can choose the $j_p$ so that the product of the requested moduli equals
$$
 \varphi(2^{e_2})\prod_{p\in S}\varphi(p^{e_p}). \tag{2}
$$
The odd parts agree automatically. As the $j_p$ vary, the possible total powers of two run through every integer from $\sum e_p$ to $\sum t_p+\sum\max(0,e_p-t_p)$. The target is $e_2-1+\sum t_p$, which is at least the lower endpoint. There are eventually at least $K-1$ good primes $p\le z$ congruent to 3 modulo 4, each with $t_p=1<e_p$. This makes the upper endpoint at least the target as well.

## Making all replacements together

The list of requested moduli has $O_K(Cz)$ entries including repetitions. For each entry $b_i$, choose a prime $q_i=1+b_i d_i$ from (1). We require all the $q_i$ to be distinct and all the $d_i$ to be squarefree and pairwise coprime. To make the choices successively, note that each $d_i\le y$ has at most $1/\theta$ prime factors with multiplicity. The candidates whose $d_i$ is not squarefree number at most
$$
 \sum_{w<s\le\sqrt y}\lfloor y/s^2\rfloor\ll y/w
$$
by summing over integers. At a given step the $O_K(Cz)$ previously used prime factors all exceed $w$. At most $O_K(Czy/w)$ choices of $d_i\le y$ are divisible by one of them. Previously used $q_i$ account for $O_K(Cz)$ more choices. At fixed $b_i$ the map $d_i\mapsto q_i$ is injective, and all these costs are $o(y/(\log y)^2)$ since $\theta>\delta$. Goodness of the modulus leaves an available choice at every step. Every prime divisor of any $d_i$ lies in $(w,y]$, hence divides $N$ to exponent at least two and lies outside $S$ for large $y$.

Set
$$
 m=\frac{N}{2^{e_2}\prod_{p\in S}p^{e_p}\prod_i d_i}\prod_i q_i.
$$
The division by each prime appearing in the squarefree product $\prod_i d_i$ leaves that prime in the support, decreasing the totient by precisely that prime. The primes removed entirely decrease the totient by (2). Each $q_i>y$ is new, so the restoration factor is $\prod_i(q_i-1)=\prod_i b_i d_i$. Hence $\varphi(m)=\varphi(N)$.

Among old primes at most $z$, only the failed odd primes remain. They contribute $1+o(1)$ to the Euler product of $m/\varphi(m)$ by their reciprocal sum bound. The primes $q_i>y$ contribute $1+o(1)$ since there are $O_K(Cz)$ of them. All remaining old primes lie in $(z,y]$, whose Euler product is $(1+o(1))/\delta$ by Mertens' theorem. This gives $\ell(\varphi(N))/\varphi(N)\le(1+o(1))/\delta$, uniformly for $2\le e_p\le K$. Taking the limsup for each fixed $\delta<1/5$, then letting $\delta\uparrow1/5$, proves the assertion.

When a prime in $(w,y]$ is missing or occurs only once, the operation of dividing by that prime can cease to consume its own value in the totient. Unbounded exponents on the small primes can also require more factors of two than this construction allocates. The argument gives no uniform bound for those cases or for arbitrary totients.

## A finite example

At $y=1000$, take $N=P_{1000}^2$ and remove the full squares of $2,3,5,7,17$. Their totient is 2,741,760. The following rows give the eight replacements, with $q=1+bd$.

| $b$ | $d$ | $q$ |
|---:|---:|---:|
| 6 | 173 | 1,039 |
| 2 | 509 | 1,019 |
| 10 | 103 | 1,031 |
| 2 | 593 | 1,187 |
| 14 | 83 | 1,163 |
| 6 | 181 | 1,087 |
| 34 | 37 | 1,259 |
| 4 | 277 | 1,109 |

The product of the first column is 2,741,760. The middle column consists of distinct retained primes originally occurring to exponent two. Divide the remaining integer once by each of them, then multiply by the eight primes in the final column. Their predecessors restore precisely the totient removed. The candidate changes from $N/\varphi(N)=12.3509756738\ldots$ to $m/\varphi(m)=2.6763106424\ldots$. This certifies an upper bound for the minimum at this single value. Both ratios and the equality of totients were checked by integer arithmetic.
