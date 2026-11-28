# A uniform bound through logarithmic primorial exponents

Fix $0<\delta<1/5$ and choose $\delta<\delta'<\theta$ with $4\theta+\delta'<1$. There is $c>0$, depending only on those parameters, with the following property. For all sufficiently large $y$ and all $N=\prod_{p\le y}p^{e_p}$ with $2\le e_p\le c\log y$, there is $m$ satisfying
$$
 \varphi(m)=\varphi(N),\qquad
 \frac{m}{\varphi(N)}\le\frac{1+o(1)}{\delta},\qquad
 p\mid m\ \Longrightarrow\ p\le y^{1+\delta'} .
$$
The error is uniform over all choices of the exponents. In particular, $2\le e_p\le(\log_2 y)/50$ gives limit superior at most 6 and prime ceiling $y^{1.19}$, where $\log_2$ is base two. For each $\nu>0$ there is $c_\nu>0$ giving limit superior at most $5+\nu$. In particular the limit superior is at most 5 if the maximum exponent is bounded by any prescribed $o(\log y)$. For any fixed $D>1$ one can choose $0<\delta<\delta'<\min(D-1,1/5)$ and then $\theta$ as above, provided $\delta'$ was chosen sufficiently small. This gives a finite uniform ratio bound with prime ceiling $y^D$ and a positive logarithmic exponent slope depending on $D$.

## A stronger exception bound when the coefficient is twice a large prime

Write $L=\log y$, $w=y^\theta$. Say an even coefficient $b\le y^{\delta'}$ is good if there are at least $c_1y/L^2$ primes $X/2<q\le X$ of the form $q=1+bd$ with every prime factor of $d$ greater than $w$. Here $B\le b<2B$ is the dyadic block of $b$, and $X=By$. Every such $q$ exceeds $y$ and $d\le y$.

Choose $0<\epsilon<(1-\delta')/2-2\theta$ and put $Q=X^{1/2}y^{-\epsilon}$, $D_0=\lfloor Q/(2B)\rfloor$. The lower linear sieve for $d$ has level $D_0$, with $\log D_0/\log w>2$ by a fixed margin. Its main term is at least $2c_1y/L^2$ uniformly in $b$, and its error is bounded by a constant times $\sum_{k\le D_0}|E_X(bk)|$, where
$$
 E_X(m)=\pi(X;m,1)-\pi(X/2;m,1)-
    \frac{\operatorname{Li}(X)-\operatorname{Li}(X/2)}{\varphi(m)} .
$$
For every fixed $M$, at most $O_M(B/L^M)$ even coefficients in a block fail. This follows by summing these errors with multiplicity $\le\tau(m)$ and applying Bombieri–Vinogradov. [Local densities, sieve weights and the weighted error estimate](PrimorialReplacement.md)

Fix $0<\eta<\delta/2$ and let $H=y^\eta$. For $b=2p$, $p>H$ prime, the number of failures in the block is $O(B y^{-\sigma})$ for some $\sigma>0$ depending only on $\eta,\epsilon$. To prove this sharper estimate, put
$$
 F_X(r)=\sum_{\chi\bmod r}^{*}\max_{v\le X}
       |\psi(v,\chi)-{\bf1}_{\chi\ {\rm principal}}v| .
$$
The star denotes primitive characters. Orthogonality, reduction to primitive characters, removal of prime powers and partial summation give
$$
 |E_X(m)|\ll \sqrt X\,(\log X)^2+
       \frac1{\varphi(m)}\sum_{r\mid m} F_X(r)
       \qquad(m\le Q).
$$
The first term covers the error in passing from an induced character to its primitive character as well. For $R\ge1$, Vaughan's inequality on a dyadic interval gives
$$
 \sum_{R<r\le2R}\frac{F_X(r)}{\varphi(r)}
 \ll (X/R+X^{5/6}+\sqrt X R)(\log X)^4 .
$$
In particular $\sum_{r\le H}F_X(r)/\varphi(r)\ll_A X/L^A$ for any fixed $A$. Indeed, use Siegel–Walfisz up to $L^{A+10}$, with enough logarithmic savings to sum the characters, and the last dyadic estimate above that point. These estimates also include $r=1$ via the prime number theorem. [Lenstra and Pomerance, proof of Lemma 11.2, especially (11.4)–(11.6) and the dyadic Vaughan estimate](https://pure.mpg.de/rest/items/item_3185527_2/component/file_3276806/content#page=38)

If $r\le H<p$, the condition $r\mid 2pk$ reduces to $r/(r,2)\mid k$. The inequalities $\varphi(uv)\ge\varphi(u)\varphi(v)$ and $\sum_{j\le D_0}1/\varphi(j)\ll \log(2D_0)$ give
$$
 \sum_{\substack{k\le D_0\\r\mid 2pk}}\frac1{\varphi(2pk)}
 \ll \frac{L}{p\varphi(r)}.
$$
Thus the low-conductor error is $O_A(X/(pL^A))$ for **each** such $p$, negligible against $y/L^2$. This individual bound is what permits restricting $p$ to a sparse progression.

For $r>H$, sum over all $m\le Q$, with multiplicity at most $\tau(m)\le y^{o(1)}$. Interchanging the $m,r$ sums and using the same reciprocal-totient estimate gives total error
$$
 \ll y^{o(1)}\left(\sqrt X Q+
       L\sum_{H<r\le Q}F_X(r)/\varphi(r)\right)
 \ll y^{o(1)}(X/H+X^{5/6}+\sqrt X Q).
$$
The displayed bound includes the prime-power errors. It saves a fixed power of $y$ compared with $X$. Each bad prime coefficient needs an error $\gg y/L^2$, proving the sharp exception estimate, for every fixed $0<\sigma<\min(\eta,\epsilon,1/6)$.

## Choosing donors of powers of two

For each fixed $0<\alpha<5/12$, for $M$ a power of two with $M\le Y^\alpha$ and any odd $a$, there are $\gg_\alpha Y/(\varphi(M)\log Y)$ primes in $(Y,2Y]$ congruent to $a\bmod M$. Apply Thorner and Zaman's Corollary 3.1 with $x=2Y$, $h=Y$, and radical $d=2$. Real primitive characters inducing characters modulo $M$ have conductor $1,4$, or $8$. By nonvanishing at 1 of the finitely many nonprincipal functions, the exceptional real zero in their definition is absent for all sufficiently large $M$. Fixed smaller moduli follow from the ordinary prime number theorem for progressions. The expected weighted count exceeds the required $x^{7/12+\epsilon_0}$ for a suitably small fixed $\epsilon_0>0$, and the denominator in the exponent of their relative error is $o(\log Y)$. [Thorner and Zaman, *Refinements to the prime number theorem for arithmetic progressions*, Corollary 3.1](https://arxiv.org/pdf/2108.10878#page=6)

Put $K=\lfloor\kappa\log_2 y\rfloor,\ z=y^\delta,\ Y=2^K z L^3$, where $\log_2 y$ is base two. Choose $\kappa>0$ with $\kappa<\min(\delta'-\delta,\sigma)$ and $\kappa<\alpha(\delta+\kappa)$. Eventually $4Y+4\le y^{\delta'}$ and $2^{K+2}\le Y^\alpha$. In the theorem statement this gives $c=\kappa/\log 2$. For an explicit choice take $\delta=1/6,\ \delta'=19/100,\ \theta=191/1000,\ \eta=1/20,\ \epsilon=11/500,\ \sigma=21/1000,\ \alpha=1/4$, and $\kappa=1/50$. These values give limit superior at most 6 for $2\le e_p\le(\log_2 y)/50$, with every constructed prime at most $y^{1.19}$. The cutoff in $y$ for the asymptotic estimate is unspecified.

For odd primes $p$, write $p-1=2^{t_p}h_p$, $h_p$ odd. Start with the set $S_0$ of all odd primes $p\le z$ for which $2p$ and all $2^j h_p$, $1\le j\le t_p$, are good. In each dyadic interval of $p$ up to $z$ the number lost is $O_M(B/L^M)$ for every fixed $M$, where now $B$ is the interval's lower endpoint. Indeed the failed coefficients are at most $4B$, each odd part determines $h_p$, and then $t_p$ has $O(L)$ choices. The ordinary logarithmic exception estimate suffices. The excluded primes have reciprocal sum $o(1)$. Also there are $\gg z/\log z$ members of $S_0$ congruent to $1\bmod 4$, by the prime number theorem in this fixed class.

Take candidate donor primes in $(Y,2Y]$ congruent to $1+2^{K+1}\bmod 2^{K+2}$. Each has $t_p=K+1$. There are $\gg Y/(2^K L)$ candidates. Delete any for which $2p$ or $2h_p$ is bad. The sharp estimate at $2p$ costs $O(Yy^{-\sigma})$. For the second test the map $p\mapsto2h_p=(p-1)/2^K$ is injective and takes values at most $2Y/2^K$. The ordinary exception estimate costs $O_M(Y/(2^K L^M))$. Both losses are negligible. Since $Y/(2^K L)=zL^2$, more than $K\pi(z)$ donors remain.

## Paying the exact totient

For every selected prime $p$ request $e_p-1$ copies of $2p$ and one coefficient $2^{j_p}h_p$. Initially all $j_p=1$, so the requests have total 2-adic valuation $\sum e_p$. The target is $e_2-1+\sum t_p$. With only $S_0$ selected, let
$$
   \Delta=\sum_{p\in S_0}(e_p-t_p)-(e_2-1).
$$
If $\Delta\le0$, increase the $j_p$ among $S_0$ to reach the target. Each can run from 1 to $t_p$, permitting every increase up to $\sum(t_p-1)$. This upper endpoint is at least $-\Delta$ because $\sum_{S_0}(e_p-1)\ge e_2-1$ for large $y$.

If $\Delta>0$, add donors until their combined $t_p-e_p$ first reaches $\Delta$. These contributions are integers in $[1,K-1]$. At most $\Delta\le K\pi(z)$ donors suffice, and the overshoot is less than $K$. Increase $j_p$ from 1 to 2 at that many of the available $p\in S_0$ congruent to 1 modulo 4. Each donor keeps $j_p=1$, so only its tested odd-part coefficient $2h_p$ is needed. For the resulting set $S$ the product of all requests is exactly $\varphi(2^{e_2})\prod_{p\in S}\varphi(p^{e_p})$.

There are $O(K^2\pi(z))=y^{\delta+o(1)}$ requests. For each $b_i$ take a fresh $q_i=1+b_id_i$ from its good candidates, requiring each $d_i$ squarefree and the $d_i$ pairwise coprime. A square prime divisor above $w$ rules out at most $O(y/w)$ choices in total. A previously used prime divisor rules out at most $y/w$, and there are $O_\theta(K^2\pi(z))$ such divisors. Previously selected $q_i$ exclude at most that many candidates. These losses are $o(y/L^2)$ since $\theta>\delta$. Every divisor prime of every $d_i$ lies in $(w,y]$, exceeds $2Y$, and has exponent at least two in $N$.

Divide $N$ by $2^{e_2}\prod_{p\in S}p^{e_p}\prod_i d_i$, then multiply by $\prod_i q_i$. The resulting integer retains the primes of the $d_i$ and has the same totient as $N$ by the product identity. Every fresh prime satisfies $y<q_i\le By\le y^{1+\delta'}$. Their combined Euler product is $1+o(1)$; the omitted tests leave an Euler product $1+o(1)$ at primes up to $z$. Above $z$, the original primes contribute at most $(1+o(1))/\delta$ by Mertens' theorem. This proves all the bounds.
