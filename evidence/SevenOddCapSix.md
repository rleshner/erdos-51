# A cap below six for any seven distinct odd prime divisors of the target

Let $L(a)$ denote the least positive integer with Euler totient $a$, for each attained positive $a$. Write $E(S)=\prod_{p\in S}p/(p-1)$ for a set of primes. Let $A$ consist of the seven smallest odd prime factors of $a$, taking all of them if there are fewer than seven. Write $T$ for its remaining odd prime factors. Set
$$
 M=E(\{3,5,7,11,13,17,19\})=\frac{323323}{110592}.
$$
Then
$$
 \frac{L(a)}{a}\le 2M\exp\!\big(E(A)(E(T)-1)\big).
$$
In particular, with at most seven distinct odd prime divisors the ratio is at most $323323/55296<5.848$. With arbitrarily many further primes it is below six whenever $E(T)\le126/125$. There is no bound on any prime exponent or on the sizes of the primes. The proof below is computer-assisted and uses exact rational arithmetic. [Verifier](verify_seven_odd_cap_six.py)

## A bound which can be applied to a prefix of the prime factors

Let $D$ be the odd prime factors of $a$. At the smallest attained dyadic height with the same odd part as $a$, take an odd preimage $n$. One may take the minimum at that height. Every even witness at the first height is twice an odd witness: if divisible by four, halving it would lower the height. Multiplying the odd witness $n$ by a suitable power of two gives an upper bound $2n/\varphi(n)$ for the least ratio at every higher height with the same odd part. [First-height reduction](ResidualTransfer.md#first-height)

Put $K=D\cap\operatorname{supp}(n)$. Every prime $q\mid n$ outside $D$ occurs exactly once. Otherwise $q\mid\varphi(n)$. Write $o(p)$ for the odd part of $p-1$, and $h(p)=v_2(p-1)$. For any $p$ occurring just once in $n$, at least one odd prime factor of $p-1$ is absent from $n$. Indeed, otherwise deleting $p$ and multiplying by $o(p)$ would give the same odd part at height $h(p)$ lower. The factors of $o(p)$ were already present after deleting $p$.

For any initial segment $A_0$ of the sorted elements of $D$, let $V(A_0)$ be the product of Euler factors from the bases in $K_0=K\cap A_0$ and from the bases $q\mid n$ outside $D$ with $o(q)$ supported on $A_0$. All such $q$ require a missing label in $A_0\setminus K_0$. Also, each $p\in K_0$ has $o(p)$ supported on $A_0$: those factors divide the target and are smaller than $p$.

If $A_0\cup B$ is a longer prefix and $K_B=K\cap B$, then
$$
 \frac{V(A_0\cup B)}{V(A_0)}\le\exp\!\big(E(A_0)(E(B)-1)\big).
$$
Indeed the new outside bases have distinct predecessors $2^k u$ with a factor in $B$ and a missing label in $A_0\cup B$. The reciprocal sum over all such integers is at most
$$
 E(A_0)(E(B)-1)-E(K_0)(E(K_B)-1).
$$
Here $\sum_{k\ge1}2^{-k}=1$ and the reciprocal sum over all positive integers supported on $S$ is $E(S)$. The extra retained bases add $\log E(K_B)\le E(K_B)-1$ to the logarithm. This proves the bound also when $B$ is empty. In particular $V(D)=n/\varphi(n)$. Proving $V(A)\le M$ therefore suffices. The selected primes of a prefix need not themselves form a first-height preimage.

## The height available for simultaneous insertions

Fix the prefix $A_0$ and a retained set $K_0$. Form
$$
 J=\prod_{\substack{p\in K_0\\\operatorname{supp}(o(p))\subseteq K_0}}p .
$$
Each factor of $J$ occurs at least twice in $n$ by the singleton deletion above. For any $U\subseteq A_0\setminus K_0$ such that $\prod_{r\in U}o(r)\mid J$, consider those outside bases counted by $V(A_0)$ for which *every* missing label dividing $o(q)$ lies in $U$. Then
$$
 \sum_{\text{these }q} h(q)\ \le\ \sum_{r\in U}h(r).
$$

To prove this, let $F\subseteq U$ be the missing labels that actually occur in the chosen group. Remove all the single bases $q$ in the group and donate the factor $\prod_{r\in F}o(r)$ from $J$. Every donor still divides the result. Insert each $r\in F$ once, then multiply by $\prod_q o(q)$. Each odd prime factor of this last product is either a newly inserted prime or belongs to $K_0$, so multiplying increases only exponents on present bases. The new totient is the old one multiplied by $2^{\sum_{r\in F}h(r)-\sum_q h(q)}$. A negative exponent would attain a lower height. This proof uses the original witness throughout, including any factors outside the prefix.

## Finite rational verification and coverage of all larger primes

For each prefix $A_0$ the verifier enumerates the subsets $K_0$ passing the predecessor-support condition. For a fixed such subset, the total geometric weight of all even predecessors supported on $\{2\}\cup A_0$ and using a missing label is $E(A_0)-E(K_0)$. Enumerate all of them up to 100,000, subtracting their reciprocal weights rounded *down* to multiples of $2^{-60}$. The nonnegative remainder $w<1$ bounds the logarithmic contribution beyond the cutoff, hence its product is at most $1/(1-w)$.

Inside the cutoff keep only prime successors not in $A_0$, using a complete Eratosthenes sieve. For each affordable $U$, sort the remaining candidates into the height-budget group above and the other candidates. For the group, a zero-one knapsack with cost $h(q)$ and gain $q/(q-1)$ bounds the product, since each base occurs at most once in the set. Include all candidates outside that group. Test maximal affordable $U$'s, taking the smallest upper bound obtained. Multiply by $E(K_0)$ and the tail factor, rounding every finite Euler-product multiplication upward. The maximum over $K_0$ bounds $V(A_0)$.

The traversal begins with the empty prefix. At a prefix of length $j<7$, the next label $r$ is tested in increasing prime order. For any completion by at most $7-j$ labels all at least $r$, the product of their Euler factors is at most $(r/(r-1))^{7-j}$. Apply the prefix extension inequality; if its resulting upper bound is at most $M$, this covers all completions starting at $r$ or above. Otherwise visit the prefix extended by $r$, then continue to the following prime. Every visited prefix, including ones that end early, satisfies the bound. For $0\le x<3$ the verifier uses $e^x\le1+x+x^2/[2(1-x/3)]$, obtained by majorizing each Taylor term after degree two geometrically.

The verifier visited respectively $1,3,6,13,21,31,34,23$ prefixes at lengths zero through seven, checked 6,094 feasible retained sets, and reached 53 as its largest next-prime test. The finite prefix bound equals $M$ only at the tuple $(3,5,7,11,13,17,19)$; this records equality in an upper estimate. It also verifies $M\exp(M/125)<3$, which gives the corollary with the tail. Run:

~~~sh
python3 verify_seven_odd_cap_six.py
~~~

## All eight-label cases except four

The same argument gives $L(a)<6a$ for every attained $a$ with eight distinct odd prime factors except possibly the following four sets:
$$
 D=\{3,5,7,11,13,17,19,r\},\qquad r\in\{23,29,31,37\}.
$$
For these exceptional sets, if $L(a)>6a$, the first attained target $b$ with the same odd part has an exactly two-member fiber $\{u,2u\}$. The support of $u$ is exactly $D$, and every prime in it repeats. In particular $v_2(b)=13$ for $r=23,31$, and $v_2(b)=14$ for $r=29,37$. This describes necessary conditions; existence of such counterexamples is open.

More generally, suppose that the eight smallest odd prime divisors of $a$ form a set $A_8$ outside those four exceptions. Then $V(A_8)\le147407/49152$. If $T_8$ consists of the remaining odd prime divisors and $E(T_8)\le10001/10000$, this gives $L(a)<6a$, regardless of their number or exponents. Indeed, $E(A_8)\le676039/221184$, the Euler product of the first eight odd primes. The prefix extension inequality gives $V(D)\le (147407/49152)\exp((676039/221184)/10000)<3$. The verifier checks the strict comparison rationally.

To verify the eight-label statements, use the same traversal with eight slots and strict screening threshold $2999/1000$. It visits $1,4,9,18,32,49,80,104,111$ prefixes at successive lengths. There are 43,524 feasible retained sets, and the largest next-prime test is 127. In addition to the four exceptions, exactly one complete tuple reaches the screening threshold: $(3,5,7,11,13,17,23,29)$. Its only estimate reaching that threshold comes from full retention and equals its Euler product $147407/49152<3$. This proves the uniform bound for the regular prefixes. Only the stated four complete tuples have any upper estimate reaching 3. For the tuples ending in 29 and 31, only $K=D$ reaches it. For the tuple ending in 23 there are two further possibilities $K=D\setminus\{19\}$ and $K=D\setminus\{23\}$; for the tuple ending in 37 there is one, $K=D\setminus\{37\}$.

Let $b$ be the first attained height with odd part $\operatorname{odd}(a)$. If $L(b)<3b$, lifting its least preimage gives $L(a)<6a$. It therefore suffices to identify every odd witness $n$ in a first-height fiber with $L(b)\ge3b$. Each odd witness must itself have ratio at least 3. Suppose one of the three proper retained cases applies and let $s$ be its single missing label. Every outside base $q$ requires $s\mid q-1$. If $o(s)$ is available from spare copies, inserting $s$ after removing those outside bases proves their total height is at most $h(s)$, by the earlier insertion argument. In increasing order their predecessors are at least $2s,4s,\ldots$. Thus
$$
 \frac n{\varphi(n)}
 \le E(D\setminus\{s\})\prod_{j=1}^{h(s)}\left(1+\frac1{2sj}\right)<3
$$
in each of the three cases. The verifier checks these three strict rational comparisons. When $s=23$, the needed donor is $o(23)=11$; 11 repeats since $o(11)=5$ is retained.

For $s=19,37$ the required donor is 9. The retained 3 must repeat. If $3^2\parallel n$, then $5^2\mid n$ by the same singleton deletion. The prime 31 cannot divide this witness: it lies outside $D$ in both cases, and the factors 3 and 5 of $o(31)$ are retained. At the original height, replacing the full factor 9 and one spare 5 by 31 preserves the totient since $\varphi(9)\cdot5=30=\varphi(31)$. Its size is $31n/45$. For both retained cases the computed upper bound for $n/b$ times $31/45$ is strictly below 3, contradicting $L(b)\ge3b$. Hence $3^3\mid n$, furnishing the donor. This argument applies even when $n$ was a different odd preimage from the minimum.

This leaves $K=D$ for every odd witness. An outside base would be a singleton with all odd predecessor labels retained and is therefore impossible. All bases in $D$ repeat, since every odd predecessor label is now retained and no prime divides its own predecessor. The odd part $d$ determines the exponents uniquely by
$$
 v_p(n)=1+v_p(d)-\sum_{q\in D}v_p(q-1)\quad(p\in D).
$$
Thus the fiber at $b$ consists of this one odd witness and its double. Conversely the unique odd witness for a given exceptional $D$ in a fiber of that form has ratio $E(D)>3$.

## The next support size and the constant

The four cases still give an unconditional upper bound for **every** target with at most eight distinct odd prime factors:
$$
  L(a)/a\le 2 E(\{3,5,7,11,13,17,19,23\})
          =676039/110592<6.113.
$$
Indeed, only the four displayed sets can reach six. In each one the first height either has a witness below three, or its unique odd witness has ratio exactly $E(D)$. Lifting that witness to the target gives at most $2E(D)$, largest for $r=23$. The hard interval for this class therefore runs only from six up to this explicit bound.

Let $P$ be the product of the primes through 19. Its ratio $P/\varphi(P)=2M$ is the exact seven-label upper bound just proved. If only finitely many primes $q$ have $q-1$ supported on primes at most 19, then for all sufficiently large $t$ every preimage of $\varphi(P^t)$ contains all prime bases of $P$. Indeed each eligible $q-1$ is supported on this list, and the total valuation they can supply at any omitted $r\mid P$ is bounded if there are finitely many of them, whereas $v_r(\varphi(P^t))\ge t-1$. This gives $L(\varphi(P^t))=P^t$. Thus any uniform **strictly smaller constant** on the seven-label class would force an open smooth shifted-prime infinitude theorem.

With eight distinct odd prime divisors, the targets already include $\varphi((23\#)^t)$ for $t\ge2$. The Euler ratio of $23\#$ exceeds six, so even a cap of six on every one of those targets would force infinitely many primes whose predecessors are 23-smooth. Neither infinitude assertion is used by the seven-label proof. [Published fixed-smoothness argument](https://erdosproblemaday.com/day/51-a-no-answer-needs-smooth-shifted-primes)
