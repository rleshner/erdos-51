# The least integer with a prescribed totient

**Robert Leshner**

A partial result on Erdős problem 51, dated 28 November 2026. For a totient $a$, write $L(a)$ for the least positive integer with Euler totient $a$. Erdős asked whether $L(a)/a$ tends to infinity on some infinite set of totients. [Problem statement](https://www.erdosproblems.com/51)

[Read the paper (PDF)](Erdos51Progress.pdf) · [LaTeX source](Erdos51Progress.tex) · [Standalone Lean file](Erdos51Progress.lean)

The [21 October report](https://erdosproblemaday.com/day/51-a-no-answer-needs-smooth-shifted-primes) gave an eight-prime least witness. Two exact extensions of its nine-element fiber yield

$$
\frac{L(154783809649342591634564440506368)}{154783809649342591634564440506368}
=\frac{316529106053289771704124156440865}{154783809649342591634564440506368}
=2.044975548607929975\ldots .
$$

The two new primes are $12{,}658{,}967$ and $687{,}830{,}867$. For this particular seed their unordered pair is the unique maximizer over all squarefree extensions by two distinct fresh primes. Lean proves the exact endpoint and all nine preimages. A separate exhaustive calculation establishes optimality on that family. [Computational proof and full replay](computation/README.md)

The paper also gives an infinite repeated-prime family with exactly two preimages, a sufficient criterion for an unbounded chain, and a reduction of a universal cap to one weight on the prime factors of a least preimage. A first-crossing estimate controls newly acquired excess weight. An explicit example shows why inherited excess still requires an additional argument. Neither direction of the original question is settled. [Written analysis and arithmetic checks](evidence/README.md)

## Reproduce the results

From the repository root, the quick fiber check uses only the Python 3.8+ standard library.

~~~sh
python3 -IB verify_fibers.py
~~~

With [elan](https://lean-lang.org/install/) available, the toolchain and manifest select Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. In a fresh clone run

~~~sh
lake exe cache get
lake env lean Erdos51Progress.lean
~~~

The single Lean file has 61 public theorems in the namespace `Erdos51Progress`. All 61 report only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The main declarations include `two_block_fiber`, `two_block_least`, `single_prime_family`, `exact_fiber_of_weighted_predecessor_test`, `ordinary_supplier_descent`, and `four_on_powers_of_210_iff`. The paper gives the hypotheses in mathematical notation.

To replay the two-prime maximum from scratch with Python and a C++17 compiler, run

~~~sh
python3 -B computation/replay.py
~~~

To build the PDF, run the following from the repository root with Tectonic.

~~~sh
tectonic Erdos51Progress.tex
~~~

Robert Leshner directed this project. OpenAI Codex agents developed and reviewed the project mathematics, assembled the manuscript and formal companion, and ran the checks. The analytic arguments are contributed for mathematical review. The fixed-seed propagation theorem is due to Erdős, and the October report supplies the seed and an earlier fixed-smoothness obstruction. [Erdős, proof of Theorem 4](https://www.renyi.hu/~p_erdos/1958-18.pdf) · [October report and verification archive](https://github.com/pw/erdosproblemaday-verification/tree/main/51/barrier-and-anatomy)
