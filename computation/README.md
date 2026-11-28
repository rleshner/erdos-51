# Replaying the two-prime maximum

Let $n_0=3\cdot5\cdot17\cdot47\cdot347\cdot1187\cdot1367\cdot5387$ and $a_0=\varphi(n_0)$. For all unordered pairs of distinct primes $p,r$ with $p\nmid n_0$ and $r\nmid n_0$, the maximum of $L(a_0(p-1)(r-1))/(a_0(p-1)(r-1))$ is attained uniquely at $\{12658967,687830867\}$. The eight-prime seed comes from the October 21, 2026 working report. [Published seed](https://erdosproblemaday.com/day/51-a-no-answer-needs-smooth-shifted-primes)

Run the following command from this directory with Python 3.8 or later and a C++17 compiler named `c++` that supports unsigned 128-bit integers, such as GCC or Clang. The programs use the Python standard library. The native sieve uses about 400 MB of memory. The replay builds its executable, regenerates the records and checks both survivor-file SHA-256 digests in a temporary directory.

```sh
python3 -B replay.py
```

The first sieve covers 1,557,768 eligible odd smaller primes through 24,860,398. The native sieve covers 34,097,262 possible larger primes from 24,860,399 through 687,830,866. Arithmetic comparisons and the small-prime cases also cover all primes outside these intervals. The final line identifies the unique maximizing unordered pair. [Proof of the reductions](proof.md)

For a shorter check, the following command verifies the 77 exceptional single-prime minima, the 37 remaining two-prime minima and the maximizing endpoint using the supplied JSON records and an independent branch-and-bound solver. The full replay above regenerates the lists of exceptions.

```sh
python3 -B crosscheck.py
```

The search, native sieve and certificate data are adapted from the project's `certificates/two-fresh-primes` computations. The independent solver comes from the project's `least_preimage.py` and `verify_marker_gains.py`. The three JSON files contain the original reference records, against which the replay compares the freshly computed records.
