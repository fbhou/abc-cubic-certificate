# Certificate for the cubic abc inequality

Programs, integer table and run log accompanying the paper

> Quanxi Ju, *A constant-free cubic abc inequality from absolute spectral height inequalities* (2026).

The paper uses the absolute spectral height inequalities of OpenAI's preprint
*Absolute spectral height inequalities on the projective line* (December 14, 2026) and the local
computations of two companion preprints to prove that every triple of coprime positive integers with
a + b = c satisfies c < rad(abc)^3. The programs here certify the numerical inequalities and the
finite searches used in the proof. They do **not** check the cited results, the local lemmas, or the
mathematical reduction to the finite search; see Remark 1.2 of the paper.

## Contents

| File | Role | Paper |
|---|---|---|
| `bounds.py` | Exact rational helpers: spectral cost, local bounds, interval logarithms | §§3–5 |
| `comparison_a.py` | Comparison A (dihedral cover + cyclic cover of degree 12) | §§7–8 |
| `certificate.py` | Checks comparisons B, C, D, the large-height contradiction, and regenerates/compares `bounds.inc` | §§5–8 |
| `bounds.inc` | Integer lower bounds for E_{i,p} (unit 10^-6), also printed in Appendix A | §9, App. A |
| `sieve.cpp` | Exhaustive search for 2^64 ≤ c < 2^1200 (continued fractions, 2-D lattices, trial division) | §9 |
| `small.cpp` | Independent enumeration for c < 2^64 | §10 |
| `selftest.cpp` | Regression test of the geometric recovery against brute force | §11.1 |
| `verification.txt` | Output of the recorded runs | §11, App. B |
| `paper/` | LaTeX source and PDF of the paper | |

## Reproducing

Python 3.9+ (standard library only), a C++17 compiler with 128-bit integers and GCC-compatible bit
operations, and GMP with its C++ interface.

```sh
python certificate.py
g++ -std=c++17 -O3 small.cpp -o small
g++ -std=c++17 -O3 selftest.cpp -lgmpxx -lgmp -o selftest
g++ -std=c++17 -O3 sieve.cpp -lgmpxx -lgmp -o sieve
./small
./selftest
./sieve        # or ./sieve 1 ... ./sieve 5 for a single height range
```

Expected results:

- `certificate.py` ends with `Cubic analytical certificate and finite table passed.` and exits with code 0.
  Use `python certificate.py --generate` only to rewrite `bounds.inc`.
- `small` reports 9 hits in the 8-bit positive control and 0 hits in the 49-bit and 64-bit searches.
- `selftest` reports 156,000 cases with zero misses.
- `sieve` prints one line per height range; every line must end with `unresolved 0`, and the exit code must be 0.
  The counts are branch steps, not numbers of distinct triples.

The recorded runs (`verification.txt`) used Windows, Python 3.9.13, g++ 13.2.0 (MinGW-w64) and GMP; the
search and the self-test were also compiled with `-ftrapv`. All decisive comparisons use integer or
rational arithmetic. A reviewer independently reproduced all runs on Linux (Python 3.12, g++ 14.2, GMP)
with identical counts.

## Changelog

- **v4 (2026-12-18).** Explicit column-operation matrices in Lemma 4.1; integral-row pivot
  $m_{\mathrm{int}} = m_{\mathrm{prim}} + \min_j v(\lambda_{i,j}^{\mathrm{int}})$ introduced in
  Section 5.4 and used in Lemma 5.3; Corollary 6.3 ($c \ge 2^{1064}$) added and verified in
  `certificate.py`; all printed bounds in `bounds.py`, `comparison_a.py`, `certificate.py` and
  Appendix B now use exact rational directed rounding (`Frobenius >= 0.3845576432`, etc.).
  `bounds.inc` and all C++ search programs are unchanged.
- **v3 (2026-12-18).** Final editorial polish of the manuscript (introduction wording, removal of
  draft/version language, precision fixes in Sections 4–5, consistent `amsart` table layout). Code and
  `bounds.inc` unchanged.
- **v2 (2026-12-18).** Lemma 4.5 corrected (a_2 = min{-1, 2δ-2} for m > 0; the bounds (4.4) and all
  numbers are unchanged); explicit third-layer estimate in Lemma 4.1; `certificate.py` now includes M/2
  in the stability check of comparison A and asserts that every raw bound is nonnegative before
  flooring. Output and `bounds.inc` unchanged.
- **v1 (2026-12-18).** Initial version.

## Use of AI

The research, programs and computations were carried out with GPT-6.3 Astra; the English paper was
prepared with Antigravity (Claude Opus 5.5, with final editing in Gemini 4 Neon). The author has not
personally checked the arguments or the computations. Independent review is welcome — please open an
issue.

## License

MIT, see `LICENSE`.
