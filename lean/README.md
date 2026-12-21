# Lean 4 Formalization of the Cubic abc Inequality

This directory contains the Lean 4.36.0 / Mathlib 4.36.0 formalization accompanying

> Quanxi Ju, *The Inequality $c < \operatorname{rad}(abc)^3$ for All $abc$-Triples* (v2, December 2026).

The top-level theorem in [ABC3/Cubic.lean](ABC3/Cubic.lean) is `ABC3.abc_cubic`: for all natural
numbers $a, b, c$ with $a > 0$, $b > 0$, $a + b = c$, and $\gcd(a, b) = 1$, assuming the single
external spectral hypothesis below,

$$c < \operatorname{rad}(abc)^3.$$

The radical is Mathlib's `UniqueFactorizationMonoid.radical`. The real-power statement is
`ABC3.abc_cubic_real`, and the explicitly quantified natural-number statement is `ABC3.cubic_claim`.

## External Mathematical Input

The sole external mathematical hypothesis is the proposition parameter
[`ABC3.Twelve.H.SpectralInequality`](ABC3/TwelveH.lean), encoding the degree-two independent-orders
specialization of Theorem 10.2 and Lemma 10.3 of OpenAI's preprint
[*Absolute spectral height inequalities on the projective line*](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
(December 14, 2026).

This theorem is conditional on `SpectralInequality`: the spectral height theorem itself, the
construction of its period rings, and the match between the general statement of the preprint and
this specialization lie outside the formalization boundary. See [SPECTRAL.md](SPECTRAL.md) for a
line-by-line normalization guide intended for independent mathematical review. Everything downstream
of `SpectralInequality`—rational-frequency minorants, degree-12 covers, Padé marks, local
estimates, Frobenius compensation, bad-prime vouchers, archimedean bounds, finite checks, and the
infinite tail—is formally proved inside Lean.

## Reading Guide

| Result | Module | Summary |
|---|---|---|
| `ABC3.below36` | [ABC3/Below36.lean](ABC3/Below36.lean) | Unconditional proof of $c^2 < R^5$ (hence $c < R^3$) for $c < 2^{36}$ |
| `ABC3.Twelve.bounds` | [ABC3/TwelveClosed.lean](ABC3/TwelveClosed.lean) | Derives five certified degree-12 spectral inequalities for $c \ge 2^{36}$ |
| `ABC3.Sieve.complete` | [ABC3/SieveComplete.lean](ABC3/SieveComplete.lean) | Excludes $2^{36} \le c < 2^{215}$ via 26 sectors (583 replay blocks, 204,860 instructions) |
| `ABC3.Twelve.upper` | [ABC3/TwelveHigh.lean](ABC3/TwelveHigh.lean) | Excludes $c \ge 2^{215}$ analytically from a single nonnegative mix of placements `B`, `C`, `X` |
| `ABC3.abc_cubic` | [ABC3/Cubic.lean](ABC3/Cubic.lean) | Combines the three ranges and removes the ordering $a \le b$ |

See [PROOF.md](PROOF.md) for the mathematical and algorithmic index of the modules, [Build.log](Build.log)
for per-module compiler timings, and [Audit.log](Audit.log) for the axiom audit output.

## Reproducing

Requires **Lean 4.36.0** and **Mathlib 4.36.0** (pinned in [lean-toolchain](lean-toolchain),
[lakefile.toml](lakefile.toml), and [lake-manifest.json](lake-manifest.json)). All integer tables,
interval bounds, and replay streams are embedded in the Lean files; verification requires no C++
compiler or external solver.

### Option 1: Standard Lake build

```sh
lake exe cache get
lake build
python3 -B verify.py --packages .lake/packages --out .lake/build/lib/lean --audit-only
```

### Option 2: Direct build and axiom audit with `verify.py`

If you already have a matching Lean 4.36.0 executable and prebuilt Mathlib 4.36.0 packages directory:

```sh
python3 -B verify.py --lean /path/to/lean --packages /path/to/.lake/packages --out .build --jobs 4
```

`--resume` reuses up-to-date `.olean` files, `--audit-only` re-runs [Audit.lean](Audit.lean) alone,
and `--memory` controls Lean's per-process `-M` limit (default 4500 MB; numerical replay modules
require significant memory and CPU time). `Audit.lean` prints the full definitions of the external
interface and main claims and verifies via `#print axioms` that every public theorem depends only on
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). If declarations are changed,
regenerate `Audit.lean` with `python3 -B audit_names.py`.

### Optional: Regenerating the middle-range certificates

```sh
python3 -B tools/rebuild_middle.py
```

Requires a C++17 compiler (`g++`) and GMP (`-lgmpxx -lgmp`). It independently regenerates the 27
middle-range Lean data files (`SieveBook.lean` and `SieveCase0_0.lean`–`SieveCase1_12.lean`) and
compares them verbatim against the archived sources. Its output is not part of the trusted base:
validity is established solely by the Lean kernel and the soundness theorems in `ABC3/SieveSound.lean`.

## License

[MIT + NO CLAUDE License (MITNC-1.0)](../LICENSE).
