# Formalization and Certificates for the Cubic abc Inequality

Lean 4 formalization, manuscript, and verification archives accompanying

> Quanxi Ju, *The Inequality $c < \operatorname{rad}(abc)^3$ for All $abc$-Triples* (Hexagon preprint `hexagon:2612.03879`, 2026).

Using the degree-two independent-orders specialization of OpenAI's preprint
*Absolute spectral height inequalities on the projective line* (December 14, 2026), we prove that
every triple of coprime positive integers with $a + b = c$ satisfies $c < \operatorname{rad}(abc)^3$,
with no multiplicative constant.

## Lean 4 Formalization (`v2`, in `lean/`)

The streamlined v2 proof (`c < 2^36`, `2^36 <= c < 2^215`, `c >= 2^215`) is formally verified in
Lean 4.36.0 and Mathlib 4.36.0 under [`lean/`](lean/):

- **Main theorem**: [`ABC3.abc_cubic`](lean/ABC3/Cubic.lean) (and real-power version `ABC3.abc_cubic_real`).
- **External spectral interface**: [`ABC3.Twelve.H.SpectralInequality`](lean/ABC3/TwelveH.lean) — documented line by line in [`lean/SPECTRAL.md`](lean/SPECTRAL.md).
- **Proof & module index**: [`lean/PROOF.md`](lean/PROOF.md) and [`lean/README.md`](lean/README.md).
- **Archived verification logs**: [`lean/Build.log`](lean/Build.log) and [`lean/Audit.log`](lean/Audit.log).
- **Manuscript (`v2`)**: [`paper/main.tex`](paper/main.tex) and [`paper/main.pdf`](paper/main.pdf).

Quick reproduction from `lean/` (see [`lean/README.md`](lean/README.md) for full instructions):

```sh
cd lean
lake exe cache get
lake build
python3 -B verify.py --packages .lake/packages --out .lake/build/lib/lean --audit-only
```

An optional C++17/GMP helper (`python3 -B tools/rebuild_middle.py`) independently regenerates the 27
middle-range Lean certificate files and compares them verbatim against the archived sources.

## Archived `v1` Certificate Programs (Repository Root & Tag `v1`)

To preserve backward compatibility with `hexagon:2612.03879v1` (whose exact manuscript and programs
are also archived under git tag `v1`), the earlier Python/C++ verification suite remains at the
repository root:

| File | Role (`v1`) |
|---|---|
| `bounds.py`, `comparison_a.py`, `certificate.py` | Exact rational spectral checks and `bounds.inc` generator/verifier |
| `bounds.inc` | Certified integer table for $E_{i,p}$ (unit $10^{-6}$) |
| `sieve.cpp`, `small.cpp`, `selftest.cpp` | Exhaustive searches for $c < 2^{64}$ and $2^{64} \le c < 2^{1200}$, plus geometry regression test |
| `verification.txt` | Recorded `v1` run logs |

## Use of AI

The mathematical derivations and Lean 4 formalization (as well as the earlier `v1` verification
programs) were carried out with GPT-6.3 Astra; the English manuscripts, independent verification
runs, and repository organization were prepared with Antigravity (Claude Opus 5.5 and Gemini 4 Neon).
The author has not personally checked the mathematical arguments or formalization line by line.
Independent review of the external spectral interface (`lean/ABC3/TwelveH.lean` and
`lean/SPECTRAL.md`) is welcome — please open an issue.

## License

[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE).
