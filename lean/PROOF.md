# Proof Index for the Cubic abc Formalization

Throughout, let $R = \operatorname{rad}(abc)$, $0 < a \le b$, $a + b = c$, and $h = \log_2 c$.
[Cubic.lean](ABC3/Cubic.lean) removes the ordering $a \le b$ at the end. A counterexample satisfies
$3\log_2 R \le h$.

## 1. Low Range ($c < 2^{36}$)

[Small.lean](ABC3/Small.lean) orders the three summands by their radicals $r \le t \le v$. If
$c < 2^{36}$ and $c^2 \ge R^5$, then

$$rt^2 \le rtv \le 21618, \qquad r \le 27.$$

[Support.lean](ABC3/Support.lean) proves completeness of the enumeration of positive integers below
$2^{36}$ having a prescribed prime support. Given summands of radicals $r$ and $t$, the third term
must be their sum or positive difference. [Primorial.lean](ABC3/Primorial.lean) provides the
divisibility test for radical support, and [Below36.lean](ABC3/Below36.lean) merges the seven
partitioned kernel checks (`Pairs36_0`–`Pairs36_6`), proving $c^2 < R^5$ unconditionally (with no
spectral input). [Good.cubic](ABC3/CubicTail.lean) converts $c^2 < R^5$ to $c < R^3$.

## 2. From the Spectral Interface to Five Inequalities

The external spectral interface is documented in [SPECTRAL.md](SPECTRAL.md). Twelfth roots of unity
and homogeneous cover coordinates are constructed in [TwelveFields.lean](ABC3/TwelveFields.lean):
cyclic placements solve $X^{12} = u,\; Y^{12} = v$, while dihedral placements solve

$$(X^6 + Y^6)^2 = 4v, \qquad (X^6 - Y^6)^2 = 4u.$$

The [five placements](ABC3/TwelveTests.lean) are listed below, where $i$ indexes the
[40-cell angle grid](ABC3/Angle.lean) for $a/c \in (0, 1/2]$:

| Row | Cover | $(u, v)$ | Measured term(s) | Profile | Angle cells |
|---|---|---|---|---|---|
| `B` | Cyclic | $(a, c)$ | $b$ | Profile 1 | $0 \le i < 40$ |
| `C` | Cyclic | $(-a, b)$ | $c$ | Profile 1 | $0 \le i < 40$ |
| `X` | Dihedral | $(b, c)$ | $b, c$ equally | Profile 1 | $0 \le i < 40$ |
| `S` | Cyclic | $(a, c)$ | $b$ | Profile 2 | $5 \le i < 40$ |
| `D` | Dihedral | $(-a, b)$ | $a, b$ equally | Profile 2 | $5 \le i < 40$ |

[TwelveBands.lean](ABC3/TwelveBands.lean) defines the two profiles (12 strips and 9 strips) on the
rational grid of step $1/200$ over the two real-embedding indices $j \in \{1, 5\}$. Near frequency
$6$ on the first real embedding, the order rises to $2$ and $3$ on symmetric subintervals of
half-widths $(2.30, 1.18)$ and $(2.85, 1.92)$. Auxiliary Padé marks are supported by
[Interpolation.lean](ABC3/Interpolation.lean), [Pade.lean](ABC3/Pade.lean), and
[NoCommon.lean](ABC3/NoCommon.lean).

- [TwelveGeometry.lean](ABC3/TwelveGeometry.lean) proves the product formula, single-line mass
  control, and archimedean height transformations; [TwelveTransfer.lean](ABC3/TwelveTransfer.lean)
  verifies stability (`admissible36`) and the hypotheses of the spectral comparison.
- [TwelvePlacement.lean](ABC3/TwelvePlacement.lean) classifies all finite places into shifted,
  low-depth, pole, and absent-unit cases; $p = 2$ square-root and odd-unit details live in
  [TwelveCyclicTwo.lean](ABC3/TwelveCyclicTwo.lean) and [TwelveUnit.lean](ABC3/TwelveUnit.lean).
- [TwelveOrdinary.lean](ABC3/TwelveOrdinary.lean) handles $p \ge 5$, and
  [TwelveCards.lean](ABC3/TwelveCards.lean) encodes 30 Frobenius compensation witnesses whose
  shared-cofactor polynomial congruences and strip overlaps are verified in
  [TwelveVoucher.lean](ABC3/TwelveVoucher.lean).
- [TwelveSheet.lean](ABC3/TwelveSheet.lean) and [TwelveDirectory.lean](ABC3/TwelveDirectory.lean)
  organize 416 local vouchers for $p \in \{2, 3\}$ covering every profile, prime, leg, and
  multiplicity $1 \le m \le 120$ (using piecewise chord integrals for shifted regions and layered
  bounds for zero-weight rows). [TwelveFunding.lean](ABC3/TwelveFunding.lean) and
  [TwelveBeyond.lean](ABC3/TwelveBeyond.lean) prove anchor extensions, the entire tail $m > 120$,
  and the absent-prime case.
- [TwelveArch.lean](ABC3/TwelveArch.lean) and [TwelveEnergy.lean](ABC3/TwelveEnergy.lean) bound the
  archimedean heights and energies via rational root enclosures, Jacobi endpoint bounds, circle
  modulus bounds, and directed logarithms. [TwelveCost.lean](ABC3/TwelveCost.lean) sums scalar
  contacts and different terms, while [TwelveExpense.lean](ABC3/TwelveExpense.lean) deducts
  Frobenius bonuses and accounts for the $p = 3$ reserve ($64000/10^6$ or $121000/10^6$).

[TwelveClosed.lean](ABC3/TwelveClosed.lean) (`ABC3.Twelve.bounds`) deduces that for $h \ge 36$ and
every applicable placement $\tau$ in cell $i$,

$$\sum_{x \in \{a, b, c\}} \sum_{p \mid x} G_{\tau, x}\bigl(p, m_p(x)\bigr)\log_2 p \le F_{\tau, i} + 295 + d_\tau h,$$

with integer coefficients in [TwelveRows.lean](ABC3/TwelveRows.lean) at scale $10^6$, drifts
$d_\tau \in \{-69181, -93257\}$, and directed-rounding margin $295$.

## 3. Middle-Range Certificates ($2^{36} \le c < 2^{215}$)

The middle range is the Cartesian product of $[36, 51]$ and $[51, 215]$ with 13 ratio intervals
formed from the 40 angle cells at boundaries

```text
0, 4, 5, 6, 7, 8, 9, 10, 12, 15, 19, 24, 32, 40
```

[SievePanels.lean](ABC3/SievePanels.lean) verifies endpoints, applicability, and fees;
[SieveEarly.lean](ABC3/SieveEarly.lean) restricts the first two groups (cells $0$–$4$) to `B`, `C`,
`X` and their combinations; [SieveComplete.lean](ABC3/SieveComplete.lean) unites all 13 ratio groups.

### Balanced Pricing and Directed Rounding

[SieveModel.lean](ABC3/SieveModel.lean) and [SieveFactors.lean](ABC3/SieveFactors.lean) record prime
factorizations, pairwise coprimality, and parity ($2 \mid abc$). Each instruction selects one of 451
price tickets built from nonnegative combinations $(G, F, d)$ of the five source rows (absorbing
$+295$ into $F$), a radical surcharge $W \ge 0$, and multiplicity prices $(s_a, s_b, s_c)$. Writing
$\ell_b = \log_2(c/b)$ and using $3\log_2 R \le h$ yields

$$3\sum_{x, p}\bigl(G_x(p, m) + W - s_x m\bigr)\log_2 p + 3s_a\log_2 a + (3s_b + 3s_c - 3d - W)h \le 3F + 3s_b\ell_b$$

([SieveBalance.lean](ABC3/SieveBalance.lean), [SieveLine.lean](ABC3/SieveLine.lean)). Heights use
units of $1/2048$ bit, coefficients are packed in offset 24-bit fields, and prime logarithms up to
$p = 293$ are bracketed by integer power inequalities ([SieveRow.lean](ABC3/SieveRow.lean),
[SieveKits.lean](ABC3/SieveKits.lean)).

### Branching and Lattice Recovery

A `branch` step picks a multiplicity $q \le r$, certifies via a frontier prime that no larger
unassigned prime can occur on a leg ([SieveFrontier.lean](ABC3/SieveFrontier.lean),
[SieveChoice.lean](ABC3/SieveChoice.lean)), and branches over eligible primes up to $293$.

When known prime-power divisors $A \mid a$, $B \mid b$, $C \mid c$ satisfy $2ac < D := ABC$, the
lattice step starts from a witness $v$ with $A \mid v$, $B \mid v + C$ and initial columns
$(AB, 0), (-v, C)$. Alternating-sign Euclidean steps maintain consecutive absolute coordinates
$(u, y), (v, z)$ with $D = uz + vy$, $D \mid uc - ya$ (positive column), $D \mid uc + ya$ (negative
column), and invariant $fay < D$ ($f = 1$ positive, $f = 2$ negative). Whenever $fuc < D$, a
negative column is impossible and a positive column forces $u = a, y = c$; otherwise $2ac < D$ and
$uz \le D$ imply the invariant for the next column ([SieveColumns.lean](ABC3/SieveColumns.lean),
[SieveLattice.lean](ABC3/SieveLattice.lean)).

Each recovered candidate is tested with $P = \prod_{p \le 4096} p$ ([SievePrim.lean](ABC3/SievePrim.lean)):
letting $g = \gcd(x, P)$, we have $g \mid \operatorname{rad}(x)$, and if $x \nmid g^{215}$ then
$x < 2^{215}$ implies a prime factor above $4096$, giving $\operatorname{rad}(x) \ge 4096g$
([SieveRadical.lean](ABC3/SieveRadical.lean)).

### Stack Machine and Replay

[SieveRun.lean](ABC3/SieveRun.lean) defines six instructions (`dismiss`, `trim`, `bisect`, `branch`,
`inspect`, `clip`). [SieveStep.lean](ABC3/SieveStep.lean) and [SieveSound.lean](ABC3/SieveSound.lean)
prove that valid steps and replays preserve any counterexample. The 26 sector certificates total
204,860 instructions in 583 replay blocks, each ending at the empty stack `[]` and checked by kernel
reduction.

## 4. Infinite Tail ($c \ge 2^{215}$)

[TwelveHigh.lean](ABC3/TwelveHigh.lean) combines `B`, `C`, `X` with integer weights
$(227529, 227529, 544942)$ and splits into $2^{24}a \le c$ and $c \le 2^{24}a$. After adding the
radical surcharge and using $3\log_2 R \le h$, the net bit-slope is negative and the required
prime-power excess of each large summand is charged via the clipping lemma in
[Saturation.lean](ABC3/Saturation.lean). The two integer tail certificates live in
[TwelveTail0.lean](ABC3/TwelveTail0.lean) and [TwelveTail1.lean](ABC3/TwelveTail1.lean), and
[CubicTail.lean](ABC3/CubicTail.lean) closes $h \ge 215$.
