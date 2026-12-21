# External Spectral Input and Normalization

This note records the correspondence between [ABC3/TwelveH.lean](ABC3/TwelveH.lean) and OpenAI's
preprint [*Absolute spectral height inequalities on the projective line*](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
(December 14, 2026). All logarithms below are natural.

## Review Boundary

The Lean main theorem takes `ABC3.Twelve.H.SpectralInequality` as a proposition parameter. It
asserts that for every finite totally complex Galois number field $E/\mathbf{Q}$ and every valid
coefficient-field embedding datum $C$, there exist normalized finite-place completions $W$ such that
`H.volumeForm C W` holds. The comparison is universally quantified over order schedules, marks,
metrics, flags, finite supports, and local bases; its left-hand side is written in terms of local
volumes, and it makes no reference to $a, b, c$, radicals, the five source tables, or any search
range.

This is the specialization of Theorem 10.2 (independent orders) together with Lemma 10.3 (change of
local coefficient field). The project treats this specialization as its external input and does not
construct period rings or derive Theorem 10.2 inside Lean. Inside Lean,
`H.SpectralInequality.orders` deduces the minorant form `H.IndependentOrders` from `H.volumeForm`,
and all downstream concrete estimates operate on `IndependentOrders`.

## Embeddings, Flags, and Marks

[ABC3/TwelvePlaces.lean](ABC3/TwelvePlaces.lean) records a tower $F \subseteq L \subseteq E$ with
$F$ totally real of degree $2$ and $[L : F] = 2$, yielding four labels (two above each real
embedding of $F$). In the application, $L = \mathbf{Q}(\zeta_{12})$ and
$F = \mathbf{Q}(\zeta_{12} + \zeta_{12}^{-1}) = \mathbf{Q}(\sqrt{3})$.

Both labels above the same real embedding share the same mark row $P$ and order profile. For an
automorphism $g \in \operatorname{Gal}(E/\mathbf{Q})$, the line entering the height and stability
conditions is $g^{-1}[P]$. `Marks.good` checks the archimedean height upper bound for all $g$ with
matching restriction to $F$. Local basis rows lie in $L$, are integral, and have unit wedge product;
positive-weight flags are proportional to the first basis row, while zero-weight flags do not affect
the local volume.

The archimedean metric uses the split matrix

$$Q_z = \begin{pmatrix} 1 & z \\ 1 & z^{-1} \end{pmatrix}, \qquad \|x\|_\sigma = |\det \sigma Q_z|^{1/2}\,\|x(\sigma Q_z)^{-1}\|_2.$$

The determinant factor normalizes the Hermitian metric, `metricCompatible` requires complex
conjugation to send $z$ to $z^{-1}$, and `primitivePair` ensures flag heights have no finite-place
terms.

Let $M$ be the total integral of the order profile over both real embeddings with respect to
$dR = du/u^2$. Averaged over $\operatorname{Gal}(E/\mathbf{Q})$, the marks carry total mass $M/2$.
The formalization uses the stronger sufficient stability condition `Flags.robust`: even assigning
the full mark mass $M/2$ to any single line keeps its share at most half the total mass. Stability
for our flag choices is proved in [`admissible36`](ABC3/TwelveTransfer.lean).

## Finite Places

`Completion` normalizes the additive valuation by $V(p) = 1$. Setting

$$w(v, p) = -\log |p|_v, \qquad n_v \log p = w(v, p) / [E : \mathbf{Q}],$$

`sum_weights` in [ABC3/TwelveGeometry.lean](ABC3/TwelveGeometry.lean) follows from the product
formula. When a common lower bound $r_p$ holds across all $v \mid p$, the normalized finite sum
simplifies to $\sum_p r_p \log p$.

`Orbit` and [ABC3/Slot.lean](ABC3/Slot.lean) axiomatize the period-ring properties needed from the
preprint (integral components, evaluation, kernel generator, algebraic lift, and bracket elements).
Two labels lie on a common component when their residue embeddings agree up to the corresponding
Frobenius power. At frequency lag $p^s$ ($s > 0$), the contact relative to the high slot is $1/e_p$;
at equal frequency ($s = 0$), it is the valuation of the difference of two images of the uniformizer.
The local different exponent sums over all other embeddings in the same component. The required
ramification indices $e_p$ and contacts for $\mathbf{Q}(\zeta_{12})$ are proved in
[ABC3/TwelvePlaces.lean](ABC3/TwelvePlaces.lean) and
[ABC3/TwelveContact.lean](ABC3/TwelveContact.lean) (in particular, at $p = 2$, equal-frequency
contact is $1$ and distinct-frequency contact is $1/2$).

In the local formula summed over $[1, p)$, a frequency $z = p^s u$ carries pivot scaling $p^{-s}$,
matching $p^{-s} du/u^2 = dz/z^2$. `H.tests` requires actual slot readings at every layer while
retaining only the first-layer vanishing conditions of earlier slots (dropping higher-layer earlier
conditions enlarges the input space, so any lower bound remains valid for the original pivots).
`H.pays` checks a common piecewise minorant across both labels at all rational frequencies. In
`volumeForm`, `measuredAt` provides integrable, almost-everywhere continuous densities (extended by
zero outside each strip) realized at every rational frequency by actual slot readings. Inside Lean,
`Piece.regular_density`, `rational_mono`, and `minorant` pass from rational-frequency bounds to
`2 * A ≤ fullVolume D g`.

Whereas the preprint states local bounds for primitive mark rows, this formalization permits
integral mark rows with common content: factoring out a common scalar adds its valuation to every
pivot while preserving earlier vanishing conditions, moving the finite-height contribution to the
left-hand side of the comparison.

Writing $V_v, C_v, D_v$ for the volume, unordered contact sum, and local different sum over $L$,
the relative local gain is

$$\frac{1}{4}\left(V_v - \frac{C_v}{2} - \frac{D_v}{4}\right).$$

Multiplying the inequality by $2$ and averaging over each pair of labels yields the formula in
`H.localTest`:

$$r_p \le A - \tfrac{1}{2}\,\mathrm{contacts} - \tfrac{1}{4}\,\mathrm{different} - 2 w\,h_\infty(\alpha_v),$$

where $A$ bounds $V_v/2$ from below, `contacts` and `different` represent $C_v/2$ and $D_v/2$, and
$w$ is weighted by $\log p$. `H.volumeForm` allows a finite prime superset $S \supseteq \mathrm{seed}$
covering the finite support of actual gains, finite contents, and flag weights.

## Infinite Places

Because the order schedule depends only on the restriction to the totally real field $F$, the order
profile itself serves as envelope. Within a fixed automorphism, strips sharing the same mark are
grouped together; on the real-line placement (`D`), conjugate pairs for the same mark are also
grouped.

[ABC3/TwelveSpectrum.lean](ABC3/TwelveSpectrum.lean) uses reciprocal frequency coordinates with
direct kernel $1/|s - t|$ and reflected kernel $1/(s + t)$, taking negative sign on same-group cross
terms and positive sign otherwise, with diagonal constant $\gamma + \log(2\pi)$ (and factor $1/2$ on
same-strip reflections). After multiplying by $2$ and averaging over embeddings, each real embedding
contributes with factor $1/4$. Endpoint integrals, directed bounds on $\gamma + \log(2\pi)$, and
energy caps are verified in [ABC3/TwelveEnergy.lean](ABC3/TwelveEnergy.lean).
