# Sharp coreset exponents on the real and complex projective planes

This standalone Lean package proves Theorems 1, 2 and 7 and the full two-radius incidence bound of Lemma 3 in the frozen manuscript. Start with the seven unconditional conclusions at the end of **ProjectiveChallenge.lean**. Their proofs are in **SharpIncidence.lean**. The application uses simultaneous emissions.

| Worst-case exponent | Real | Complex |
|---|---:|---:|
| Projective farthest distance, minimum absolute overlap and affine distance | 3/2 | 3 |
| Separated flags | 3/2 | 3 |
| Minimum squared overlap, on all queries or on zero minima alone | 3/4 | 3/2 |

An exponent $p$ means a worst-case count of $\varepsilon^{-p+o(1)}$. For every fixed positive slack, the two power bounds hold at **every sufficiently small tolerance**. No constant at the endpoint is asserted. For complex qutrits, minimum Born probability therefore requires $\varepsilon^{-3/2+o(1)}$ retained settings in the worst case. The quantity counted is the size of one subset of the original observations that works for every query. It gives no bound on the information content of a physical system or the number of repetitions of a measurement.

## What closes the upper bound

A violation produces a family with controlled occupancy across scales. The occupied counts have a logarithmic profile. A finite chain argument finds a base and a starting radius whose profile forces a strict positive margin for **every** intermediate radius. The finite lattice estimate selects one of those radii and forces the opposite inequality. The final contradiction is in `Projective.sharp_incidence`.

The proof of `WideIncidence` allows arbitrary fixed positive coordinate, shift and residual constants. The occupancy multiplier $J$ counts indices, so it handles repeated flags. Both the scale and $J$ are quantified after the uniform constant. The applications need only the two fixed-constant versions `real_incidence` and `complex_incidence`.

## Reading the result

Start with ProjectiveChallenge.lean. It imports only Mathlib. Each cost is minimized, so farthest distance enters with a minus sign. A single subset of the original finite catalogue must work for every query. Repetitions and changes of scalar phase do not change any cost. In the affine formulation a common offset is subtracted for each query. The input box is the product of unit balls in the scalar field. The amplitude bound is separate from the additive probability bound. A squared tolerance at zero does not suffice to control a positive minimum.

The hard input may depend on the tolerance. The upper estimate holds for every finite nonempty input at that tolerance.

| Manuscript | Compared declarations in Projective | Scope |
|---|---|---|
| Lemma 3 | real_two_radii, complex_two_radii | Both fields, arbitrary fixed bounds |
| Lemma 3 | real_incidence, complex_incidence | Specializations used directly by the chart and flag arguments |
| Theorem 1 | theorem1 | Farthest distance, minimum absolute overlap and affine distance |
| Theorem 2 | theorem2 | Two-sided separated-flag exponents |
| Theorem 7 | theorem7 | Zero minima and unrestricted minima of squared overlaps |
| Theorem 2 | real_flags_lower, complex_flags_lower | Unconditional separated flags at every small scale, real exponent at least 3/2 and complex at least 3 |
| Theorems 1 and 7 | real_catalogue_lower, complex_catalogue_lower | Unconditional lower bounds for all five tasks, including zero-only and unrestricted minimum probability |
| Theorem 1 | flags_iff_farthest, flags_iff_amplitude, affine_of_flags | Two equivalences and one forward implication for an arbitrary proposed exponent |
| Theorem 7 | flags_iff_zero, flags_bands_iff_probability | Exact zero-minimum conversion and a characterization of the two squared objectives jointly |
| Combined numerical statements | projective_equivalence, flags_reduction, probability_reduction | Theorems 1 and 2 are equivalent. Theorem 2 needs exactly the two flag upper bounds. Theorem 7 needs Theorem 2 and the two positive-band bounds. |
| Theorems 1, 2 and 7 | real_upper_bounds, complex_upper_bounds | Earlier coarse upper bounds |
| Theorems 1, 2 and 7 | from_incidence, from_sparse, from_lattice | Three conditional proofs of the sharp results, each with a real and a complex hypothesis |

## Proof map

- Cyclo, CMField and TotallyReal construct fields in unbounded degrees, with conjugation, integral bases and norm and trace identities. BasisCount uses coefficient boxes and pigeonholes a common trace. CM and CMFlags convert the arithmetic residual to separated unit-normal flags. Count and RealLower choose the degree before the scale, using full real ranges of box parameters.
- Lift and Forcing give a zero-overlap witness for each original setting. Transfer absorbs constants and converts amplitude scale to squared scale. ComplexResults and Results specialize the lower bounds.
- Greedy and Cover prove the directed selection argument. Upper pays for the logarithm. Nets handles the unit sphere. Project projects each witness onto the orthogonal complement of its own site and selects a chart. Affine and AffineNet cover all affine offsets. Reverse gives the converse by applying the finite cover to a hard input. Bands sums positive dyadic intervals and proves the near-zero estimate. Equivalence assembles the comparison theorems.
- Shift and Scale reduce the flag upper bound to a special case of the manuscript's two-radius estimate. Packing, VectorPack and PairPack give quantitative packing in real and complex charts.
- ChartCost proves the exact quadratic comparison. Away divides by the complementary amplitude to treat every own amplitude at least 1/100 in a single proof. Frames selects a common chart. Small, ScaledBox, Gbound, ScaledGap and BoxPack handle small positive amplitudes by shearing each product box. Combine and BandProof join the ranges.
- Conflict, Thin and Sparse remove multiplicity at a logarithmic cost. Mesh, Round, Stability and Lattice reduce to finite grids. Rough, Coarse and Bounds give the unconditional estimates by a grid injection. Smooth deadlines are outside this package.

## Replay

Use the directory containing this file as the package root with the pinned toolchain and dependencies. The build target for the challenge is separate. Only that module deliberately leaves proof holes. Solution modules do not import it.

```sh
lake exe cache get
lake build
lake env python3 verify.py
lake comparator
```

The Python replay expects Python 3.11 or later. It compiles local modules into a new directory and checks all 24 declared axiom reports. With --compare it also produces fresh exports and invokes the pinned Comparator on those files. The ordinary protected command requires an environment supporting bubblewrap. See VERIFICATION.md for the checks actually run and their limits.

## Finite incidence proof

FINITE.md describes the mathematical argument and the simplifications adopted for the formal proof. The local verification and the precise scope of verification are recorded in VERIFICATION.md.

| Step | Main declarations within Projective |
|---|---|
| Arbitrary bounds and multiplicities | widen, SparseUpperAt.incidence, density_stop |
| Simultaneous subdivision and all-scale uniformity | Branching.regularize, Cells.common_profile, Cells.uniform_examples |
| Logarithmic increments, submodularity and product bounds | Cells.ray_bounds |
| Finding a long enough segment and selecting scales | Ray.path, Ray.chord, Ray.segment, Ray.select_from_lower |
| Common lattice and a change of radius | HighLow.exists_comparison_grid, HighLow.LineGrid.translated_comparison, HighLow.one_step |
| Rational approximation and halving | HighLow.rounded, HighLow.radii, HighLow.OneStep.estimate |
| Local mass estimates and averaging | Cells.heavy, Cells.geometric_count, Cells.raw_count |
| Incompatible inequalities at one scale | Cells.margin_of_failure, Cells.log_gap, sharp_incidence |

## Why the positive bands simplify

Represent a site in a largest-coordinate chart by $(a,b,1)$. A unit query defines $H=Aa+Bb+D$. Write $m$ for the own amplitude, so $|H|^2=m^2(1+|a|^2+|b|^2)$. Define the two coefficients
$$
U=\overline H A-m^2\overline a,\qquad V=\overline H B-m^2\overline b.
$$
For a competing site write $S=|\Delta a|^2+|\Delta b|^2$. Expanding the two squared moduli exactly at probability gap $d^2$ gives
$$
d^2+m^2S\le 2\operatorname{Re}(U\Delta a+V\Delta b)+|A\Delta a+B\Delta b|^2.
$$

**Large amplitudes.** The final square is at most $S$. Put $q=\sqrt{1-m^2}$. The first-order coefficients are each at most $2q$ in modulus, and their combined squared length is at least $m^2q^2/3$. For $m\ge1/100$ multiply the coefficients by $200/q$. Their length is now at least one, and each is at most 400. The quadratic error after this normalization is bounded since $q\le1$. A zero value of $q$ permits only a singleton family. Thus the same packing argument holds all the way to probability one.

**Small positive amplitudes.** Choose axes so $|B|\ge1/5$. Use the zero line of the query as the test line. Inside a box of product $uw=r$ and center slope $c_*$, replace differences by
$$
\Delta a=u\Delta Y,\qquad \Delta b=c_*u\Delta Y+r\Delta Z.
$$
The slope restriction gives $|u(A+Bc_*)|\le r$. For $r\le m<2r$ and $r\le1/100$, the new linear coefficients $u(U+Vc_*)$ and $rV$ are at most $32r^2$ in modulus. The vertical coefficient is at least $r^2/10$. Normalizing gives the same packing problem at separation $d/r$. For a fixed field with $h$ real dimensions, the price per box is $O((r/d)^{2h-1})$. If the incidence exponent is $p\ge 2h-1$, this price fits the target bound because
$$
(r/d)^{2h-1}r^{-p}\le d^{-p}\qquad(0<d\le r).
$$
The extra logarithm for the number of bands is absorbed by exponent slack. These computations concern the proof in Lean. They do not modify the frozen manuscript.

## License and disclosure

The Lean package is licensed under Apache-2.0 (see LICENSE); the paper in `paper/` is CC BY 4.0. John Tripodo is the sole human contributor, ORCID 0009-0006-9180-4953. The work is primarily AI-generated; no part was personally checked and understood by a human. Independent automated review and kernel checks do not constitute human peer review or priority clearance.
