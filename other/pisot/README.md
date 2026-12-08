# Pure Discrete Spectrum for Irreducible Pisot Substitutions

This package proves `SymbolicDynamics.Substitution.PisotSubstitutionConjecture` as
`Papers.pisot.Compatibility.Pisot.paperlib_pisot_substitution_conjecture`.
Every finite irreducible Pisot substitution has a unique shift-invariant
probability, with pure discrete spectrum for the two-sided shift. The complete
theorem includes the real suspension flow for every positive Perron length
and an independent formulation on half-open strips.
[Symbolic theorem](Papers/pisot/Compatibility/PaperLibPisot.lean) · [Complete theorem](Papers/pisot/Pisot/Final.lean)

## Source & Attribution

- **Title**: *Pure discrete spectrum for irreducible Pisot substitutions*
- **Author(s)**: Chunqing Liu, Chuyu Liu
- **Source paper license**: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0)
- **Canonical manuscript**: <https://github.com/smilexiaoyu/pisot-substitution-paper/blob/df590834239dcfa8c9e170946674a1c7f51c48e6/main.pdf>

The concordance follows the English manuscript dated 19 August 2026. The manuscript acknowledges the use of ChatGPT Pro. The original Lean source is contributed under Apache-2.0.

English TeX SHA-256 is `693e32bf0b54a83f0cb13e641be763a776cfc3f3dbdad41296c6b2556261356d`. Typeset PDF SHA-256 is `c6c80fba861da355394ee9f52efa6a632036caf90321edc6de2f22fe3df88dad`.

## Statement concordance

Declaration links open the implementing Lean files. Names in the table omit their namespace prefixes. Several paper statements combine scalar or coordinate results into a single finite-dimensional assertion.

| Manuscript | Formal evidence | How the statements correspond |
| --- | --- | --- |
| Theorem 1.1, p. 1 | [`manuscript_pisot_substitution`](Papers/pisot/Compatibility/PisotManuscript.lean#L21), [`paperlib_pisot_substitution_conjecture`](Papers/pisot/Compatibility/PaperLibPisot.lean#L21), [`written_complete_goal`](Papers/pisot/Pisot/Final.lean#L76), [`written_strip_goal`](Papers/pisot/Pisot/Final.lean#L47) | The manuscript theorem takes the PaperLib irreducible Pisot hypothesis on a nonempty alphabet. It derives primitivity and the Pisot root and gives the bilateral symbolic and real-flow assertions, including existence of Perron lengths and the quantifier over every such length. The symbolic entry point covers every finite alphabet. The independent target also uses actual half-open representatives. |
| Lemma 2.1, p. 3 | [`native_pisot_legal_block_discrepancy`](Papers/pisot/Pisot/SpectralDiscrepancy.lean#L69), [`legal_word_occurs_in_native_row`](Papers/pisot/Pisot/AlgebraNativeAperiodic.lean#L24), [`written_subshift_nonempty`](Papers/pisot/Pisot/Final.lean#L51) | Test each coordinate of the population vector. Every legal word occurs in a native sequence. One vector bound follows from finite dimensionality. |
| Lemma 2.2, p. 4 | [`continuous_coboundary_of_bounded_sums`](Papers/pisot/Pisot/SpectralCoboundary.lean#L72) and Lemma 2.1 | Apply the scalar result to the centred indicators of the finitely many letters. The sign is u(Tx)−u(x). |
| Theorem 3.1, p. 5 | [`section2_cycle_comparison`](Papers/pisot/Pisot/Final.lean#L30) | The starting cycle is nonzero. The comparison constant may depend on both fixed cycles and is uniform in the iterate. The original module name predates the six-section manuscript. |
| Lemma 3.2, p. 5 | [`complex_power_mul_conjugateProduct_ne_rat`](Papers/pisot/Pisot/GeneralProduct.lean#L76) | The conjugate product allows repetitions. An omitted root exists for 1 ≤ r ≤ d−2. |
| Proposition 3.3, p. 5 | [`native_initial_iterates_fraction_independent`](Papers/pisot/Pisot/NativeIndependent.lean#L83), [`Pisot/FiniteCycleComparison`](Papers/pisot/Pisot/FiniteCycleComparison.lean) | The first d−1 iterates of any nonzero chain are independent. Cycles lie in the kernel of one nonzero boundary functional, giving the dimension and basis claim. |
| Lemma 3.4, p. 6 | [`exists_recovery_multiplier`](Papers/pisot/Pisot/Strip.lean#L259), [`uniform_band_division`](Papers/pisot/Pisot/Strip.lean#L275) | Bound each coordinate on the same finite height band and sum its coefficient norm. The multiplier is chosen before the dilation. |
| Lemma 4.1, p. 9 | [`uniform_finite_history_phases`](Papers/pisot/Pisot/MefFinite.lean#L65), [`Pisot/FibreRank`](Papers/pisot/Pisot/FibreRank.lean), [`ae_history_noCommon`](Papers/pisot/Pisot/NativeFibres.lean#L53) | The fibre bound is uniform. Constant rank and pairwise absence of common labelled tiles over a phase are almost-everywhere statements. |
| Theorem 5.1, p. 9 | [`ae_history_fibre_encard_one`](Papers/pisot/Pisot/NativeHistoryRank.lean#L23) | The geometric argument uses the already-proved cycle comparison to exclude typical cardinality at least two. The exceptional set is Haar null. |
| Lemma 5.2, p. 10 | [`exists_closed_null_native_packet_event`](Papers/pisot/Pisot/ProjectedPacketEvent.lean#L54), [`uniform_orbit_occupation`](Papers/pisot/Pisot/Geometry.lean#L113) | A closed detecting event has measure zero for every invariant probability. Compactness turns this into a uniform occupation estimate, including moving initial states. |
| Lemma 5.3, p. 11 | [`exists_projected_complete_packets_unequal_tile_multiplicity`](Papers/pisot/Pisot/ObservationProjectedPackets.lean#L24) | For every positive window radius there is a common phase, a labelled endpoint inside the window and two limiting enumerations with different multiplicities. |
| Figure 1, p. 12 | [`inflated_cut_count_difference`](Papers/pisot/Pisot/NativeCutResidual.lean#L57), [`Pisot/NativeCutResidual`](Papers/pisot/Pisot/NativeCutResidual.lean) | The figure illustrates the two boundary correction terms. Starts belong to [a,b), and the tile assigned to a cut q satisfies s < q ≤ s+ℓᵢ. |

## Formalization Notes

**Sections 1–2.** `native_incidence_eq` transposes PaperLib's source-row matrix. Transposition preserves the characteristic polynomial. Primitivity follows from the hypotheses. `native_legal_iff` and `native_block_eq` identify legal finite words and windows of the same length and starting position. The empty alphabet has characteristic polynomial 1. The unary case reduces to a singleton base and a circle suspension. PaperLib's Fibonacci substitution realizes the input hypotheses without additional assumptions.

**Section 3.** The exterior coordinates in the paper are the increasing-index part of the ordered-minor tensor. Extend by signs of permutations, and by zero on repeated indices. This gives the intertwining used in the proof. A strictly positive minimal height difference suffices for finite-band division, including when the lattice map is injective but not surjective.

**Sections 4–5.** The paper forms the closure of enumerations over a conull invariant set. The formal construction admits enumerations over all fibres of cardinality exactly c. The proof in Section 5.1 shows the closures coincide, using full Haar support, compactness and closed tile disjointness within a common phase. The two cut corrections cancel separately. Cycle comparison is used only after obtaining a fixed nonzero slow cycle and a fixed fast cycle.

**Section 6.** The paper and package first identify the shift-invariant probability by word frequencies, then identify the suspension measure by one-period averaging. Paper counts use occurrences wholly contained in a block. In `Pisot/SpectralWordFrequencies` the block is padded with a fixed letter on the right. For a pattern of length m≥1, at most its last m−1 start positions in each block can change. For the weighted centres the difference is at most (m−1) divided by the minimum block length, which tends to zero. In the complex L² factor argument the pullback adjoint sends each eigenfunction to an eigenfunction of the same frequency or to zero. The time-L map of the constant roof factors onto the shift. The half-open integral formula is a consequence of invariance and uniqueness.

## Reproduction

The work package pins Lean 4.36.0, PaperLib at
`91adefe6461210c45db016e24d90cbff62062886`, and mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From `other/pisot/`,
fetch the dependency cache and run the scoped build and package checks.

```sh
lake exe cache get
lake --wfail build
lake exe runLinter --no-build Papers.pisot
lake exe module-system Papers.pisot
lake exe axioms --root Papers
```

The following example checks the exact type and instantiates it with PaperLib’s
Fibonacci substitution. Both examples can be checked with `lake env lean`
on a file containing this block.

```lean
import Papers.pisot.Compatibility.PaperLibPisot

open SymbolicDynamics.Substitution
open Papers.pisot.Compatibility.Pisot

example : SymbolicDynamics.Substitution.PisotSubstitutionConjecture :=
  paperlib_pisot_substitution_conjecture

example : HasPureDiscreteSpectrum fibonacciSubstitution :=
  paperlib_pisot_substitution_conjecture 2 fibonacciSubstitution
    isIrreduciblePisot_fibonacciSubstitution
```
