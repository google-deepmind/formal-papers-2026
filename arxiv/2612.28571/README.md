# Formalization of `arxiv:2612.28571`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohsen Asgharzadeh and Elham Mahdavi, *Eggert's formula*,
`arXiv:2612.28571v1`. For a commutative algebra `N` over a field `k` of characteristic `p > 0`
let `F(N) = span_k {xᵖ : x ∈ N}`. The paper proves Eggert's conjecture: if `N` is
finite-dimensional and nilpotent, then `dim_k N ≥ p · dim_k F(N)` (Theorem 1.1), and more
generally `dim_k N ≥ q · dim_k span_k {x^q : x ∈ N}` for every power `q = pᵃ` (Corollary 1.5).
The proof uses the identity `D^{p-1}(u^{p-1} Du) = u^{p-1} Dᵖu - (Du)ᵖ` for derivations in
characteristic `p` (Lemma 1.2), a generic element `u = ∑ tᵢ eᵢ` over the rational function field
`K = k(t₁, …, tₙ)` with the partial derivatives `D_x` (Lemma 1.3), a dimension count for the
filtration by powers of `u` (Lemma 1.4) and an induction on `dim N` simultaneously over all
fields of characteristic `p`. Every numbered result, every named display and every claim made
in the text of the paper is formalized.

## Source & Attribution

- **Title**: *Eggert's formula*
- **Author(s)**: Mohsen Asgharzadeh, Elham Mahdavi
- **Copyright**: Copyright © 2026 Mohsen Asgharzadeh and Elham Mahdavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.28571 (`arXiv:2612.28571v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean 4 formalization license:** Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Theorem 1.1 | `Papers.arxiv_2612_28571.theorem_1_1`, `Papers.arxiv_2612_28571.theorem_1_1_ideal` |
| Lemma 1.2 (`(†)`) | `Papers.arxiv_2612_28571.lemma_1_2`, `Papers.arxiv_2612_28571.dagger` |
| Lemma 1.3 | `Papers.arxiv_2612_28571.lemma_1_3` |
| Lemma 1.4 | `Papers.arxiv_2612_28571.lemma_1_4_le`, `Papers.arxiv_2612_28571.lemma_1_4_last` |
| Corollary 1.5 | `Papers.arxiv_2612_28571.corollary_1_5` |

## Section Map

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2612_28571/Derivation.lean` | Lemma 1.2: the iterated Leibniz rule, `Dᵖ` is a derivation, the identity `(†)` |
| `Papers/arxiv_2612_28571/Count.lean` | `F(V) = span {vᵖ : v ∈ V}` (`frobSpan`), the quotient dimension `dim (X/(X ∩ Y))` (`relDim`), the spaces `T^j A` (`mulSub`), the count `(∗)` (`count`) |
| `Papers/arxiv_2612_28571/KerLemma.lean` | `S = Soc(A)` (`soc`), `Z = {z ∈ A : zᵖ ∈ S}` (`zSub`), the properties of `D_x` used in Lemmas 1.3 and 1.4 (`Admissible`), Lemma 1.3 |
| `Papers/arxiv_2612_28571/Counts.lean` | Lemma 1.4, the inequality `(+)` with `L`, `M`, `H` of its proof, and `(+,+)` |
| `Papers/arxiv_2612_28571/Step.lean` | The proof of Theorem 1.1 after `(+,+)`: `I = Ann_A(s)`, `Q = A/I`, `θ`, `H`, `J`, and the reduction to `Q/J` used in `(∗,∗)` |
| `Papers/arxiv_2612_28571/FracDerivation.lean` | The partial derivatives `∂/∂tᵢ` on `k(t₁, …, tₙ)` |
| `Papers/arxiv_2612_28571/BaseChange.lean` | `A ⊗ K` as an ideal of `K ⊗ R` (`bcIdeal`), `B = K ⊗ F(N)` and `dim B = dim_k F(N)`, derivations acting on coefficients (`tensorDeriv`) |
| `Papers/arxiv_2612_28571/GenericElement.lean` | The generic element `u = ∑ tᵢ eᵢ`, `D_x = ∑ aᵢ ∂/∂tᵢ` with `D_x u = x`, `Z` is spanned by constant vectors and is stable under every `D_x` |
| `Papers/arxiv_2612_28571/Induction.lean` | The induction on `n` simultaneously over all fields of characteristic `p`; Theorem 1.1 for an ideal `A` of `R = K + A` |
| `Papers/arxiv_2612_28571/Main.lean` | Theorem 1.1 for a nilpotent algebra `N`, the remarks of Section 1 on `F(N)`, Corollary 1.5 |
| `Papers/arxiv_2612_28571/Examples.lean` | Non-vacuity witnesses: `N = (x) ⊆ 𝔽₂[x]/(x³)` with `F(N) ≠ 0` |

## Paper-to-Lean Correspondence

All declarations are in namespace `Papers.arxiv_2612_28571`. The paper has no numbered
equations; its named displays `(†)`, `(∗)`, `(+)`, `(+,+)`, `(∗,∗)` are referred to by name.
Dimensions `dim (X/Y)` of quotients of subspaces `Y ⊆ X` are stated additively, as
`dim (X/Y) + dim Y = dim X`, or as `relDim X Y = dim (X/(X ∩ Y))` (see Notes).

| Paper item | Lean declaration | Faithful? / Notes |
| :--- | :--- | :--- |
| Section 1, `F(N) = span_k {xᵖ : x ∈ N}` | `frobSpan p V` | Yes, for any `k`-subspace `V` of a commutative `k`-algebra. |
| Section 1, "`F(N)` is a subalgebra" | `frobSpan_mul_mem`, `frobSub`, `toSubmodule_frobSub` | Yes: `F(N)` is closed under multiplication; `frobSub m N` is the non-unital subalgebra `span {x^m : x ∈ N}`. |
| Section 1, "`F(N)` equals the image of Frobenius when `k` is perfect" | `frobSpan_eq_image` | Yes (`PerfectRing k p`). |
| Theorem 1.1 | `theorem_1_1` | Yes: `N` is a finite-dimensional non-unital `k`-subalgebra of a commutative `k`-algebra `R` with every element nilpotent; `p · dim_k F(N) ≤ dim_k N` (see Notes on "nilpotent"). |
| Theorem 1.1, form used in the induction | `theorem_1_1_ideal` | Yes: for an ideal `A` of a finite-dimensional commutative `K`-algebra `R = K + A` with `A` nil. |
| Lemma 1.2, "`Dᵖ` is a derivation" | `iterateDerivation`, `coe_iterateDerivation` (in `lemma_1_2`) | Yes, by the iterated Leibniz rule `iterate_derivation_mul` and `p ∣ C(p, i)`, as in the paper. |
| Lemma 1.2, `(†)` | `dagger` (in `lemma_1_2`) | Yes, for every derivation of a commutative ring of characteristic `p`; the proof replaces the multinomial count `(†₁)`–`(†₃)` (see Notes). |
| Setup after Lemma 1.2: `K = k(t₁, …, tₙ)`, `A = K ⊗_k N`, `u = ∑ tᵢ eᵢ`, `s = uᵖ` | `genField`, `bcIdeal`, `exists_admissible_of_span` | Yes: `genField K n = FractionRing (MvPolynomial (Fin n) K)`; `A ⊗ K` is the ideal `bcIdeal` of `K ⊗ R`. |
| Setup: `T` = multiplication by `u`, `T^j A` | `mulSub (u ^ j) A` | Yes. |
| Setup: `S = Soc(A) = {a ∈ A : aA = 0}` | `soc`, `mem_soc` | Yes. |
| Setup: "`(∑ aᵢ eᵢ)ᵖ = ∑ aᵢᵖ eᵢᵖ`, so `B = K ⊗ F(N)` and `dim B = dim_k F(N)`" | `frobSpan_bcIdeal`, `finrank_frobSpan_bcIdeal` | Yes. The proof of Theorem 1.1 uses only `finrank_frobSpan_le_bcIdeal` (`≥`). |
| Setup: `D_x = ∑ aᵢ ∂/∂tᵢ` acting on coefficients, `D_x u = x` | `exists_derivation_X`, `tensorDeriv`, `sumDeriv`, `sumDeriv_generic`, `exists_admissible_of_span` | Yes: `D_x` is a `k`-derivation of `K ⊗ R` that preserves `A ⊗ K`, maps `K` to `K` and `Z` to `Z` (`Admissible`). |
| Setup: `Z = {z ∈ A : zᵖ ∈ S}` | `zSub`, `mem_zSub` | Yes, a `K`-subspace. |
| Setup: "`Z` is spanned over `K` by constant vectors" and "stable under every `D_x`" | `zSub_bcIdeal`, `sumDeriv_mem_zSub` | Yes: `Z(A ⊗ K) = Z(A) ⊗ K`, proved by clearing denominators and comparing monomials as in the paper (`exists_smul_eq_polyMap`, `coeff_mem_zSub`). |
| Lemma 1.3 | `lemma_1_3` (`pow_eq_zero_of_mul_eq_zero`, `mem_zSub_of_mul_eq_zero`) | Yes, for any `u` such that every `x ∈ A` is `D u` for a derivation `D` (in the paper `D = D_x`); see Notes. |
| Lemma 1.4 setup: `d`, `E = B ∩ S ∩ sA`, `e`, `h_j` | `relDim` expressions in `lemma_1_4_le`, `lemma_1_4_last` | Yes. |
| Lemma 1.4, `h_j ≥ d` for `0 ≤ j ≤ p - 2` | `lemma_1_4_le` | Yes. |
| Lemma 1.4, `h_{p-1} ≥ d - e` | `lemma_1_4_last` | Yes, as `d ≤ h_{p-1} + e`. |
| Proof of Lemma 1.4, `(∗)` | `count` | Yes, as `dim (F(X) + W) + dim V ≤ dim X + dim W` for `V ⊆ X` and `vᵖ ∈ W` (`W ⊆ F(X)` is not needed). |
| Proof of Lemma 1.4, `ker φ_j = uA + ker T^j` | `lemma_1_4_le` | Yes, inside the proof (the space `V = uA + (A ∩ ker T^j)`). |
| Proof of Lemma 1.4, `(+)` with `L`, `M`, `ψ`, `H` | `finrank_frobSpan_zSub_sup_le` (from the abstract `finrank_frobSpan_sup_le`), `lSub`, `mSub`, `pow_mem_mSub` | Yes: `dim (F(Z) + sA) ≤ dim L`, equivalent to `(+)` after subtracting `dim sA`; `pow_mem_mSub` is "`z ∈ H` implies `zᵖ ∈ M`". |
| Proof of Lemma 1.4, `A/(Z + uA) ≅ UA/L` and the final estimate | `finrank_lSub_add_finrank_ker_le`, `finrank_frobSpan_add_finrank_le`, `finrank_inf_add_finrank_inf_le` | Yes. |
| Proof of Theorem 1.1, `(+,+)` | `plus_plus` | Yes, as `p·d + dim sA ≤ n + e`. |
| Proof of Theorem 1.1, `I`, `Q`, `θ`, `H`, `J`, `dim (Q/J) = dim sA - e`, `dim F(Q/J) = r - d` | `exists_sub_step`, `exists_step` | Yes, with `J` replaced by its preimage `J₀ ⊆ A` (see Notes). |
| Proof of Theorem 1.1, `dim (Q/J) < n` | `finrank_mulSub_lt`, `exists_step` | Yes. |
| Proof of Theorem 1.1, `(∗,∗)` and "adding `(+,+)` and `(∗,∗)`" | `exists_step`, `exists_reduction` | Yes: the bound for the quotient implies the bound for `A`. |
| Proof of Theorem 1.1, induction on `n` over all fields of characteristic `p` | `bound_of_ih`, `bound_core` | Yes (see Notes on universes). |
| Corollary 1.5 | `corollary_1_5` | Yes, for every `a` (the paper takes `a ≥ 1`; `a = 0` is trivial). |
| Proof of Corollary 1.5, "`F^a(N) = span {x^q : x ∈ N}`" | `frobSpan_frobSpan`, `corollary_1_5_step` | Yes. |
| Non-vacuity | `Examples.N₃_hypotheses` and the three `example`s in `Examples.lean` | `N = (x) ⊆ 𝔽₂[x]/(x³)` satisfies the hypotheses of Theorem 1.1 (both forms) and Corollary 1.5, with `F(N) ∋ x² ≠ 0`. |

## Formalization Notes

- **"Nilpotent".** The paper's hypothesis that `N` is nilpotent (`N^m = 0` for some `m`) is
  replaced by the weaker hypothesis that every element of `N` is nilpotent. For a
  finite-dimensional commutative algebra the two are equivalent, and a nilpotent algebra
  satisfies the Lean hypothesis, so `theorem_1_1` implies the paper's Theorem 1.1.
- **Ambient algebra.** The paper's `N` is a commutative associative algebra, possibly without
  unit. In Lean `N` is a non-unital `k`-subalgebra of a commutative `k`-algebra `R`; every such
  algebra is one, e.g. inside its unitization `k ⊕ N`. The unital algebra `k + N`
  (`adjoinOne`) contains `N` as an ideal (`nilIdeal`), and `theorem_1_1` follows from
  `theorem_1_1_ideal`, which is the form used in the induction (`R = K + A`, `A` nil).
- **Lemma 1.2.** It is stated for commutative (unital) rings of characteristic `p`. The paper's
  last step (passing to the unitization over `𝔽_p`) is therefore not needed; the non-unital case
  is covered by the embedding above. The paper proves `(†)` by computing the coefficients
  `(†₁)`–`(†₃)` of `D^{p-1}(X₀^{p-1} X₁)` in a universal polynomial ring with Wilson's theorem.
  The Lean proof instead uses the generating polynomial `F = ∑_{j<p} (Dʲu / j!) Xʲ`: by the
  iterated Leibniz rule `Dᵏ(uᵐ) = k! [Xᵏ] Fᵐ` for `k < p`, and `(†)` becomes the identity
  `[X^{p-1}] (F^{p-1} F') = ([X¹] F)ᵖ` (`coeff_pow_pred_mul_derivative`), which follows from
  `p F^{p-1} F' = (Fᵖ)'` over a torsion-free ring; Wilson's theorem enters through
  `(p-1)! = -1`. The statement is the paper's.
- **Lemmas 1.3 and 1.4.** The paper proves them for the generic element `u = ∑ tᵢ eᵢ` and the
  derivations `D_x`. In Lean they are stated for an ideal `A` of a commutative algebra over a
  field `K` of characteristic `p` (finite-dimensional for Lemma 1.4) and any `u` (with `u ∈ A`
  for Lemma 1.4) such that every `x ∈ A` has a derivation `D` with `D u = x` (Lemma 1.3, the
  first claim of Lemma 1.4), resp. one that also
  preserves `A`, maps `K` into `K` and preserves `Z` (`Admissible`; the second claim of
  Lemma 1.4, `(+)` and `(+,+)`). These are exactly the properties of `D_x` the paper uses, and
  `exists_admissible_of_span` proves them for the generic element. In the second claim of
  Lemma 1.3, the paper differentiates `ux^p = 0` with respect to each `tᵢ` to get
  `eᵢ x^p = 0`; the Lean proof applies `D_a` to `ux^p = 0` for every `a ∈ A`, which is the
  same argument with `a` in place of `eᵢ`.
- **Dimensions of quotients.** All spaces are subspaces of `R` (resp. `K ⊗ R`), and quotient
  dimensions are stated additively: `relDim X Y = dim (X/(X ∩ Y))` (`relDim_add_finrank_inf`).
  So `d = relDim B (sB)`, `h_j = relDim (T^j A) (T^{j+1} A)`, `e = relDim E (sB)`, and
  `h_{p-1} ≥ d - e` is stated as `d ≤ h_{p-1} + e` (natural-number subtraction is avoided).
- **Tensor order.** The base change `K ⊗_k N` is formed as `K ⊗[k] R` with `K` on the left
  (Mathlib's convention for `Algebra.TensorProduct`), and `A ⊗ K` is the ideal `bcIdeal k K A`.
- **The field `k(t)` and `∂/∂tᵢ`.** `genField K n` is the fraction field of
  `MvPolynomial (Fin n) K`; the partial derivatives are obtained from ring homomorphisms into the
  dual numbers `TrivSqZeroExt` (`exists_derivation_of_ringHom`), extended to the fraction field.
- **`J`.** The paper constructs `J` inside `Q = A/I` as a complement of `H ∩ F(Q)` in
  `H = θ⁻¹(E)`. The Lean proof constructs its preimage `J₀ ⊆ A` (`exists_sub_step`), shows that
  it is an ideal `J` of `K ⊗ R`, and works with the image of `A` in `(K ⊗ R)/J`, which is
  `Q/J`; the dimension identities are the paper's.
- **Universes.** "We induct on `n` simultaneously over all fields of characteristic `p`" is the
  strong induction `bound_core`, which quantifies over all fields `K'` of characteristic `p` in
  the universe of `K` and all algebras in the universe of `K(t) ⊗ R`; `theorem_1_1_ideal` holds
  for arbitrary universes.
- **Source text.** In the proof of Lemma 1.4 the sentence "For `j ≤ p-2` all its kernel elements
  have `p`th powers in `sB` …" repeats the preceding argument, and the proof of Lemma 1.2 writes
  "in `R`" before `R` is introduced. Neither affects any statement.
- **Axioms.** No `sorry`, no `native_decide`; only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
