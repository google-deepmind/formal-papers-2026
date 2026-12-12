/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.TreeWeights
public import Papers.arxiv_2608_08616.RandomizedCountingCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.1 (Core): Biased Local Sampling, Stage 1 Law, and Tree-Size Moments

This module formalizes the biased local-experiment sampling stage (Stage 1) and tentative
$2$-tree size moment bounds used in **Algorithm 5** (`Propose`, `alg:samp-propose`,
**Lemma 6.3** `lem:samp-tree-law`) of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang,
and Can Zhou, "A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Local redraw weights** (`localExpWeight`): single-constraint post-redraw distribution on
   `Assignment V Q` with violation probability $2 p_c / (1 + p_c)$ and satisfaction probability
   $(1 - p_c) / (1 + p_c)$.
2. **Biased product distribution and Stage 1 law** (`biasedLocalPMF`, `initialPropOutcome`,
   `initialPropPMF`, `initialPropPMF_prob_some`): exact selection-and-completion law of Stage 1
   via the scope-swapping involution `swapComplete`.
3. **Tentative $2$-tree size moments** (`BiasedTreeSizeMoments`,
   `biased_selectedTreeSize_moments`, **Eq. 40** and **Eq. 41**): under **Condition 1.1**
   (`cond:sym-counting-LLL`, $4 e p (D + 1)^2 \le 1$),
   $\mathbb{E}[|T|] \le \frac{2 p}{1 - 2 p D^2}$ (via deferred-decision independence and
   `card_canonicalExamined_erase_le`) and $\mathbb{E}[|T|^2] \le 24 p$ (via **Lemma 5.5**
   `lem:rooted-tree-coefficients` and `sum_sq_mul_half_pow_Icc_le`).
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Local Redraw Experiment Weights -/

section LocalExpWeights

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]

/-- Single-constraint post-redraw distribution on `Assignment V Q` (Section 6.3.1,
**Algorithm 5** `Propose`): violates `c` with probability `2 p_c / (1 + p_c)` (uniform on
`Φ.violSet c`) and satisfies `c` with probability `(1 - p_c) / (1 + p_c)`. -/
@[expose] noncomputable def localExpWeight (Φ : CSPFormula V Q C) (c : C)
    (a : Assignment V Q) : ℝ :=
  (if Φ.violates c a = true then (2 : ℝ) else 1) /
    ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))

private lemma localExpWeight_nonneg (Φ : CSPFormula V Q C) (c : C) (a : Assignment V Q) :
    0 ≤ localExpWeight Φ c a := by
  unfold localExpWeight
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  split_ifs <;> positivity

section NonemptyDomain

variable [∀ v, Nonempty (Q v)]

private lemma sum_localExpWeight (Φ : CSPFormula V Q C) (c : C) :
    ∑ a : Assignment V Q, localExpWeight Φ c a = 1 := by
  unfold localExpWeight
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  rw [← Finset.sum_div]
  have hnum : ∑ a : Assignment V Q, (if Φ.violates c a = true then (2 : ℝ) else 1) =
      (Fintype.card (Assignment V Q) : ℝ) + ((Φ.violSet c).card : ℝ) := by
    have hsplit : ∀ a : Assignment V Q,
        (if Φ.violates c a = true then (2 : ℝ) else 1) =
        1 + (if Φ.violates c a = true then (1 : ℝ) else 0) := fun a => by split_ifs <;> norm_num
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_boole]
    rfl
  rw [hnum]
  unfold CSPFormula.violProb uniformProb
  field_simp [ne_of_gt hQpos, show 1 + ((Φ.violSet c).card : ℝ) /
    (Fintype.card (Assignment V Q) : ℝ) ≠ 0 by positivity]

private lemma sum_localExpWeight_viol (Φ : CSPFormula V Q C) (c : C) :
    ∑ a ∈ Φ.violSet c, localExpWeight Φ c a = 2 * Φ.violProb c / (1 + Φ.violProb c) := by
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have hcongr : ∑ a ∈ Φ.violSet c, localExpWeight Φ c a =
      ∑ _a ∈ Φ.violSet c,
        (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ)) :=
    Finset.sum_congr rfl fun a ha => by
      have hv : Φ.violates c a = true := (Finset.mem_filter.mp ha).2
      simp only [localExpWeight, hv, ↓reduceIte]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  unfold CSPFormula.violProb uniformProb
  field_simp [ne_of_gt hQpos, show 1 + ((Φ.violSet c).card : ℝ) /
    (Fintype.card (Assignment V Q) : ℝ) ≠ 0 by positivity]

private lemma sum_localExpWeight_sat (Φ : CSPFormula V Q C) (c : C) :
    ∑ a ∈ Finset.univ.filter (fun a => Φ.satisfies c a = true), localExpWeight Φ c a =
      (1 - Φ.violProb c) / (1 + Φ.violProb c) := by
  classical
  have hpart : (Finset.univ : Finset (Assignment V Q)) =
      Finset.univ.filter (fun a => Φ.satisfies c a = true) ∪ Φ.violSet c := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      CSPFormula.mem_violSet_iff, true_iff]
    cases Φ.satisfies c a <;> simp
  have hdisj :
      Disjoint (Finset.univ.filter (fun a => Φ.satisfies c a = true)) (Φ.violSet c) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have ha1 := (Finset.mem_filter.mp h1).2
    have ha2 := (CSPFormula.mem_violSet_iff Φ c a).mp h2
    rw [ha1] at ha2
    exact Bool.noConfusion ha2
  have hsplit :
      (∑ a ∈ Finset.univ.filter (fun a => Φ.satisfies c a = true), localExpWeight Φ c a) +
      (∑ a ∈ Φ.violSet c, localExpWeight Φ c a) = 1 := by
    rw [← Finset.sum_union hdisj, ← hpart]
    exact sum_localExpWeight Φ c
  rw [sum_localExpWeight_viol] at hsplit
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have h1p : 1 + Φ.violProb c ≠ 0 := by linarith
  field_simp [h1p] at hsplit ⊢
  linarith

end NonemptyDomain

end LocalExpWeights

/-! ### 2. Biased Product Distribution and Stage 1 Selection Law -/

section BiasedLocalSampling

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C]

/-- Biased product distribution on `LocalSampleSpace V Q C` (Section 6.3.1, **Algorithm 5**
`Propose`) where each `ω.localAssign c` follows the local-experiment distribution
`localExpWeight Φ c` and `ω.completion` is uniform on `Assignment V Q`. -/
@[expose] noncomputable def biasedLocalPMF (Φ : CSPFormula V Q C) :
    PMF (LocalSampleSpace V Q C) :=
  PMF.ofFintype (fun ω : LocalSampleSpace V Q C =>
    ENNReal.ofReal ((∏ c : C, localExpWeight Φ c (ω.localAssign c)) *
      (Fintype.card (Assignment V Q) : ℝ)⁻¹)) (by
    have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Assignment V Q)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
      mul_nonneg (Finset.prod_nonneg fun c _ => localExpWeight_nonneg Φ c _) (by positivity))]
    have hsum : ∑ ω : LocalSampleSpace V Q C,
        (∏ c : C, localExpWeight Φ c (ω.localAssign c)) *
          (Fintype.card (Assignment V Q) : ℝ)⁻¹ = 1 := by
      rw [← Finset.sum_mul, ← Equiv.sum_comp (localSampleSpaceEquiv V Q C).symm,
        Fintype.sum_prod_type]
      simp only [localSampleSpaceEquiv_symm_apply]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun c a => localExpWeight Φ c a)]
      simp_rw [sum_localExpWeight]
      rw [Finset.prod_const_one, mul_one, mul_inv_cancel₀ (ne_of_gt hQpos)]
    rw [hsum, ENNReal.ofReal_one])

/-- Real-valued probability mass of `biasedLocalPMF Φ` at a sample `ω`. -/
lemma biasedLocalPMF_toReal (Φ : CSPFormula V Q C) (ω : LocalSampleSpace V Q C) :
    (biasedLocalPMF Φ ω).toReal =
      (∏ c : C, localExpWeight Φ c (ω.localAssign c)) *
        (Fintype.card (Assignment V Q) : ℝ)⁻¹ := by
  simp only [biasedLocalPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal
    (mul_nonneg (Finset.prod_nonneg fun c _ => localExpWeight_nonneg Φ c _) (by positivity))

omit [∀ v, Nonempty (Q v)] in
private lemma biasedLocalPMF_prob_event_bij [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 T R : Finset C} (hT_sub : T ⊆ 𝒞)
    (hindep : ∀ u ∈ T, ∀ w ∈ T, ¬(Φ.depGraph 𝒞).Adj u w)
    (hR_sub : R ⊆ 𝒞) (hdisjTR : Disjoint T R) (E : Finset (Assignment V Q))
    [DecidablePred fun ω : LocalSampleSpace V Q C =>
      T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
      Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) R ∧
      completeAssign Φ T ω.localAssign ω.completion ∈ E]
    [DecidablePred fun ω : LocalSampleSpace V Q C =>
      (∀ b ∈ R, Φ.satisfies b (ω.localAssign b) = true) ∧
      ω.completion ∈ Φ.allViolSet T ∩ E] :
    ∑ ω ∈ Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) R ∧
        completeAssign Φ T ω.localAssign ω.completion ∈ E),
        (∏ c : C, localExpWeight Φ c (ω.localAssign c)) *
          (Fintype.card (Assignment V Q) : ℝ)⁻¹ =
      ∑ ω' ∈ Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (∀ b ∈ R, Φ.satisfies b (ω.localAssign b) = true) ∧
        ω.completion ∈ Φ.allViolSet T ∩ E),
        ((∏ c ∈ T, (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))) *
          (∏ c ∈ Finset.univ \ T, localExpWeight Φ c (ω'.localAssign c))) *
          (Fintype.card (Assignment V Q) : ℝ)⁻¹ := by
  classical
  have hinv := swapComplete_involutive Φ hT_sub hindep
  refine Finset.sum_bij (fun ω _ => swapComplete Φ T ω) ?_ (fun _ _ _ _ h => hinv.injective h) ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      CSPFormula.mem_allViolSet_iff] at hω ⊢
    rcases hω with ⟨hTsub, hdisjR, hE⟩
    refine ⟨fun b hb => ?_, fun c hc => ?_, hE⟩
    · have hbT : b ∉ T := Finset.disjoint_right.mp hdisjTR hb
      rw [swapComplete_localAssign_of_notMem Φ hbT ω]
      have hnot : b ∉ violSetOfLocal Φ 𝒞 ω.localAssign := Finset.disjoint_right.mp hdisjR hb
      cases hs : Φ.satisfies b (ω.localAssign b) with
      | true => rfl
      | false =>
        exact absurd (Finset.mem_filter.mpr ⟨hR_sub hb, by simp [CSPFormula.violates, hs]⟩) hnot
    · have hrestr := completeAssign_restrict_of_mem Φ hT_sub hindep ω.localAssign ω.completion hc
      have hv := (Finset.mem_filter.mp (hTsub hc)).2
      simpa [swapComplete, CSPFormula.violates, CSPFormula.satisfies, hrestr] using hv
  · intro ω' hω'
    refine ⟨swapComplete Φ T ω', ?_, hinv ω'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      CSPFormula.mem_allViolSet_iff] at hω' ⊢
    rcases hω' with ⟨hRsat, hTviol, hE⟩
    have hcomp : completeAssign Φ T (swapComplete Φ T ω').localAssign
        (swapComplete Φ T ω').completion = ω'.completion :=
      congrArg LocalSampleSpace.completion (hinv ω')
    refine ⟨fun c hc => ?_, ?_, by rwa [hcomp]⟩
    · refine Finset.mem_filter.mpr ⟨hT_sub hc, ?_⟩
      have hrestr := swapComplete_restrict_of_mem Φ hc ω'
      simp only [CSPFormula.violates, CSPFormula.satisfies, hrestr]
      simpa [CSPFormula.satisfies] using congrArg Bool.not (hTviol c hc)
    · rw [Finset.disjoint_right]
      intro b hb hmem
      have hbT : b ∉ T := Finset.disjoint_right.mp hdisjTR hb
      have hv := (Finset.mem_filter.mp hmem).2
      rw [swapComplete_localAssign_of_notMem Φ hbT ω'] at hv
      simp [CSPFormula.violates, hRsat b hb] at hv
  · intro ω hω
    have hTsub := (Finset.mem_filter.mp hω).2.1
    congr 1
    rw [← Finset.prod_sdiff (Finset.subset_univ T), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun c hc => ?_
      have hv : Φ.violates c (ω.localAssign c) = true := (Finset.mem_filter.mp (hTsub hc)).2
      simp only [localExpWeight, hv, ↓reduceIte]
    · refine Finset.prod_congr rfl fun c hc => ?_
      rw [swapComplete_localAssign_of_notMem Φ (Finset.mem_sdiff.mp hc).2 ω]

private lemma prod_sum_biased_factor (Φ : CSPFormula V Q C) {T R : Finset C}
    (hdisjTR : Disjoint T R) :
    let Fset : C → Finset (Assignment V Q) := fun c =>
      if c ∈ R then Finset.univ.filter (fun a => Φ.satisfies c a = true) else Finset.univ
    let g : C → Assignment V Q → ℝ := fun c a =>
      if c ∈ T then (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))
      else localExpWeight Φ c a
    ∏ c : C, ∑ a ∈ Fset c, g c a =
      (∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) *
      (∏ b ∈ R, (1 - Φ.violProb b) / (1 + Φ.violProb b)) := by
  intro Fset g
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  have hsplit : (Finset.univ : Finset C) = (T ∪ R) ∪ (Finset.univ \ (T ∪ R)) := by
    ext c; simp
  have hdisj1 : Disjoint (T ∪ R) (Finset.univ \ (T ∪ R)) := disjoint_sdiff_self_right
  rw [hsplit, Finset.prod_union hdisj1, Finset.prod_union hdisjTR]
  have h3 : ∏ c ∈ Finset.univ \ (T ∪ R), ∑ a ∈ Fset c, g c a = 1 := by
    refine Finset.prod_eq_one fun c hc => ?_
    have hcT : c ∉ T := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ h)
    have hcR : c ∉ R := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _ h)
    simp only [Fset, g, hcR, hcT, ↓reduceIte]
    exact sum_localExpWeight Φ c
  rw [h3, mul_one]
  congr 1
  · refine Finset.prod_congr rfl fun c hc => ?_
    have hcR : c ∉ R := Finset.disjoint_left.mp hdisjTR hc
    have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
    simp only [Fset, g, hcR, hc, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt hQpos, show 1 + Φ.violProb c ≠ 0 by linarith]
  · refine Finset.prod_congr rfl fun b hb => ?_
    have hbT : b ∉ T := Finset.disjoint_right.mp hdisjTR hb
    simp only [Fset, g, hb, hbT, ↓reduceIte]
    exact sum_localExpWeight_sat Φ b

omit [∀ v, Nonempty (Q v)] in
private lemma sum_filter_biased_product (Φ : CSPFormula V Q C) (T R : Finset C)
    (A : Finset (Assignment V Q))
    [DecidablePred fun ω : LocalSampleSpace V Q C =>
      (∀ b ∈ R, Φ.satisfies b (ω.localAssign b) = true) ∧ ω.completion ∈ A] :
    let Fset : C → Finset (Assignment V Q) := fun c =>
      if c ∈ R then Finset.univ.filter (fun a => Φ.satisfies c a = true) else Finset.univ
    let g : C → Assignment V Q → ℝ := fun c a =>
      if c ∈ T then (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))
      else localExpWeight Φ c a
    ∑ ω' ∈ Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
        (∀ b ∈ R, Φ.satisfies b (ω.localAssign b) = true) ∧ ω.completion ∈ A),
        ((∏ c ∈ T, (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))) *
          (∏ c ∈ Finset.univ \ T, localExpWeight Φ c (ω'.localAssign c))) *
          (Fintype.card (Assignment V Q) : ℝ)⁻¹ =
      uniformProb A * ∏ c : C, ∑ a ∈ Fset c, g c a := by
  intro Fset g
  have hprod_eq : ∀ σ : C → Assignment V Q,
      (∏ c ∈ T, (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))) *
        (∏ c ∈ Finset.univ \ T, localExpWeight Φ c (σ c)) =
      ∏ c : C, g c (σ c) := fun σ => by
    rw [← Finset.prod_sdiff (Finset.subset_univ T), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun c hc => by simp [g, (Finset.mem_sdiff.mp hc).2]
    · exact Finset.prod_congr rfl fun c hc => by simp [g, hc]
  have hbij :
      ∑ ω' ∈ Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
          (∀ b ∈ R, Φ.satisfies b (ω.localAssign b) = true) ∧ ω.completion ∈ A),
          ((∏ c ∈ T, (2 : ℝ) / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))) *
            (∏ c ∈ Finset.univ \ T, localExpWeight Φ c (ω'.localAssign c))) *
            (Fintype.card (Assignment V Q) : ℝ)⁻¹ =
      ∑ p ∈ (Fintype.piFinset Fset) ×ˢ A,
        (∏ c : C, g c (p.1 c)) * (Fintype.card (Assignment V Q) : ℝ)⁻¹ := by
    refine Finset.sum_bij (fun ω _ => localSampleSpaceEquiv V Q C ω) ?_
      (fun _ _ _ _ h => (localSampleSpaceEquiv V Q C).injective h) ?_
      (fun ω _ => by simp only [localSampleSpaceEquiv_apply, hprod_eq])
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨hR, hA⟩
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun c => ?_, hA⟩
      dsimp only [Fset]
      split_ifs with hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR c hc⟩
      · exact Finset.mem_univ _
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hpi, hA⟩
      refine ⟨(localSampleSpaceEquiv V Q C).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (localSampleSpaceEquiv V Q C).apply_symm_apply p⟩
      refine ⟨fun b hb => ?_, hA⟩
      have h := Fintype.mem_piFinset.mp hpi b
      simp only [Fset, hb, ↓reduceIte] at h
      exact (Finset.mem_filter.mp h).2
  rw [hbij, Finset.sum_product]
  simp_rw [Finset.sum_const, nsmul_eq_mul]
  have hfac : ∀ σ : C → Assignment V Q,
      (A.card : ℝ) * ((∏ c : C, g c (σ c)) * (Fintype.card (Assignment V Q) : ℝ)⁻¹) =
      ((A.card : ℝ) * (Fintype.card (Assignment V Q) : ℝ)⁻¹) * ∏ c : C, g c (σ c) :=
    fun _ => by ring
  simp_rw [hfac, ← Finset.mul_sum]
  rw [← Finset.prod_univ_sum (t := Fset) (f := g)]
  unfold uniformProb
  ring

variable [LinearOrder C]

/-- Exact biased-selection identity via `swapComplete Φ T` (Section 6.3.1, proof of
**Lemma 6.3** `lem:samp-tree-law`). -/
private lemma biasedLocalPMF_prob_event [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C)
    {𝒞 T : Finset C} {c₀ : C} (hT : T ∈ Φ.twoTrees 𝒞 c₀) (E : Finset (Assignment V Q)) :
    let R := canonicalRejected Φ 𝒞 c₀ T
    pmfProb (biasedLocalPMF Φ) (fun ω =>
        T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) R ∧
        completeAssign Φ T ω.localAssign ω.completion ∈ E) =
      uniformProb (Φ.allViolSet T ∩ E) *
        (∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) *
        (∏ b ∈ R, (1 - Φ.violProb b) / (1 + Φ.violProb b)) := by
  classical
  intro R
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, hT_tree⟩
  have hspec := canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  have hdisjTR : Disjoint T R := by
    have h := hspec.disjoint_accepted_rejected
    rwa [hfix] at h
  rw [pmfProb_eq_pmfExp, pmfExp_def, tsum_fintype]
  have hEq0 : ∑ ω : LocalSampleSpace V Q C, (biasedLocalPMF Φ ω).toReal *
        (if T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
            Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) R ∧
            completeAssign Φ T ω.localAssign ω.completion ∈ E then (1 : ℝ) else 0) =
      ∑ ω ∈ Finset.univ.filter (fun ω : LocalSampleSpace V Q C =>
          T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) R ∧
          completeAssign Φ T ω.localAssign ω.completion ∈ E),
        (∏ c : C, localExpWeight Φ c (ω.localAssign c)) *
          (Fintype.card (Assignment V Q) : ℝ)⁻¹ := by
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun ω _ => biasedLocalPMF_toReal Φ ω
  rw [hEq0, biasedLocalPMF_prob_event_bij Φ hT_sub hT_tree.indep hspec.rejected_sub hdisjTR E,
    sum_filter_biased_product Φ T R (Φ.allViolSet T ∩ E), prod_sum_biased_factor Φ hdisjTR]
  ring

section Stage1Law

variable [∀ v, DecidableEq (Q v)]

/-- Stage 1 outcome of **Algorithm 5** (`Propose`, Section 6.3.1, `alg:samp-propose`):
local-experiment $2$-tree generation and completion check.

**Modeling disclosure:** The query count `2 * (|T| + |R|) + |free^(1)(T)|` (or `2`) and the
step count `(maxWidth + 1) * ((maxDepDeg + 1) ^ 2 * |T| + 2)` are closed-form charges. They
are not accumulated from runs of the local experiment `localExpPMF`, whose geometric query
cost per constraint has expectation `2 / (1 + p_c) ≤ 2` (`localExpPMF_spec`). -/
@[expose] noncomputable def initialPropOutcome (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (ω : LocalSampleSpace V Q C) : CostedOutcome (Option (Finset C)) :=
  let S := violSetOfLocal Φ 𝒞 ω.localAssign
  if c₀ ∈ S then
    let T := canonicalTree Φ 𝒞 c₀ S
    let R := canonicalRejected Φ 𝒞 c₀ S
    let F := freeOne Φ 𝒞 c₀ T
    let q := 2 * (T.card + R.card) + F.card
    let t := (Φ.maxWidth 𝒞 + 1) * ((Φ.maxDepDeg 𝒞 + 1) ^ 2 * T.card + 2)
    if completeAssign Φ T ω.localAssign ω.completion ∈ Φ.solSet F then
      ⟨some T, q, t⟩
    else
      ⟨none, q, t⟩
  else
    ⟨none, 2, 2⟩

/-- Cost-tracked Stage 1 distribution of **Algorithm 5** (`Propose`, Section 6.3.1,
`alg:samp-propose`).

**Modeling disclosure:** This definition does **not** run `localExpPMF` along the lazy BFS of
Algorithm 5. It draws all local configurations at once from the closed-form product law
`biasedLocalPMF Φ`, whose per-constraint weight `localExpWeight` is the same formula as
`localExpFinalDraw`, the output law of `localExpPMF`. No lemma connects `initialPropPMF` to
runs of `localExpPMF`, and the costs are the closed-form charges of `initialPropOutcome`. -/
@[expose] noncomputable def initialPropPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    CostedPMF (Option (Finset C)) :=
  (biasedLocalPMF Φ).map (initialPropOutcome Φ 𝒞 c₀)

/-- Exact selection-and-completion law of Stage 1 of **Algorithm 5** (`Propose`, Section 6.3.1,
proof of **Lemma 6.3** `lem:samp-tree-law`). -/
theorem initialPropPMF_prob_some (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    pmfProb (initialPropPMF Φ 𝒞 c₀) (fun s => s.val = some T) =
      uniformProb (treeEvent Φ 𝒞 c₀ T) *
        (∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) *
        (∏ b ∈ canonicalRejected Φ 𝒞 c₀ T,
          (1 - Φ.violProb b) / (1 + Φ.violProb b)) := by
  classical
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨_, hc₀T, _⟩
  rw [initialPropPMF, pmfProb_map, treeEvent,
    ← biasedLocalPMF_prob_event Φ hT (Φ.solSet (freeOne Φ 𝒞 c₀ T))]
  refine pmfProb_congr (biasedLocalPMF Φ) fun ω => ?_
  have hchar := canonicalTree_violSetOfLocal_eq_iff Φ hT ω.localAssign
  dsimp only [initialPropOutcome]
  split_ifs with h0 hcomp
  · simp only [Option.some.injEq]
    constructor
    · intro hEq
      have ⟨h1, h2⟩ := hchar.mp ⟨h0, hEq⟩
      exact ⟨h1, h2, hEq ▸ hcomp⟩
    · rintro ⟨h1, h2, _⟩
      exact (hchar.mpr ⟨h1, h2⟩).2
  · simp only [false_iff]
    rintro ⟨h1, h2, h3⟩
    exact hcomp ((hchar.mpr ⟨h1, h2⟩).2.symm ▸ h3)
  · simp only [false_iff]
    rintro ⟨h1, _, _⟩
    exact h0 (h1 hc₀T)

end Stage1Law

/-! ### 3. Tentative 2-Tree Size Moment Bounds (Eq. 40 & Eq. 41) -/

/-- First and second moment bounds for the tentative $2$-tree size `|T|` under
`biasedLocalPMF Φ` (**Eq. 40** and **Eq. 41** in Section 6.3.1, proof of **Lemma 6.3**
`lem:samp-tree-law`, under **Condition 1.1**):
`E[|T|] ≤ 2 p / (1 - 2 p D^2)` and `E[|T|^2] ≤ 24 p`. -/
structure BiasedTreeSizeMoments (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (p : ℝ) (D : ℕ) : Prop where
  /-- **Eq. (40)**: expected tentative $2$-tree size `E[|T|] ≤ 2 p / (1 - 2 p D^2)`. -/
  first_le :
    pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) ≤
      2 * p / (1 - 2 * p * (D : ℝ) ^ 2)
  /-- **Eq. (41)**: second moment of tentative $2$-tree size `E[|T|^2] ≤ 24 p`. -/
  second_le :
    pmfExp (biasedLocalPMF Φ) (fun ω => ((selectedTreeSize Φ 𝒞 c₀ ω : ℝ) ^ 2)) ≤
      24 * p

private def biasedSplitAtEquiv (c : C) :
    LocalSampleSpace V Q C ≃
      Assignment V Q × (({x : C // x ≠ c} → Assignment V Q) × Assignment V Q) :=
  (localSampleSpaceEquiv V Q C).trans
    (((Equiv.piSplitAt c (fun _ : C => Assignment V Q)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))

private noncomputable def biasedRestWeight (Φ : CSPFormula V Q C) (c : C)
    (r : ({x : C // x ≠ c} → Assignment V Q) × Assignment V Q) : ℝ :=
  (∏ x : {x : C // x ≠ c}, localExpWeight Φ x.1 (r.1 x)) *
    (Fintype.card (Assignment V Q) : ℝ)⁻¹

omit [LinearOrder C] in
private lemma biasedLocalPMF_splitAt_toReal (Φ : CSPFormula V Q C) (c : C) (a : Assignment V Q)
    (r : ({x : C // x ≠ c} → Assignment V Q) × Assignment V Q) :
    (biasedLocalPMF Φ ((biasedSplitAtEquiv (V := V) (Q := Q) c).symm (a, r))).toReal =
      localExpWeight Φ c a * biasedRestWeight Φ c r := by
  let e := biasedSplitAtEquiv (V := V) (Q := Q) c
  rw [biasedLocalPMF_toReal]
  have ha : (e.symm (a, r)).localAssign c = a := by
    simp [e, biasedSplitAtEquiv, Equiv.piSplitAt_symm_apply]
  have hprod : ∏ x : C, localExpWeight Φ x ((e.symm (a, r)).localAssign x) =
      localExpWeight Φ c a * ∏ x : {x : C // x ≠ c}, localExpWeight Φ x.1 (r.1 x) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun x => localExpWeight Φ x ((e.symm (a, r)).localAssign x)) (Finset.mem_univ c), ha]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase c) (p := (· ≠ c)) (fun _ => by simp)]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [e, biasedSplitAtEquiv, Equiv.piSplitAt_symm_apply, x.2]
  rw [hprod]
  dsimp only [biasedRestWeight]
  ring

omit [LinearOrder C] in
private lemma sum_biasedRestWeight_eq_one (Φ : CSPFormula V Q C) (c : C) :
    ∑ r : ({x : C // x ≠ c} → Assignment V Q) × Assignment V Q, biasedRestWeight Φ c r = 1 := by
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  unfold biasedRestWeight
  rw [← Finset.sum_mul, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (x : {x : C // x ≠ c}) a => localExpWeight Φ x.1 a)]
  simp_rw [sum_localExpWeight]
  rw [Finset.prod_const_one, mul_one, mul_inv_cancel₀ (ne_of_gt hQpos)]

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] [Fintype C] in
private lemma mem_canonicalTree_iff_viol_and_examined (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {c₀ c : C} (hc₀ : c₀ ∈ 𝒞) (hcC : c ∈ 𝒞) (ω : LocalSampleSpace V Q C) :
    (c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
      c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) ↔
    (Φ.violates c (ω.localAssign c) = true ∧
      c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
      c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) := by
  constructor
  · rintro ⟨h0, hT⟩
    have hspec := canonicalTreeState_spec Φ hc₀ h0
    exact ⟨(Finset.mem_filter.mp (hspec.accepted_sub_D hT)).2, h0, Finset.mem_union_left _ hT⟩
  · rintro ⟨hv, h0, hex⟩
    have hcS : c ∈ violSetOfLocal Φ 𝒞 ω.localAssign := Finset.mem_filter.mpr ⟨hcC, hv⟩
    have hspec := canonicalTreeState_spec Φ hc₀ h0
    rcases Finset.mem_union.mp hex with hT | hR
    · exact ⟨h0, hT⟩
    · exact absurd hcS (Finset.disjoint_left.mp hspec.disjoint_rejected_D hR)

omit [LinearOrder C] in
private lemma biasedLocalPMF_prob_splitAt_prod (Φ : CSPFormula V Q C) (c : C)
    (P₁ : Assignment V Q → Prop)
    (P₂ : (({x : C // x ≠ c} → Assignment V Q) × Assignment V Q) → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    let e := biasedSplitAtEquiv (V := V) (Q := Q) c
    pmfProb (biasedLocalPMF Φ) (fun ω => P₁ (e ω).1 ∧ P₂ (e ω).2) =
      (∑ a ∈ Finset.univ.filter P₁, localExpWeight Φ c a) *
        ∑ r ∈ Finset.univ.filter P₂, biasedRestWeight Φ c r := by
  classical
  intro e
  rw [pmfProb_eq_pmfExp, pmfExp_def, tsum_fintype, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ a r,
      (biasedLocalPMF Φ (e.symm (a, r))).toReal *
        (if P₁ (e (e.symm (a, r))).1 ∧ P₂ (e (e.symm (a, r))).2 then (1 : ℝ) else 0) =
      (if P₁ a then localExpWeight Φ c a else 0) *
        (if P₂ r then biasedRestWeight Φ c r else 0) := fun a r => by
    rw [biasedLocalPMF_splitAt_toReal, Equiv.apply_symm_apply]
    by_cases h1 : P₁ a <;> by_cases h2 : P₂ r <;> simp [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter]

private lemma biasedLocalPMF_prob_mem_canonicalTree (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {c₀ c : C} (hc₀ : c₀ ∈ 𝒞) (hc : c ∈ 𝒞.erase c₀) :
    pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) =
      (2 * Φ.violProb c / (1 + Φ.violProb c)) *
        pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) := by
  classical
  have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
  have hcC : c ∈ 𝒞 := (Finset.mem_erase.mp hc).2
  let e := biasedSplitAtEquiv (V := V) (Q := Q) c
  let P_rest : (({x : C // x ≠ c} → Assignment V Q) × Assignment V Q) → Prop := fun r =>
    let ω₀ := e.symm (Classical.arbitrary (Assignment V Q), r)
    c₀ ∈ violSetOfLocal Φ 𝒞 ω₀.localAssign ∧
      c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω₀.localAssign)
  have hindep : ∀ ω : LocalSampleSpace V Q C,
      (c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) ↔ P_rest (e ω).2 := by
    intro ω
    have hagree : ∀ x, x ≠ c →
        (x ∈ violSetOfLocal Φ 𝒞 ω.localAssign ↔
          x ∈ violSetOfLocal Φ 𝒞 (e.symm (Classical.arbitrary _, (e ω).2)).localAssign) := by
      intro x hxc
      have hval : (e.symm (Classical.arbitrary _, (e ω).2)).localAssign x = ω.localAssign x := by
        have h1 : (e.symm (Classical.arbitrary _, (e ω).2)).localAssign x =
            (e.symm ((e ω).1, (e ω).2)).localAssign x := by
          simp [e, biasedSplitAtEquiv, Equiv.piSplitAt_symm_apply, hxc]
        rw [h1, Prod.mk.eta, e.symm_apply_apply]
      simp only [violSetOfLocal, Finset.mem_filter, hval]
    exact and_congr (hagree c₀ hne.symm) (mem_canonicalExamined_indep Φ 𝒞 _ _ hne hagree)
  have hL : pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) =
      pmfProb (biasedLocalPMF Φ) (fun ω => (e ω).1 ∈ Φ.violSet c ∧ P_rest (e ω).2) := by
    refine pmfProb_congr (biasedLocalPMF Φ) fun ω => ?_
    have hviol : Φ.violates c (ω.localAssign c) = true ↔ (e ω).1 ∈ Φ.violSet c := by
      simp [CSPFormula.violSet, e, biasedSplitAtEquiv]
    exact (mem_canonicalTree_iff_viol_and_examined Φ hc₀ hcC ω).trans
      (and_congr hviol (hindep ω))
  have hR : pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) =
      pmfProb (biasedLocalPMF Φ) (fun ω => True ∧ P_rest (e ω).2) :=
    pmfProb_congr (biasedLocalPMF Φ) fun ω =>
      (hindep ω).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  rw [hL, hR, biasedLocalPMF_prob_splitAt_prod Φ c (fun a => a ∈ Φ.violSet c) P_rest,
    biasedLocalPMF_prob_splitAt_prod Φ c (fun _ => True) P_rest,
    show Finset.univ.filter (fun a => a ∈ Φ.violSet c) = Φ.violSet c from by ext a; simp,
    Finset.filter_true, sum_localExpWeight, one_mul, sum_localExpWeight_viol]

omit [LinearOrder C] in
private lemma biasedLocalPMF_prob_root_violated (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) :
    pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign) =
      2 * Φ.violProb c₀ / (1 + Φ.violProb c₀) := by
  classical
  let e := biasedSplitAtEquiv (V := V) (Q := Q) c₀
  have hcongr : pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign) =
      pmfProb (biasedLocalPMF Φ) (fun ω => (e ω).1 ∈ Φ.violSet c₀ ∧ True) :=
    pmfProb_congr (biasedLocalPMF Φ) fun ω => by
      simp [violSetOfLocal, hc₀, CSPFormula.violSet, e, biasedSplitAtEquiv]
  rw [hcongr, biasedLocalPMF_prob_splitAt_prod Φ c₀ (fun a => a ∈ Φ.violSet c₀) (fun _ => True),
    show Finset.univ.filter (fun a => a ∈ Φ.violSet c₀) = Φ.violSet c₀ from by ext a; simp,
    Finset.filter_true, sum_biasedRestWeight_eq_one, mul_one, sum_localExpWeight_viol]

private lemma biasedLocalPMF_exp_selectedTreeSize_decomp (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {c₀ : C} (hc₀ : c₀ ∈ 𝒞) :
    pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) =
      pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign) +
        ∑ c ∈ 𝒞.erase c₀,
          pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
            c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) := by
  classical
  simp_rw [pmfProb_eq_pmfExp, pmfExp_def, tsum_fintype]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  congr 1
  by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign
  · have hspec := canonicalTreeState_spec Φ hc₀ h0
    simp only [selectedTreeSize, h0, ↓reduceIte, true_and, Finset.sum_boole]
    have hfilt : (𝒞.erase c₀).filter
          (fun c => c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) =
        (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)).erase c₀ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hne, _⟩, hT⟩ => ⟨hne, hT⟩,
        fun ⟨hne, hT⟩ => ⟨⟨hne, hspec.accepted_sub hT⟩, hT⟩⟩
    rw [hfilt, Finset.card_erase_of_mem hspec.c0_mem,
      Nat.cast_sub (Finset.card_pos.mpr ⟨c₀, hspec.c0_mem⟩)]
    ring
  · simp [selectedTreeSize, h0]

private lemma biasedLocalPMF_sum_examined_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {D : ℕ} (hc₀ : c₀ ∈ 𝒞) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) :
    ∑ c ∈ 𝒞.erase c₀,
      pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) ≤
    (D : ℝ) ^ 2 *
      pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by
  classical
  simp_rw [pmfProb_eq_pmfExp, pmfExp_def, tsum_fintype]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign
  · simp only [selectedTreeSize, h0, ↓reduceIte, true_and, Finset.sum_boole]
    have hspec := canonicalTreeState_spec Φ hc₀ h0
    have hsub : canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign) ⊆ 𝒞 :=
      Finset.union_subset hspec.accepted_sub hspec.rejected_sub
    have hfilt : (𝒞.erase c₀).filter
          (fun c => c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) =
        (canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)).erase c₀ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hne, _⟩, hx⟩ => ⟨hne, hx⟩, fun ⟨hne, hx⟩ => ⟨⟨hne, hsub hx⟩, hx⟩⟩
    rw [hfilt]
    exact_mod_cast card_canonicalExamined_erase_le Φ hc₀ h0 hD
  · simp [selectedTreeSize, h0]

private lemma biased_selectedTreeSize_first_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hc₀ : c₀ ∈ 𝒞) (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) ≤
      2 * p / (1 - 2 * p * (D : ℝ) ^ 2) := by
  have hp0 := hLLL.p_nonneg
  obtain ⟨hpΓ, _, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h2p_bound : ∀ c ∈ 𝒞, 2 * Φ.violProb c / (1 + Φ.violProb c) ≤ 2 * p := fun c hcC => by
    have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
    have hpc := hLLL.violProb_le c hcC
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hsum_le : ∑ c ∈ 𝒞.erase c₀,
        pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) ≤
      2 * p * ∑ c ∈ 𝒞.erase c₀,
        pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [biasedLocalPMF_prob_mem_canonicalTree Φ hc₀ hc]
    exact mul_le_mul_of_nonneg_right
      (h2p_bound c (Finset.mem_of_mem_erase hc)) (pmfProb_nonneg _ _)
  have hET_ineq :
      pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) ≤
      2 * p + 2 * p * (D : ℝ) ^ 2 *
        pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by
    calc pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ))
        = 2 * Φ.violProb c₀ / (1 + Φ.violProb c₀) + ∑ c ∈ 𝒞.erase c₀,
            pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
              c ∈ canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) := by
          rw [biasedLocalPMF_exp_selectedTreeSize_decomp Φ hc₀,
            biasedLocalPMF_prob_root_violated Φ hc₀]
      _ ≤ 2 * p + 2 * p * ∑ c ∈ 𝒞.erase c₀,
            pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
              c ∈ canonicalExamined Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)) :=
          add_le_add (h2p_bound c₀ hc₀) hsum_le
      _ ≤ 2 * p + 2 * p * ((D : ℝ) ^ 2 *
            pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (biasedLocalPMF_sum_examined_le Φ hc₀ hLLL.depDeg_le) (by linarith))
      _ = 2 * p + 2 * p * (D : ℝ) ^ 2 *
            pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒞 c₀ ω : ℝ)) := by ring
  have hden : 0 < 1 - 2 * p * (D : ℝ) ^ 2 := by
    have hD2 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      nlinarith
    have h1 : p * (D : ℝ) ^ 2 ≤ p * ((D : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hD2 hp0
    linarith
  rw [le_div_iff₀ hden]
  nlinarith

private lemma biasedLocalPMF_raw_tree_prob_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign) = T) ≤ (2 * p) ^ T.card := by
  classical
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, _, hT_tree⟩
  have heq : pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign) = T) =
      pmfProb (biasedLocalPMF Φ) (fun ω => T ⊆ violSetOfLocal Φ 𝒞 ω.localAssign ∧
        Disjoint (violSetOfLocal Φ 𝒞 ω.localAssign) (canonicalRejected Φ 𝒞 c₀ T) ∧
        completeAssign Φ T ω.localAssign ω.completion ∈
          (Finset.univ : Finset (Assignment V Q))) :=
    pmfProb_congr (biasedLocalPMF Φ) fun ω => by
      simp only [Finset.mem_univ, and_true]
      exact canonicalTree_violSetOfLocal_eq_iff Φ hT ω.localAssign
  rw [heq, biasedLocalPMF_prob_event Φ hT Finset.univ, Finset.inter_univ,
    uniformProb_allViolSet_of_indep Φ hT_sub hT_tree.indep, ← Finset.prod_mul_distrib]
  have hR_le1 :
      ∏ b ∈ canonicalRejected Φ 𝒞 c₀ T, (1 - Φ.violProb b) / (1 + Φ.violProb b) ≤ 1 := by
    calc ∏ b ∈ canonicalRejected Φ 𝒞 c₀ T, (1 - Φ.violProb b) / (1 + Φ.violProb b)
        ≤ ∏ _b ∈ canonicalRejected Φ 𝒞 c₀ T, (1 : ℝ) := Finset.prod_le_prod₀
          (fun b _ => by
            have hb0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
            have hb1 : Φ.violProb b ≤ 1 := by
              unfold CSPFormula.violProb uniformProb
              exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
            exact div_nonneg (by linarith) (by linarith))
          (fun b _ => by
            have hb0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
            rw [div_le_one (by linarith)]
            linarith)
      _ = 1 := Finset.prod_const_one
  have hT_le :
      ∏ c ∈ T, Φ.violProb c * ((2 : ℝ) / (1 + Φ.violProb c)) ≤ (2 * p) ^ T.card := by
    calc ∏ c ∈ T, Φ.violProb c * ((2 : ℝ) / (1 + Φ.violProb c))
        ≤ ∏ _c ∈ T, (2 * p) := Finset.prod_le_prod₀
          (fun c _ => by
            have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
            exact mul_nonneg hc0 (div_nonneg (by norm_num) (by linarith)))
          (fun c hc => by
            have hpc := hLLL.violProb_le c (hT_sub hc)
            have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
            have h1 : (2 : ℝ) / (1 + Φ.violProb c) ≤ 2 := by
              rw [div_le_iff₀ (by linarith)]
              linarith
            nlinarith)
      _ = (2 * p) ^ T.card := by simp only [Finset.prod_const]
  exact (mul_le_of_le_one_right (Finset.prod_nonneg fun c _ => by
    have hc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
    exact mul_nonneg hc0 (div_nonneg (by norm_num) (by linarith))) hR_le1).trans hT_le

private lemma biasedLocalPMF_exp_selectedTreeSize_sum_twoTrees (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    pmfExp (biasedLocalPMF Φ) (fun ω => f (selectedTreeSize Φ 𝒞 c₀ ω)) =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign) = T) * f T.card := by
  classical
  simp_rw [pmfProb_eq_pmfExp, pmfExp_def, tsum_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign
  · set T₀ := canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign)
    have hT₀ : T₀ ∈ Φ.twoTrees 𝒞 c₀ := canonicalTree_mem_twoTrees Φ hc₀ h0
    rw [Finset.sum_eq_single T₀]
    · simp [selectedTreeSize, h0, T₀]
    · intro T _ hne; simp [h0, T₀, hne.symm]
    · intro h; exact absurd hT₀ h
  · simp [selectedTreeSize, h0, hf0]

private lemma biased_selectedTreeSize_second_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hc₀ : c₀ ∈ 𝒞) (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    pmfExp (biasedLocalPMF Φ) (fun ω => ((selectedTreeSize Φ 𝒞 c₀ ω : ℝ) ^ 2)) ≤ 24 * p := by
  have hp0 := hLLL.p_nonneg
  have h2epD2 : 2 * Real.exp 1 * p * (D : ℝ) ^ 2 ≤ 1 / 2 := by
    have hD2 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      nlinarith
    have hcond := hLLL.lll
    dsimp only [CountingLLLCondition] at hcond
    have h1 : Real.exp 1 * p * (D : ℝ) ^ 2 ≤ Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hD2 (by positivity)
    linarith
  rw [biasedLocalPMF_exp_selectedTreeSize_sum_twoTrees Φ hc₀ (fun n => (n : ℝ) ^ 2) (by norm_num)]
  have hfiber : ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        pmfProb (biasedLocalPMF Φ) (fun ω => c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign ∧
          canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.localAssign) = T) * (T.card : ℝ) ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 𝒞.card,
        (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) *
          ((2 * p) ^ t * (t : ℝ) ^ 2) := by
    calc _ ≤ ∑ T ∈ Φ.twoTrees 𝒞 c₀, (2 * p) ^ T.card * (T.card : ℝ) ^ 2 :=
          Finset.sum_le_sum fun T hT =>
            mul_le_mul_of_nonneg_right (biasedLocalPMF_raw_tree_prob_le Φ hLLL hT) (sq_nonneg _)
      _ = _ := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 𝒞.card)]
          · refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
              Finset.sum_const, nsmul_eq_mul]
          · intro T hT
            rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
            exact Finset.mem_Icc.mpr
              ⟨Finset.card_pos.mpr ⟨c₀, hc₀T⟩, Finset.card_le_card hT_sub⟩
  refine hfiber.trans ?_
  calc ∑ t ∈ Finset.Icc 1 𝒞.card,
          (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) *
            ((2 * p) ^ t * (t : ℝ) ^ 2)
      ≤ 2 * p * ∑ t ∈ Finset.Icc 1 𝒞.card, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hstep := mul_le_mul_of_nonneg_right
          (card_twoTrees_size_le_exp Φ hLLL.depDeg_le c₀ ht1)
          (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * p) t) (sq_nonneg (t : ℝ)))
        refine hstep.trans ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
        simp only [Nat.add_sub_cancel]
        have heq : (Real.exp 1 * (D : ℝ) ^ 2) ^ m *
              ((2 * p) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) ^ 2)) =
            2 * p * ((((m + 1 : ℕ) : ℝ) ^ 2) * (2 * Real.exp 1 * p * (D : ℝ) ^ 2) ^ m) := by
          rw [pow_succ', mul_pow]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h2epD2 m) (sq_nonneg _)) (by linarith)
    _ ≤ 2 * p * 12 :=
        mul_le_mul_of_nonneg_left (sum_sq_mul_half_pow_Icc_le 𝒞.card) (by linarith)
    _ = 24 * p := by ring

/-- **Eq. (40) & Eq. (41)** (Section 6.3.1, proof of **Lemma 6.3** `lem:samp-tree-law`, under
**Condition 1.1**): expected tentative $2$-tree size `E[|T|] ≤ 2 p / (1 - 2 p D^2)` and
second moment `E[|T|^2] ≤ 24 p` under `biasedLocalPMF Φ`. -/
theorem biased_selectedTreeSize_moments (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hc₀ : c₀ ∈ 𝒞) (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    BiasedTreeSizeMoments Φ 𝒞 c₀ p D :=
  ⟨biased_selectedTreeSize_first_le Φ hc₀ hLLL hD,
   biased_selectedTreeSize_second_le Φ hc₀ hLLL hD⟩

end BiasedLocalSampling

end Papers.arxiv_2608_08616
