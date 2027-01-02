/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianDeletedRoots
import Mathlib.Tactic

/-! # Transfer of a full ridge gap to all single deletions

Changing the sign of the second block of an eigenvector changes the sign of its root.
Thus a full gap of size g puts the leading root at least g/2 above zero. The two
root perturbation bounds of Appendix B.1 then apply to all omissions on one event.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I
local notation "M" => Matrix I I ℝ

/-- Reflection in the second block sends a signed ridge root to its negative. -/
theorem IsRidgeRoot.neg {S : M} {x y d : ℝ} (hd : IsRidgeRoot S x y d) :
    IsRidgeRoot S x y (-d) := by
  obtain ⟨w, hw, he⟩ := hd
  let J : M := diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
  let C := ridgeCrossMatrix S
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  have hJ : J * J = 1 := by
    rw [show J * J = _ from diagonal_mul_diagonal _ _]
    ext (a|a) (b|b) <;> simp [diagonal_apply, Matrix.one_apply]
  have hC : C * J = -(J * C) := by
    ext (a|a) (b|b) <;> simp [J, C, ridgeCrossMatrix, mul_diagonal, diagonal_mul]
  have hB : J * B = B * J := by
    ext (a|a) (b|b) <;> simp [J, B, ridgeMatrix, mul_diagonal, diagonal_mul]
  refine ⟨J *ᵥ w, ?_, ?_⟩
  · intro hz
    apply hw
    simpa only [mulVec_mulVec, hJ, one_mulVec, mulVec_zero] using
      congrArg (fun v ↦ J *ᵥ v) hz
  · change C *ᵥ (J *ᵥ w) = (-d) • (B *ᵥ (J *ᵥ w))
    change C *ᵥ w = d • (B *ᵥ w) at he
    rw [mulVec_mulVec, hC, neg_mulVec, ← mulVec_mulVec, he, mulVec_smul,
      mulVec_mulVec, hB, ← mulVec_mulVec, neg_smul]

/-- Difference between the two largest signed roots, counting multiplicities. -/
noncomputable def leadingRidgeGap (dim : 2 ≤ N) (x y : ℝ) (S : M) : ℝ :=
  selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S -
    selectedRidgeRoot x y ((1 : Fin 2).castLE dim) S

theorem measurable_leadingRidgeGap (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (leadingRidgeGap dim x y) :=
  (measurable_selectedRidgeRoot x y _).sub (measurable_selectedRidgeRoot x y _)

/-- The reflected second root is bounded above by the first, so the first root is
at least half the leading gap, including equality. -/
theorem half_leadingRidgeGap_le_root (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    leadingRidgeGap dim x y S / 2 ≤ selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S := by
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  let k := (1 : Fin 2).castLE dim
  have h₂ : IsRidgeRoot S x y (F.root k) := (isRidgeRoot_iff_exists_ordered_root S F).2 ⟨k, rfl⟩
  obtain ⟨l, hl⟩ := (isRidgeRoot_iff_exists_ordered_root S F).1 h₂.neg
  have h := F.decreasing (show (0 : Fin 2).castLE dim ≤ l from Nat.zero_le _)
  rw [hl] at h
  unfold leadingRidgeGap
  simp only [← hr]
  dsimp only [k] at h
  linarith

local notation "gram" r => empiricalGram (viewData (observationColumns r) id)

/-- Every fit after deleting one row has leading root at least a and gap at least b.
All deleted Grams use the original divisor n. -/
def allDeletedRidgeBounds (dim : 2 ≤ N) (x y a b : ℝ) (r : Fin n → E) : Prop :=
  ∀ i : Fin n, let S := leaveOneOutGram (viewData (observationColumns r) id) i
    a ≤ selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S ∧ b ≤ leadingRidgeGap dim x y S

theorem measurableSet_allDeletedRidgeBounds (dim : 2 ≤ N) (x y a b : ℝ) :
    MeasurableSet {r : Fin n → E | allDeletedRidgeBounds dim x y a b r} := by
  simp only [allDeletedRidgeBounds, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have h := measurable_leaveOneOutGram_rows (p := p) (q := q) i
  exact (measurableSet_le measurable_const ((measurable_selectedRidgeRoot x y _).comp h)).inter
    (measurableSet_le measurable_const ((measurable_leadingRidgeGap dim x y).comp h))

/-- Deterministic transfer on the event of simultaneous control of the two root changes. -/
theorem allDeletedRidgeBounds_of_gap (dim : 2 ≤ N) {x y g ε : ℝ}
    (hx : 0 < x) (hy : 0 < y) (r : Fin n → E)
    (hgap : g ≤ leadingRidgeGap dim x y (gram r)) (hε : ¬ topTwoRootChangeExceeds dim x y ε r) :
    allDeletedRidgeBounds dim x y (g/2 - ε) (g - 2*ε) r := by
  let Z := viewData (observationColumns r) id
  intro i
  have hb (j : Fin 2) :
      |selectedRidgeRoot x y (j.castLE dim) (leaveOneOutGram Z i) -
       selectedRidgeRoot x y (j.castLE dim) (empiricalGram Z)| ≤ ε :=
    le_of_not_gt fun h ↦ hε ⟨i, j, h⟩
  have h₁ := (abs_le.mp (hb 0)).1
  have h₂ := (abs_le.mp (hb 1)).2
  have hpos := half_leadingRidgeGap_le_root _ (empiricalGram_posSemidef Z) dim hx hy
  change g ≤ leadingRidgeGap dim x y (empiricalGram Z) at hgap
  change _ ≤ selectedRidgeRoot x y _ (leaveOneOutGram Z i) ∧
    _ ≤ leadingRidgeGap dim x y (leaveOneOutGram Z i)
  constructor
  · linarith only [hpos, hgap, h₁]
  · unfold leadingRidgeGap at hgap ⊢
    linarith only [hgap, h₁, h₂]

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem deleted_gap_probability (P : Measure Ω) [IsProbabilityMeasure P]
    (r : Ω → Fin n → E) (dim : 2 ≤ N) {x y g ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hε : ε ≤ g/4) :
    P.real {ω | g ≤ leadingRidgeGap dim x y (gram (r ω))} -
      P.real {ω | topTwoRootChangeExceeds dim x y ε (r ω)} ≤
    P.real {ω | allDeletedRidgeBounds dim x y (g/4) (g/2) (r ω)} := by
  apply sub_le_iff_le_add.mpr
  refine (measureReal_mono (μ := P) ?_).trans (measureReal_union_le _ _)
  intro ω hgap
  by_cases hb : topTwoRootChangeExceeds dim x y ε (r ω)
  · exact Or.inr hb
  · refine Or.inl fun i ↦ ?_
    obtain ⟨hp, hs⟩ := allDeletedRidgeBounds_of_gap dim hx hy (r ω) hgap hb i
    exact ⟨(by linarith : g/4 ≤ g/2-ε) |>.trans hp, (by linarith : g/2 ≤ g-2*ε) |>.trans hs⟩

/-- At a fixed pair of penalties the probability of all deleted bounds is at least
the probability of the full gap minus 16/n, once the root error is at most g/4. -/
theorem gaussian_allDeletedRidgeBounds_prob_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : M) (hS : S.PosSemidef) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (dim : 2 ≤ N) {x y σ ℓ g : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2) (hn : 0 < n) :
    let c := max 4 (2*σ/√ℓ)
    let b := c*√(log n/n)
    2*b^2 ≤ 1/2 → 8*b^2 ≤ g/4 →
    P.real {ω | g ≤ leadingRidgeGap dim x y (gram (fun i ↦ R i ω))} - 16/n ≤
      P.real {ω | allDeletedRidgeBounds dim x y (g/4) (g/2) (fun i ↦ R i ω)} := by
  intro c b hsmall hgap
  have ht := gaussian_topTwoRootDeletion_bound P R S hS hi hlaw dim hx hy hℓ hσ hM hn hsmall
  exact (sub_le_sub_left ht _).trans (deleted_gap_probability P _ dim
    (hℓ.trans_le hx) (hℓ.trans_le hy) hgap)

section Limit

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- A fixed positive full-sample gap with probability tending to one implies a positive
leading root and a positive gap simultaneously for every single deletion. -/
theorem gaussian_allDeletedRidgeBounds_tendsto_one
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (gram (fun i ↦ R n i ω))}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real {ω |
      allDeletedRidgeBounds (dim n) (x n) (y n) (g/4) (g/2) (fun i ↦ R n i ω)}) atTop (𝓝 1) := by
  let c := max 4 (2*σ/√ℓ)
  have hlog : Tendsto (fun n : ℕ ↦ log n / n) atTop (𝓝 0) := by
    have h : Tendsto (fun u : ℝ ↦ log u / u) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have hε := hlog.const_mul (8*c^2)
  rw [mul_zero] at hε
  have htail := gaussian_topTwoRootDeletion_tendsto_zero P R S hS hi hlaw dim x y hx hy hℓ hσ hM
  have hlow := hgap.sub htail
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [hε.eventually_lt_const (show 0 < g/4 by positivity)] with n hn
    exact deleted_gap_probability (P n) _ (dim n) (hℓ.trans_le (hx n)) (hℓ.trans_le (hy n)) hn.le
  · exact .of_forall fun _ ↦ measureReal_le_one

end Limit
end Papers.arxiv_2612_50207
