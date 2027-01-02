/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ScoreScaleTransfer
import Mathlib.Tactic

/-! # Variance bounds for the fitted population score covariance -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory Filter Real Set
open scoped Matrix.Norms.L2Operator Topology

variable {p q n : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Rows" => Fin n → EuclideanSpace ℝ I
local notation "design" r => viewData (observationColumns r) id

/-- The two ridge balance identities at a positive root give the manuscript's variance
floor and operator-norm bound for the covariance on a fresh observation. -/
theorem fittedScorePopulation_bounds_of_pos_root (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (dim : 2 ≤ Fintype.card I) {x y ℓ L C m : ℝ} (hℓ : 0 < ℓ)
    (hx : x ∈ Icc ℓ L) (hy : y ∈ Icc ℓ L) (hm : 0 ≤ m)
    (hxx : (S.toBlocks₁₁-m • 1).PosSemidef) (hyy : (S.toBlocks₂₂-m • 1).PosSemidef)
    (r : Rows) (hc : ‖empiricalGram (design r)‖ ≤ C)
    (hs : 0 < selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram (design r))) :
    let A := fittedScorePopulation S dim x y r
    ‖A‖ ≤ ‖S‖ / (2*ℓ) ∧ m/(2*(C+L)) ≤ A 0 0 ∧ m/(2*(C+L)) ≤ A 1 1 := by
  let G := empiricalGram (design r)
  let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) G
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  have ht := trainingScoreCovariance_eq_of_pos_root dim (hℓ.trans_le hx.1) (hℓ.trans_le hy.1)
    (design r) hs
  have ha := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) ht
  have hb := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) ht
  change a ⬝ᵥ (G.toBlocks₁₁ *ᵥ a) = 1/2 - x*‖toLp 2 a‖^2 at ha
  change b ⬝ᵥ (G.toBlocks₂₂ *ᵥ b) = 1/2 - y*‖toLp 2 b‖^2 at hb
  have hx' : a ⬝ᵥ ((G.toBlocks₁₁ + x • 1) *ᵥ a) = 1/2 := by
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dot_self_eq_normSq, ha, sub_add_cancel]
  have hy' : b ⬝ᵥ ((G.toBlocks₂₂ + y • 1) *ᵥ b) = 1/2 := by
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dot_self_eq_normSq, hb, sub_add_cancel]
  have hG := empiricalGram_posSemidef (design r)
  have hGx := hG.submatrix Sum.inl
  have hGy := hG.submatrix Sum.inr
  have hCx : ‖G.toBlocks₁₁‖ ≤ C := (marginal_opNorm_le G ⟨Sum.inl,Sum.inl_injective⟩).trans hc
  have hCy : ‖G.toBlocks₂₂‖ ≤ C := (marginal_opNorm_le G ⟨Sum.inr,Sum.inr_injective⟩).trans hc
  have hN := ridge_scoreCovariance_opNorm_bound G.toBlocks₁₁ S.toBlocks₁₁ G.toBlocks₂₂ S.toBlocks₂₂
    S.toBlocks₁₂ a b hℓ hGx hGy hx.1 hy.1 hx' hy'
  have hsym : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i j
    exact (hS.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  rw [← hsym, fromBlocks_toBlocks] at hN
  exact ⟨hN, ridge_scoreVariance_lower_bound _ _ a hGx hCx hℓ hx hm hxx hx',
    ridge_scoreVariance_lower_bound _ _ b hGy hCy hℓ hy hm hyy hy'⟩

section Limit
variable {pDim qDim : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- Under positive population marginal covariance lower bounds, the true fitted
variances are bounded away from zero and the leading sample root is positive
with probability tending to one. -/
theorem gaussian_fittedScore_bad_tendsto_zero
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (_hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n)
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    {m : ℝ} (hm : 0 < m) (hxx : ∀ n, ((S n).toBlocks₁₁-m • 1).PosSemidef)
    (hyy : ∀ n, ((S n).toBlocks₂₂-m • 1).PosSemidef) :
    ∃ v : ℝ, 0 < v ∧ ∃ B : ℝ, Tendsto (fun n ↦ (P n).real {ω |
      let A := fittedScorePopulation (S n) (dim n) (x n) (y n) (fun i ↦ R n i ω)
      B < ‖A‖ ∨ A 0 0 < v ∨ A 1 1 < v ∨
        ¬ 0 < selectedRidgeRoot (x n) (y n) ((0 : Fin 2).castLE (dim n))
          (empiricalGram (rowData (R n) ω))}) atTop (𝓝 0) := by
  let C := (gaussianDesignBound D (σ^2))^2
  have hC : 0 ≤ C := sq_nonneg _
  have hL := (hℓ.trans_le (hx 0).1).trans_le (hx 0).2
  refine ⟨m/(2*(C+L)), div_pos hm (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos hC hL)),
    σ^2/(2*ℓ), ?_⟩
  have hlim := ((tendsto_const_nhds (x := (1:ℝ))).sub hgap).add
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  simp only [sub_self,zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact .of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with n hdim hn
    let r (ω : Ω n) (i : Fin n) := R n i ω
    let G (ω : Ω n) := empiricalGram (rowData (R n) ω)
    let Gap := {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n) (G ω)}
    let Large := {ω | C < ‖G ω‖}
    let Bad := {ω |
      let A := fittedScorePopulation (S n) (dim n) (x n) (y n) (r ω)
      σ^2/(2*ℓ) < ‖A‖ ∨ A 0 0 < m/(2*(C+L)) ∨ A 1 1 < m/(2*(C+L)) ∨
        ¬ 0 < selectedRidgeRoot (x n) (y n) ((0 : Fin 2).castLE (dim n)) (G ω)}
    have hr : AEMeasurable r (P n) := .of_eval fun i ↦ (hlaw n i).aemeasurable
    have hgram : Measurable (fun r : Fin n → EuclideanSpace ℝ (Idx n) ↦ empiricalGram (design r)) := by
      apply measurable_jointGram.comp
      unfold observationColumns; fun_prop
    have hgap' : NullMeasurableSet Gap (P n) := hr.nullMeasurableSet_preimage
      (measurableSet_le measurable_const ((measurable_leadingRidgeGap (dim n) (x n) (y n)).comp hgram))
    have hlarge : (P n).real Large ≤ exp (-(n:ℝ)) :=
      (measureReal_mono (fun _ h ↦ Or.inl h)).trans
        (gaussian_sampleCovariance_tail (hS n) hn (R n) (hi n) (hlaw n) hD hdim (hM n))
    have hsub : Bad ⊆ Gapᶜ ∪ Large := by
      intro ω hbad
      by_cases hG : ω ∈ Gap
      · right
        by_contra hz
        have hhalf := half_leadingRidgeGap_le_root (G ω) (empiricalGram_posSemidef _)
          (dim n) (hℓ.trans_le (hx n).1) (hℓ.trans_le (hy n).1)
        have hpos := (half_pos (hg.trans_le hG)).trans_le hhalf
        obtain ⟨hN,hx',hy'⟩ := fittedScorePopulation_bounds_of_pos_root (S n) (hS n) (dim n)
          hℓ (hx n) (hy n) hm.le (hxx n) (hyy n) (r ω) (le_of_not_gt hz) hpos
        have hN' := hN.trans (div_le_div_of_nonneg_right (hM n) (by positivity))
        rcases hbad with h|h|h|h
        · exact (not_lt_of_ge hN') h
        · exact (not_lt_of_ge hx') h
        · exact (not_lt_of_ge hy') h
        · exact h hpos
      · exact Or.inl hG
    change (P n).real Bad ≤ 1 - (P n).real Gap + exp (-(n:ℝ))
    rw [← probReal_compl_eq_one_sub₀ hgap']
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hlarge))

end Limit
end Papers.arxiv_2612_50207
