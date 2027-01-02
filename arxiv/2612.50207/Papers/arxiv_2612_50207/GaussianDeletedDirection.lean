/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedDirection
import Mathlib.Tactic

/-! # Gaussian stability of the deleted leading direction (Appendix B.1)

All observations are centered at their known means. Both Grams use divisor n.
Only the omitted row varies in the maximum; each fit keeps its own ridge normalization.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I
local notation "design" r => viewData (observationColumns r) id

/-- Euclidean distance up to simultaneous sign between the full and deleted first vectors. -/
noncomputable def leaveOneOutDirectionDistance (dim : 2 ≤ N) (x y : ℝ)
    (r : Fin n → E) (i : Fin n) : ℝ :=
  let Z := design r
  let k := (0 : Fin 2).castLE dim
  let v := selectedRidgeDirection x y k (leaveOneOutGram Z i)
  let w := selectedRidgeDirection x y k (empiricalGram Z)
  min ‖toLp 2 (v - w)‖ ‖toLp 2 (v + w)‖

private theorem measurable_fullGram_rows :
    Measurable (fun r : Fin n → E ↦ empiricalGram (design r)) := by
  apply measurable_jointGram.comp
  unfold observationColumns
  fun_prop

theorem measurable_leaveOneOutDirectionDistance (dim : 2 ≤ N) (x y : ℝ) (i : Fin n) :
    Measurable (fun r ↦ leaveOneOutDirectionDistance dim x y r i) := by
  let h := measurable_selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
  have hv := h.comp (measurable_leaveOneOutGram_rows i)
  have hw := h.comp (measurable_fullGram_rows (n := n))
  let he := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
  exact ((he.comp (hv.sub hw)).norm).min ((he.comp (hv.add hw)).norm)

/-- A single design norm controls every scaled two-column deletion matrix. -/
theorem rowDeletionMatrix_opNorm_le_design (Z : Matrix (Fin n) I ℝ) (i : Fin n) :
    ‖rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i‖ ≤ ‖Z‖ / √n := by
  let a := (Z i) ∘ Sum.inl
  let b := (Z i) ∘ Sum.inr
  have hsum : ‖toLp 2 (Z i)‖^2 = ‖toLp 2 a‖^2 + ‖toLp 2 b‖^2 := by
    simp only [← dot_self_eq_normSq]
    exact dotProduct_block _ _
  have hs : ‖scoreMap a b‖ ≤ ‖toLp 2 (Z i)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [scoreMap_opNorm_sq, hsum]
    exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
  have hrow := Zᵀ.l2_opNorm_mulVec (EuclideanSpace.single i (1 : ℝ))
  change ‖toLp 2 (Zᵀ *ᵥ Pi.single i 1)‖ ≤ _ at hrow
  rw [mulVec_single_one, ← conjTranspose_eq_transpose_of_trivial Z, l2_opNorm_conjTranspose] at hrow
  have hrow' : ‖toLp 2 (Z i)‖ ≤ ‖Z‖ := by
    simpa [EuclideanSpace.single, PiLp.norm_single, Matrix.row_apply'] using hrow
  rw [rowDeletionMatrix, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hs.trans hrow') (by positivity)

/-- Constant obtained from the residual bound and the change of normalization.
Here A bounds the deletion matrix norm and a multiplies the omitted score rate. -/
noncomputable def deletedDirectionConstant (A a ℓ g : ℝ) : ℝ :=
  1 + √(2*(2*A*a)^2/(ℓ^2*(g/2)^2) + (a^2/2)^2/ℓ)

private theorem distance_of_score_and_design (dim : 2 ≤ N) (r : Fin n → E) (i : Fin n)
    {x y ℓ g A a u : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hZ : ‖design r‖ / √n ≤ A)
    (hgap : g ≤ leadingRidgeGap dim x y (empiricalGram (design r)))
    (hroot : ¬ topTwoRootChangeExceeds dim x y (g/2) r)
    (hscore : ‖omittedScore n (retainedRidgeDirection (Finset.univ.erase i) x y
        ((0 : Fin 2).castLE dim) (fun t ↦ r t.val)) (r i)‖ ≤ a*u) :
    leaveOneOutDirectionDistance dim x y r i ≤ deletedDirectionConstant A a ℓ g * u := by
  let Z := design r
  let X := Z.submatrix id Sum.inl
  let Y := Z.submatrix id Sum.inr
  let k := (0 : Fin 2).castLE dim
  let v := selectedRidgeDirection x y k (leaveOneOutGram Z i)
  let H := rowScore X Y v i
  have e : toLp 2 (Sum.elim (X i) (Y i)) = r i := by ext (c|c) <;> rfl
  have he := omittedScore_eq_rowScore X Y v i
  rw [e] at he
  have hh : ‖H‖ ≤ a*u := by change ‖rowScore X Y v i‖ ≤ _; rw [← he]; exact hscore
  have hU : ‖rowDeletionMatrix X Y i‖ ≤ A := (rowDeletionMatrix_opNorm_le_design Z i).trans hZ
  have hr := leaveOneOut_selectedResidual_norm_le Z i k (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hr' := hr.trans (show 2 * ‖rowDeletionMatrix X Y i‖ * ‖H‖ ≤ (2*A*a)*u by
    calc
      _ ≤ (2*A)*(a*u) := by gcongr
      _ = _ := by ring)
  have hh' : ‖H‖^2/2 ≤ (a^2/2)*u := by
    calc
      _ ≤ (a*u)^2/2 := by gcongr
      _ = (a^2/2)*u^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu1)])
        (by positivity)
  have hm := leaveOneOut_direction_distance_le Z i dim hℓ hx hy (show g/2 < g by linarith)
    hgap (le_of_not_gt fun h ↦ hroot ⟨i, 0, h⟩)
  rw [show g-g/2 = g/2 by ring] at hm
  apply hm.trans
  calc
    _ ≤ √(2*((2*A*a)*u)^2/(ℓ^2*(g/2)^2) + ((a^2/2)*u)^2/ℓ) := by
      gcongr
    _ = √(2*(2*A*a)^2/(ℓ^2*(g/2)^2) + (a^2/2)^2/ℓ)*u := by
      rw [show 2*((2*A*a)*u)^2/(ℓ^2*(g/2)^2) + ((a^2/2)*u)^2/ℓ =
        (2*(2*A*a)^2/(ℓ^2*(g/2)^2) + (a^2/2)^2/ℓ)*u^2 by ring,
        sqrt_mul (by positivity), sqrt_sq hu]
    _ ≤ _ := by unfold deletedDirectionConstant; nlinarith only [hu]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At a fixed penalty pair, the only failure probabilities in addition to the full
gap event are the Gaussian design, omitted score, and root comparison tails. -/
theorem gaussian_leaveOneOutDirectionDistance_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix I I ℝ) (hS : S.PosSemidef) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (dim : 2 ≤ N) {x y σ ℓ g D : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2) (hg : 0 < g)
    (hD : 0 ≤ D) (hd : (N : ℝ) ≤ D*n) (hn : 0 < n) :
    let A := gaussianDesignBound D (σ^2)
    let a := 2*σ/√ℓ
    let u := √(log n/n)
    let b := max 4 a * u
    u ≤ 1 → 2*b^2 ≤ 1/2 → 8*b^2 ≤ g/2 →
    P.real {ω | ∃ i, deletedDirectionConstant A a ℓ g * u <
      leaveOneOutDirectionDistance dim x y (fun j ↦ R j ω) i} ≤
    (1 - P.real {ω | g ≤ leadingRidgeGap dim x y (empiricalGram (rowData R ω))}) +
      exp (-(n:ℝ)) + 20/n := by
  intro A a u b hu1 hsmall hmove
  let G := {ω | g ≤ leadingRidgeGap dim x y (empiricalGram (rowData R ω))}
  let Zbad := {ω | A*√n < ‖rowData R ω‖}
  let B := {ω | topTwoRootChangeExceeds dim x y (8*b^2) (fun j ↦ R j ω)}
  let V (i : Fin n) := retainedRidgeDirection (Finset.univ.erase i) x y ((0 : Fin 2).castLE dim)
  let H := {ω | ∃ i, a*u < ‖omittedScore n (V i (retainedRows R (Finset.univ.erase i) ω)) (R i ω)‖}
  have hrows : AEMeasurable (fun ω i ↦ R i ω) P := .of_eval fun i ↦ (hlaw i).aemeasurable
  have hG : NullMeasurableSet G P := nullMeasurableSet_le aemeasurable_const
    (((measurable_leadingRidgeGap dim x y).comp measurable_fullGram_rows).comp_aemeasurable hrows)
  have hZ : P.real Zbad ≤ exp (-(n : ℝ)) := gaussian_design_opNorm_tail hS R hi hlaw hD hd hM
  have hB : P.real B ≤ 16/n :=
    gaussian_topTwoRootDeletion_bound P R S hS hi hlaw dim hx hy hℓ hσ hM hn hsmall
  have hH : P.real H ≤ 4/n := gaussian_leaveOneOutScore_log_bound P R S hS hi hlaw V
    (fun _ ↦ measurable_retainedRidgeDirection _ _ _ _) hx hy hσ hM hℓ
    (fun _ ↦ .of_forall fun _ ↦
      retainedRidgeDirection_normalized _ _ _ (hℓ.trans_le hx) (hℓ.trans_le hy) _ _) hn
  have hsub : {ω | ∃ i, deletedDirectionConstant A a ℓ g * u <
      leaveOneOutDirectionDistance dim x y (fun j ↦ R j ω) i} ⊆ ((Gᶜ ∪ Zbad) ∪ B) ∪ H := by
    rintro ω ⟨i, hdist⟩
    by_contra h
    have hgap : ω ∈ G := by
      by_contra h'
      exact h (Or.inl (Or.inl (Or.inl h')))
    have hz : ‖rowData R ω‖ ≤ A*√n := le_of_not_gt fun h' ↦ h (Or.inl (Or.inl (Or.inr h')))
    have hb : ω ∉ B := fun h' ↦ h (Or.inl (Or.inr h'))
    have hs : ω ∉ H := fun h' ↦ h (Or.inr h')
    apply (not_lt_of_ge (distance_of_score_and_design dim _ i hx hy hℓ hg
      (show 0 ≤ A by dsimp [A, gaussianDesignBound]; positivity)
      (sqrt_nonneg _) hu1
      ((div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hn))).2 hz) hgap ?_ ?_)) hdist
    · rintro ⟨j, k, he⟩
      exact hb ⟨j, k, hmove.trans_lt he⟩
    · exact le_of_not_gt fun h' ↦ hs ⟨i, h'⟩
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ ((P.real Gᶜ + P.real Zbad) + P.real B) + P.real H := by
      exact (measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ((1 - P.real G + exp (-(n:ℝ))) + 16/n) + 4/n := by
      rw [probReal_compl_eq_one_sub₀ hG]
      gcongr
    _ = _ := by ring

section Limit

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- With known means and a fixed positive full gap with probability tending to one,
a single constant times √(log n/n) bounds all one-deletion distances with probability
tending to one. The deterministic penalties and the covariance may vary with n. -/
theorem gaussian_leaveOneOutDirectionDistance_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g D : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun n ↦ (P n).real {ω | ∃ i,
      K * √(log n/n) < leaveOneOutDirectionDistance (dim n) (x n) (y n) (fun j ↦ R n j ω) i})
      atTop (𝓝 0) := by
  let c := max 4 (2*σ/√ℓ)
  let K := deletedDirectionConstant (gaussianDesignBound D (σ^2)) (2*σ/√ℓ) ℓ g
  refine ⟨K, by dsimp [K, deletedDirectionConstant]; positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ log n / n) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ log t / t) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ ↦ √(log n/n)) atTop (𝓝 0) := by
    simpa only [sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlog
  have hb : Tendsto (fun n : ℕ ↦ (c*√(log n/n))^2) atTop (𝓝 0) := by
    simpa using (hu.const_mul c).pow 2
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub hgap
  have htail := (hl.add (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)).add
    (tendsto_const_div_atTop_nhds_zero_nat (20:ℝ))
  simp only [sub_self, add_zero] at htail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
  · exact .of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [eventually_gt_atTop (0:ℕ), hd, hu.eventually_lt_const zero_lt_one,
      hb.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num),
      hb.eventually_lt_const (show 0 < g/16 by positivity)] with n hn hdim hu' hs hm
    exact gaussian_leaveOneOutDirectionDistance_tail (P n) (R n) (S n) (hS n) (hi n) (hlaw n)
      (dim n) (hx n) (hy n) hℓ hσ (hM n) hg hD hdim hn hu'.le
      (by change 2*(c*√(log n/n))^2 ≤ 1/2; linarith only [hs])
      (by change 8*(c*√(log n/n))^2 ≤ g/2; linarith only [hm])

end Limit
end Papers.arxiv_2612_50207
