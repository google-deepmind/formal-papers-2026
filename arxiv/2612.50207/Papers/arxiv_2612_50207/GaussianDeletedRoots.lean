/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.MeasurableRidgeBasis
public import Papers.arxiv_2612_50207.GaussianFittedRow
public import Papers.arxiv_2612_50207.DeletedRowScore
import Mathlib.Tactic

/-! # Gaussian comparison of the first two full and deleted roots (Appendix B.1)

Two score bounds for each of the two directions suffice. A union bound retains the
maximum over all omitted observations. All Grams use known means and divisor n.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I

/-- Some single deletion changes one of the two leading signed roots by more than t. -/
def topTwoRootChangeExceeds (dim : 2 ≤ N) (x y t : ℝ) (r : Fin n → E) : Prop :=
  let Z := viewData (observationColumns r) id
  ∃ i : Fin n, ∃ j : Fin 2,
    t < |selectedRidgeRoot x y (j.castLE dim) (leaveOneOutGram Z i) -
      selectedRidgeRoot x y (j.castLE dim) (empiricalGram Z)|

/-- With divisor n, each retained Gram entry is a finite sum of measurable row products. -/
theorem measurable_leaveOneOutGram_rows (i : Fin n) :
    Measurable (fun r : Fin n → E ↦ leaveOneOutGram (viewData (observationColumns r) id) i) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  change Measurable (fun r : Fin n → E ↦ (n : ℝ)⁻¹ * ∑ j : ↥(Finset.univ.erase i), r j a * r j b)
  fun_prop

/-- The event defining the maximum root change is Borel in the observed rows. -/
theorem measurableSet_topTwoRootChangeExceeds (dim : 2 ≤ N) (x y t : ℝ) :
    MeasurableSet {r : Fin n → E | topTwoRootChangeExceeds dim x y t r} := by
  let Z := fun r : Fin n → E ↦ viewData (observationColumns r) id
  have hG : Measurable (fun r ↦ empiricalGram (Z r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  simp only [topTwoRootChangeExceeds, ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  let h := measurable_selectedRidgeRoot x y (j.castLE dim)
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((h.comp (measurable_leaveOneOutGram_rows i)).sub (h.comp hG)))

/-- In either of the first two leading spaces, a score bound on both basis vectors
bounds the sum of their squared scores by twice the squared bound. -/
theorem OrderedPencilBasis.topTwo_leading_score_sum_le {C B : Matrix I I ℝ} (F : OrderedPencilBasis C B)
    (dim : 2 ≤ N) (j : Fin 2) (h : (I → ℝ) → EuclideanSpace ℝ (Fin 2)) {b : ℝ}
    (hb : ∀ a : Fin 2, ‖h (F.basis (a.castLE dim))‖ ≤ b) :
    ∑ a, ‖h (F.leading (j.castLE dim) a)‖ ^ 2 ≤ 2*b^2 := by
  calc
    _ ≤ ∑ _ : Fin (j.val + 1), b^2 := by
      apply Finset.sum_le_sum
      intro a _
      have ha : a.val < 2 := by
        have ha' : a.val < j.val + 1 := a.isLt
        have hj := j.isLt
        omega
      rw [OrderedPencilBasis.leading_eq_basis]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb ⟨a.val, ha⟩) 2
    _ = (j.val + 1 : ℝ) * b^2 := by simp
    _ ≤ 2*b^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg b)
      have hj : j.val + 1 ≤ 2 := by have := j.isLt; omega
      exact_mod_cast hj

private theorem root_change_of_scores (dim : 2 ≤ N) {x y b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (r : Fin n → E) (hb : 2*b^2 ≤ 1/2)
    (hf : ∀ j : Fin 2, ∀ i, ‖fittedRowScore (selectedRidgeDirection x y (j.castLE dim))
        (observationColumns r) i‖ ≤ b)
    (hd : ∀ j : Fin 2, ∀ i, ‖omittedScore n (retainedRidgeDirection (Finset.univ.erase i) x y
        (j.castLE dim) (fun a ↦ r a.val)) (r i)‖ ≤ b) :
    ¬ topTwoRootChangeExceeds dim x y (8*b^2) r := by
  let Z := viewData (observationColumns r) id
  rintro ⟨i, j, hbad⟩
  let k := j.castLE dim
  let h := fun v ↦ rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) v i
  obtain ⟨F, hFr, hFw⟩ := selectedRidgeBasis_spec _ (empiricalGram_posSemidef Z) hx hy
  obtain ⟨D, hDr, hDw⟩ := selectedRidgeBasis_spec _
    (retainedGram_posSemidef (Finset.univ.erase i) (fun a ↦ Z a.val) id) hx hy
  let δ := ∑ a, ‖h (F.leading k a)‖^2
  let δ' := ∑ a, ‖h (D.leading k a)‖^2
  have hf' : δ ≤ 2*b^2 := F.topTwo_leading_score_sum_le dim j h (fun a ↦ by
    rw [hFw]
    exact hf a i)
  have hd' : δ' ≤ 2*b^2 := D.topTwo_leading_score_sum_le dim j h (fun a ↦ by
    rw [hDw]
    let w := retainedRidgeDirection (Finset.univ.erase i) x y (a.castLE dim) (fun t ↦ r t.val)
    have e : toLp 2 (Sum.elim ((Z.submatrix id Sum.inl) i) ((Z.submatrix id Sum.inr) i)) = r i := by
      ext (c|c) <;> rfl
    have hh := omittedScore_eq_rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) w i
    rw [e] at hh
    change ‖h w‖ ≤ b
    rw [show h w = omittedScore n w (r i) from hh.symm]
    exact hd a i)
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsmall := hf'.trans hb
  have hlt : δ < 1 := by linarith only [hsmall]
  obtain ⟨hlo, hup⟩ := leaveOneOut_ordered_root_comparison Z i hx hy k F D hlt
  change F.root k - 2*δ/(1-δ) ≤ D.root k at hlo
  change D.root k ≤ F.root k + 2*δ' at hup
  have hdiv : 2*δ/(1-δ) ≤ 4*δ := by
    apply (div_le_iff₀ (sub_pos.mpr hlt)).2
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hsmall)]
  change 8*b^2 < |selectedRidgeRoot x y k (leaveOneOutGram Z i) -
    selectedRidgeRoot x y k (empiricalGram Z)| at hbad
  rw [← hFr, show selectedRidgeRoot x y k (leaveOneOutGram Z i) = D.root k from (hDr k).symm] at hbad
  exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) hbad

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite-sample form of eq:deleted-roots. The maximum ranges over all n omissions
and both leading roots. The common score threshold is b = c √(log n / n). -/
theorem gaussian_topTwoRootDeletion_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (dim : 2 ≤ N) {x y σ ℓ : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2) (hn : 0 < n) :
    let c := max 4 (2*σ/√ℓ)
    let b := c*√(log n / n)
    2*b^2 ≤ 1/2 →
    P.real {ω | topTwoRootChangeExceeds dim x y (8*b^2) (fun i ↦ R i ω)} ≤ 16/n := by
  intro c b hb
  let F (j : Fin 2) := selectedRidgeDirection x y (j.castLE dim)
  let D (j : Fin 2) (i : Fin n) := retainedRidgeDirection (Finset.univ.erase i) x y (j.castLE dim)
  let A (j : Fin 2) := {ω | ∃ i, 4*√(log n/n) <
    ‖fittedRowScore (F j) (observationColumns (fun a ↦ R a ω)) i‖}
  let B (j : Fin 2) := {ω | ∃ i, (2*σ/√ℓ)*√(log n/n) <
    ‖omittedScore n (D j i (retainedRows R (Finset.univ.erase i) ω)) (R i ω)‖}
  have hmA (j : Fin 2) : P.real (A j) ≤ 4/n := gaussian_fittedRowScore_log_bound P R S hi hlaw
    (F j) (measurable_selectedRidgeDirection _ _ _) (hℓ.le.trans hx) (hℓ.le.trans hy)
    (.of_forall fun _ ↦ fullRidgeDirection_normalized _ _ (hℓ.trans_le hx) (hℓ.trans_le hy) _ _) hn
  have hmB (j : Fin 2) : P.real (B j) ≤ 4/n := gaussian_leaveOneOutScore_log_bound P R S hS hi hlaw
    (D j) (fun _ ↦ measurable_retainedRidgeDirection _ _ _ _) hx hy hσ hM hℓ
    (fun _ ↦ .of_forall fun _ ↦
      retainedRidgeDirection_normalized _ _ _ (hℓ.trans_le hx) (hℓ.trans_le hy) _ _) hn
  have hsub : {ω | topTwoRootChangeExceeds dim x y (8*b^2) (fun i ↦ R i ω)} ⊆
      ⋃ j, A j ∪ B j := by
    intro ω hω
    by_contra h
    have hab (j : Fin 2) := fun (hs : ω ∈ A j ∪ B j) ↦ h (mem_iUnion.mpr ⟨j, hs⟩)
    apply root_change_of_scores dim (hℓ.trans_le hx) (hℓ.trans_le hy) _ hb _ _ hω
    · intro j i
      exact (le_of_not_gt fun e ↦ hab j (Or.inl ⟨i, e⟩)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
    · intro j i
      exact (le_of_not_gt fun e ↦ hab j (Or.inr ⟨i, e⟩)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin 2, (4/(n:ℝ) + 4/n) := Finset.sum_le_sum fun j _ ↦
      (measureReal_union_le _ _).trans (add_le_add (hmA j) (hmB j))
    _ = _ := by rw [Fin.sum_univ_two]; ring

section Limit

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- For a triangular Gaussian array the probability of exceeding a fixed multiple of
log(n)/n tends to zero, simultaneously for every single deletion and both leading roots. -/
theorem gaussian_topTwoRootDeletion_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n))
    (x y : ℕ → ℝ) {σ ℓ : ℝ} (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) :
    let c := max 4 (2*σ/√ℓ)
    Tendsto (fun n ↦ (P n).real {ω | topTwoRootChangeExceeds (dim n) (x n) (y n)
      (8*c^2*(log n / n)) (fun i ↦ R n i ω)}) atTop (𝓝 0) := by
  intro c
  have hlog : Tendsto (fun n : ℕ ↦ log n / n) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ log t / t) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, 2*c^2*(log n/n) < 1/2 := by
    have h := hlog.const_mul (2*c^2)
    rw [mul_zero] at h
    exact h.eventually_lt_const (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (16 : ℝ))
  · exact .of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall] with n hn hs
    have hz : 0 ≤ log n / n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
    have he : (c*√(log n/n))^2 = c^2*(log n/n) := by rw [mul_pow, Real.sq_sqrt hz]
    have h := gaussian_topTwoRootDeletion_bound (P n) (R n) (S n) (hS n) (hi n) (hlaw n)
      (dim n) (hx n) (hy n) hℓ hσ (hM n) hn
    change 2*(c*√(log n/n))^2 ≤ 1/2 →
      (P n).real {ω | topTwoRootChangeExceeds (dim n) (x n) (y n)
      (8*(c*√(log n/n))^2) (fun i ↦ R n i ω)} ≤ 16/n at h
    simpa only [he, ← mul_assoc] using h (by rw [he, ← mul_assoc]; exact hs.le)

end Limit
end Papers.arxiv_2612_50207
