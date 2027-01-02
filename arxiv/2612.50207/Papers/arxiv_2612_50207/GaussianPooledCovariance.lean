/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PooledCovariance
import Mathlib.Tactic

/-! # The pooled covariance approximation for known means (Appendix B.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology Matrix.Norms.L2Operator

variable {pDim qDim : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

private theorem log_over_n_tendsto_zero : Tendsto (fun n : ℕ ↦ log n/n) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ log t/t) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp tendsto_natCast_atTop_atTop

private theorem sqrt_log_over_n_tendsto_zero : Tendsto (fun n : ℕ ↦ √(log n/n)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp log_over_n_tendsto_zero

/-- The sum of squared score errors is of order log(n)/n. The error of the
two by two pooled covariance in operator norm is of order √(log(n)/n).
Both bounds hold on the same event at a deterministic penalty pair. -/
theorem gaussian_pooledCovariance_rate
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n)
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∃ K L' : ℝ, 0 < K ∧ 0 < L' ∧ Tendsto (fun n ↦ (P n).real {ω |
      K*(log n/n) < pooledSquaredScoreError (dim n) (x n) (y n) (fun i ↦ R n i ω) ∨
      L'*√(log n/n) < pooledCovarianceError (dim n) (x n) (y n) (fun i ↦ R n i ω)})
      atTop (𝓝 0) := by
  obtain ⟨B,C,J,hB,hC,_,hgood⟩ := gaussian_exactDeletedCorrectionBounds_tendsto_one
    P R S hS hi hlaw dim x y hx hy hℓ hσ hM hg hD hd hgap
  refine ⟨C^2,C*(2*B+1),by positivity,by positivity,?_⟩
  have hupper := (tendsto_const_nhds (x := (1:ℝ))).sub hgood
  rw [sub_self] at hupper
  have hε : Tendsto (fun n : ℕ ↦ C*√(log n/n)) atTop (𝓝 0) := by
    simpa using sqrt_log_over_n_tendsto_zero.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact .of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℕ),hε.eventually_lt_const zero_lt_one] with n hn hs
    let r (ω : Ω n) (i : Fin n) := R n i ω
    let v : ℝ := log n/n
    let ε := C*√v
    let Good := {ω | exactDeletedCorrectionBounds (dim n) (x n) (y n) (g/2) B ε (J*v) (r ω)}
    let Bad := {ω | C^2*v < pooledSquaredScoreError (dim n) (x n) (y n) (r ω) ∨
      (C*(2*B+1))*√v < pooledCovarianceError (dim n) (x n) (y n) (r ω)}
    have hv : 0 ≤ v := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
    have hεn : 0 ≤ ε := mul_nonneg hC.le (sqrt_nonneg _)
    have hsq : ε^2 = C^2*v := by rw [show ε = C*√v from rfl,mul_pow,Real.sq_sqrt hv]
    have hlin : ε*(2*B+ε) ≤ (C*(2*B+1))*√v := by
      calc
        _ ≤ ε*(2*B+1) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hs.le) hεn
        _ = _ := by dsimp [ε]; ring
    have hsub : Bad ⊆ Goodᶜ := by
      intro ω hbad h
      obtain ⟨h₁,h₂⟩ := pooledErrors_of_correctionBounds (dim n) (hℓ.trans_le (hx n).1)
        (hℓ.trans_le (hy n).1) (half_pos hg) hB.le hεn (r ω) h
      exact hbad.elim (not_lt_of_ge (h₁.trans_eq hsq)) (not_lt_of_ge (h₂.trans hlin))
    have hm : AEMeasurable r (P n) := .of_eval fun i ↦ (hlaw n i).aemeasurable
    have hG : NullMeasurableSet Good (P n) := hm.nullMeasurableSet_preimage
      (measurableSet_exactDeletedCorrectionBounds (dim n) (x n) (y n) (g/2) B ε (J*v))
    change (P n).real Bad ≤ 1-(P n).real Good
    rw [← probReal_compl_eq_one_sub₀ hG]
    exact measureReal_mono hsub

/-- Equation (pooled-alo): for each positive tolerance the probability that
the operator norm of the pooled covariance error exceeds it tends to zero. -/
theorem gaussian_pooledCovariance_tendsto_zero
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n)
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω |
      δ < pooledCovarianceError (dim n) (x n) (y n) (fun i ↦ R n i ω)}) atTop (𝓝 0) := by
  obtain ⟨K,L',_,_,hrate⟩ := gaussian_pooledCovariance_rate P R S hS hi hlaw dim x y
    hx hy hℓ hσ hM hg hD hd hgap
  intro δ hδ
  have hlim : Tendsto (fun n : ℕ ↦ L'*√(log n/n)) atTop (𝓝 0) := by
    simpa using sqrt_log_over_n_tendsto_zero.const_mul L'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
  · exact .of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [hlim.eventually_lt_const hδ] with n hn
    exact measureReal_mono fun _ h ↦ Or.inr (hn.trans h)

end Papers.arxiv_2612_50207
