/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.DyadicDeviation
public import Papers.arxiv_2612_42617.GaussianSpectralTransfer
public import Papers.arxiv_2612_42617.GaussianBlockEvents

/-! # Effective-rank concentration for a Gaussian sample covariance -/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

/-- A blockwise bound on a standard Gaussian design lifts to a dimension-uniform
effective-rank bound on every positive semidefinite population covariance. -/
theorem gaussianEffectiveRankTail_of_blockEvents {C : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ {n p k : ℕ} (I : Fin k → Finset (Fin p)) {u : ℝ}, 0 < n → 1 ≤ u →
      let r (i : Fin k) := Real.sqrt (((I i).card + u + (i : ℕ) + 4) / n)
      gaussianRows n (1 : Covariance p) {Z | ¬ ∀ i j (x y : Feature p),
        (∀ l, l ∉ I i → x l = 0) → (∀ l, l ∉ I j → y l = 0) →
        |x.ofLp ⬝ᵥ ((sampleCovariance Z - 1) *ᵥ y.ofLp)| ≤
          C * (r i + r j + r i * r j) * ‖x‖ * ‖y‖} ≤ ENNReal.ofReal (Real.exp (-u))) :
    GaussianEffectiveRankTail (24*C) := by
  apply gaussianEffectiveRankTail_of_diagonal
  intro n p d hn hd
  apply covarianceTailBound_diagonal_of_standard d hd
  dsimp only
  intro u hu
  let b := ‖diagonal d‖
  have hab := diagonal_entry_le_opNorm d
  by_cases hz : b = 0
  · have hd₀ : d = 0 := funext fun i => le_antisymm ((hab i).trans (le_of_eq hz)) (hd i)
    subst d
    simp [covarianceThreshold]
  · have hb : 0 < b := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let k := dyadicLevelCount b d
    let I (j : Fin k) := dyadicBlock b d j
    refine (measure_mono ?_).trans (hblock I hn hu)
    intro Z hbad hpair
    have hh := diagonalDeviation_le_of_blocks ((sampleCovariance_posSemidef Z).isHermitian.sub
      (Matrix.isHermitian_one : (1 : Covariance p).IsHermitian)) hb d hd hab hn hu hC hpair
    change covarianceThreshold ((24*C)*b) ((diagonal d).trace/b) n u <
      ‖diagonal (fun i => Real.sqrt (d i)) * (sampleCovariance Z - 1) *
        diagonal (fun i => Real.sqrt (d i))‖ at hbad
    apply hbad.not_ge
    simpa only [trace_diagonal] using hh

/-- An explicit universal constant for centered Gaussian sample covariance.
The result includes singular and zero covariance and allows any positive sample size. -/
theorem gaussianEffectiveRankTail : GaussianEffectiveRankTail 7200 := by
  rw [show (7200 : ℝ) = 24 * 300 by norm_num]
  apply gaussianEffectiveRankTail_of_blockEvents (C := 300) (by norm_num)
  intro n p k I u hn hu
  exact gaussianRows_blockControl_tail hn I hu

/-- The regularized fourth moment for Gaussian rows with no tail assumption. -/
theorem gaussian_regularizedDeviation_fourthMoment {n p : ℕ} (hn : 0 < n)
    {K : Covariance p} (hK : K.PosSemidef) {r : ℝ} (hr : 0 < r)
    (hsmall : (K * (regularizedPopulation K r)⁻¹).trace / n ≤ 1) :
    Integrable (fun X : Design n p => ‖regularizedDeviation K r X‖ ^ 4) (gaussianRows n K) ∧
    (∫ X, ‖regularizedDeviation K r X‖ ^ 4 ∂gaussianRows n K) ≤
      384 * Real.exp 1 * 7200 ^ 4 * ((K * (regularizedPopulation K r)⁻¹).trace / n) ^ 2 :=
  regularizedDeviation_fourthMoment_of_effectiveRank gaussianEffectiveRankTail
    (by norm_num) hn hK hr hsmall

end Papers.arxiv_2612_42617
