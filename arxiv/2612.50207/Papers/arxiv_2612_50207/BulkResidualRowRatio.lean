/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianBulkDysonResidual
import Mathlib.Tactic.Linarith

/-! # Empirical trace residuals with proportional Gaussian row counts -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

private theorem mean_le_of_pos_rows {p q m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (hm : 0 < m)
    (Z : Ω → Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (hZ : HasLaw (fun ω (k : Fin m × (Fin p ⊕ Fin q)) ↦ Z ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (a : Fin 2)
    {x y ℓ t D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 < t)
    (hD : (p : ℝ) + q ≤ D*n) :
    let err := fun ω ↦ |bulkTraceResidual n (Z ω) x y t a|
    Integrable err P ∧ (∫ ω, err ω ∂P) ≤ ((m : ℝ)/n) *
      (4 * ((t+1)^2/(t-1)) * Real.sqrt ((4*D+8)/(t*ℓ)^2) / Real.sqrt (n : ℝ)) := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ r => exact gaussian_bulkTraceResidual_mean_le n hn Z hZ a hℓ hx hy ht hD

/-- If the row count divided by the Gram divisor tends to one, both empirical
trace equations have integrable absolute residuals with vanishing means. -/
theorem gaussian_bulkTraceResidual_of_row_ratio {p q m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ∀ n, Ω n → Matrix (Fin (m n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (hZ : ∀ᶠ n in atTop, HasLaw (fun ω (k : Fin (m n) × (Fin (p n) ⊕ Fin (q n))) ↦
      Z n ω k.1 k.2) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) (a : Fin 2)
    {x y ℓ t D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 < t)
    (hD : ∀ᶠ n in atTop, (p n : ℝ) + q n ≤ D*n)
    (hm : Tendsto (fun n ↦ (m n : ℝ)/n) atTop (𝓝 1)) :
    (∀ᶠ n in atTop, Integrable (fun ω ↦ |bulkTraceResidual n (Z n ω) x y t a|) (P n)) ∧
    Tendsto (fun n ↦ ∫ ω, |bulkTraceResidual n (Z n ω) x y t a| ∂P n) atTop (𝓝 0) := by
  let K := 4 * ((t+1)^2/(t-1)) * Real.sqrt ((4*D+8)/(t*ℓ)^2)
  have hfinite : ∀ᶠ n in atTop,
      Integrable (fun ω ↦ |bulkTraceResidual n (Z n ω) x y t a|) (P n) ∧
      (∫ ω, |bulkTraceResidual n (Z n ω) x y t a| ∂P n) ≤
        ((m n : ℝ)/n) * (K / Real.sqrt (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0, hm.eventually_const_lt zero_lt_one, hZ, hD]
      with n hn hpos hZn hnD
    have hrows : 0 < m n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hpos
    exact mean_le_of_pos_rows n hn hrows (Z n) hZn a hℓ hx hy ht hnD
  have hi : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ ↦ ((m n : ℝ)/n) * (K / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hm.mul (hi.const_mul K)
  exact ⟨hfinite.mono fun _ h ↦ h.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (hfinite.mono fun _ h ↦ h.2)⟩

end Papers.arxiv_2612_50207.SphericalDesign
