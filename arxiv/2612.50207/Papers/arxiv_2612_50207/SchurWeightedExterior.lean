/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurWeightedExteriorProbability
public import Papers.arxiv_2612_50207.SchurWeightedFinite
public import Papers.arxiv_2612_50207.CutoffSmoothedTrace
public import Papers.arxiv_2612_50207.SphericalExteriorLimit
import Mathlib.Tactic

/-! # Identification of the covariance-weighted resolvent outside the bulk -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- A fixed test of the weak limit identifies the exterior resolvent. The cutoff lies
strictly between the spectrum and the evaluation level, so its position does not
affect either the empirical trace on the gap event or the limiting integral. -/
theorem schurWeightedExterior_identification {p q m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (W : ∀ n, Ω n → Matrix (Fin (m n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (μ : VectorMeasure ℝ Two) (F : Two)
    (hm : Tendsto (fun n ↦ (m n:ℝ)/n) atTop (𝓝 1))
    (hpen : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n)
    (hweak : HasRidgeMatrixWeakLimit P (fun n ω ↦ bulkGram n (W n ω)) x y μ)
    {e t η : ℝ} (ht : e < t) (hη : 0 < η)
    (hgap : Tendsto (fun n ↦ P n {ω | ¬BulkExterior n (x n) (y n) t η (W n ω)}) atTop (𝓝 0))
    (hsupp : ∀ᵐ z ∂μ.variation, z ≤ e)
    (heff : ∀ i j, TendsToZeroInProbability P (fun n ω ↦
      (effectiveBlock n (x n) (y n) t i j (W n ω)).trace/n - F i j)) :
    F = dysonCoefficient t + dysonCoefficient t *
      (-(∫ᵛ z, (t-z)⁻¹ ∂•μ)) * dysonCoefficient t := by
  let τ := min η (t-e) / 2
  have hτ : 0 < τ := half_pos (lt_min hη (sub_pos.mpr ht))
  have hτη : 2*τ ≤ η := by dsimp [τ]; linarith only [min_le_left η (t-e)]
  have hτe : 2*τ ≤ t-e := by dsimp [τ]; linarith only [min_le_right η (t-e)]
  let χ := fixedEdgeCutoff t τ
  let f := -(cutoffInverseTest χ t hτ)
  have hmask (z : ℝ) (hz : z ≤ t-2*τ) : f z = -(t-z)⁻¹ := by
    have hχ := fixedEdgeCutoff_spec t hτ
    change -(cutoffInverseTest χ t hτ z) = _
    rw [cutoffInverseTest_apply χ hτ le_rfl hχ.2.2 z,hχ.2.1 z hz,one_mul]
  have hint : (∫ᵛ z, f z ∂•μ) = -(∫ᵛ z, (t-z)⁻¹ ∂•μ) := by
    rw [← VectorMeasure.integral_fun_neg]
    apply VectorMeasure.integral_congr_ae
    filter_upwards [hsupp] with z hz
    exact hmask z (by linarith only [hz,hτe])
  let E := dysonCoefficient t
  let A := fun n (ω : Ω n) (i j : Fin 2) ↦ (effectiveBlock n (x n) (y n) t i j (W n ω)).trace/n
  let M := fun n (ω : Ω n) ↦ ridgeMatrixTraceTest n (bulkGram n (W n ω)) (x n) (y n) f
  let φ := fun z : ℝ × Two ↦ z.1 • E + E*z.2*E
  let V := fun n ↦ {ω : Ω n | BulkExterior n (x n) (y n) t η (W n ω)}
  have hid := schurLimit_eq_of_event_identity P A M F (∫ᵛ z, f z ∂•μ) (fun n ↦ (m n:ℝ)/n)
    φ (by dsimp only [φ]; fun_prop) hm (signalSchurNormLimit_of_entries P A F heff) (hweak f) V hgap
  have h := hid (by
    filter_upwards [hpen] with n hxy
    intro ω hω
    have hroot := fun j ↦ show selectedRidgeRoot (x n) (y n) j (bulkGram n (W n ω)) + η ≤ t
      from hω j
    have hfinite := effectiveBlock_trace_eq_weighted_resolvent n (W n ω) hxy.1 hxy.2
      (t := t) (fun j ↦ ne_of_gt (by linarith only [hroot j,hη]))
    have htest : ridgeMatrixTraceTest n (bulkGram n (W n ω)) (x n) (y n) (fun z ↦ (z-t)⁻¹) =
        M n ω := by
      unfold M ridgeMatrixTraceTest
      apply congrArg ((n:ℝ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro j _
      rw [hmask _ (by linarith only [hroot j,hτη]), ← inv_neg, neg_sub]
    exact hfinite.trans (by rw [htest]))
  simpa only [φ,one_smul,hint] using h

end Papers.arxiv_2612_50207.SphericalDesign
