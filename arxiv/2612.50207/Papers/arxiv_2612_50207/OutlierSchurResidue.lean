/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Residue of the inverse of a two-dimensional signal Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix
open scoped Topology

theorem signal_adjugate_of_unit_null {A : Matrix (Fin 2) (Fin 2) ℝ}
    {h : Fin 2 → ℝ} (hsym : A 1 0 = A 0 1) (hn : h ⬝ᵥ h = 1) (hk : A *ᵥ h = 0) :
    A.adjugate = A.trace • vecMulVec h h := by
  have hx := congrFun hk 0
  have hy := congrFun hk 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, hsym] at hx hy hn
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.smul_apply, vecMulVec_apply, hsym]
  · linear_combination -(A 1 1) * hn + h 1 * hy - h 0 * hx
  · linear_combination A 0 1 * hn - h 1 * hx - h 0 * hy
  · linear_combination A 0 1 * hn - h 1 * hx - h 0 * hy
  · linear_combination -(A 0 0) * hn + h 0 * hx - h 1 * hy

/-- The derivative of the determinant at a unit null vector is the trace times the
derivative of the quadratic form along that vector. -/
theorem hasDerivAt_det_of_unit_null
    {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ} {D : Matrix (Fin 2) (Fin 2) ℝ}
    {h : Fin 2 → ℝ} (hd : ∀ i j, HasDerivAt (fun t ↦ S t i j) (D i j) s)
    (hsym : S s 1 0 = S s 0 1) (hn : h ⬝ᵥ h = 1) (hk : S s *ᵥ h = 0)
    : HasDerivAt (fun t ↦ (S t).det) ((S s).trace * (h ⬝ᵥ (D *ᵥ h))) s := by
  let T := (S s).trace
  have hadj := signal_adjugate_of_unit_null hsym hn hk
  have entry (i j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) hadj
  have h00 : S s 1 1 = T * (h 0 * h 0) := by simpa [adjugate_fin_two, T, vecMulVec_apply] using entry 0 0
  have h11 : S s 0 0 = T * (h 1 * h 1) := by simpa [adjugate_fin_two, T, vecMulVec_apply] using entry 1 1
  have h01 : -S s 0 1 = T * (h 0 * h 1) := by simpa [adjugate_fin_two, T, vecMulVec_apply] using entry 0 1
  let d := T * (h ⬝ᵥ (D *ᵥ h))
  have hdet : HasDerivAt (fun t ↦ (S t).det) d s := by
    have hh := ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))
    simp only [det_fin_two]
    convert hh using 1
    dsimp [d, dotProduct, mulVec]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hsym,
      h00, h11, (neg_eq_iff_eq_neg.mp h01)]
    ring
  exact hdet

/-- At a simple determinant zero, the residue of the inverse signal Schur matrix is
the outer product of its unit null vector divided by the derivative along that vector. -/
theorem schur_inverse_residue_of_simple_det
    {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ} {D : Matrix (Fin 2) (Fin 2) ℝ}
    {h : Fin 2 → ℝ} (hd : ∀ i j, HasDerivAt (fun t ↦ S t i j) (D i j) s)
    (hsym : S s 1 0 = S s 0 1) (hn : h ⬝ᵥ h = 1) (hk : S s *ᵥ h = 0)
    (hzero : (S s).det = 0) (hsimple : deriv (fun t ↦ (S t).det) s ≠ 0) :
    Tendsto (fun t ↦ (t - s) • (S t)⁻¹) (𝓝[≠] s)
      (𝓝 ((h ⬝ᵥ (D *ᵥ h))⁻¹ • vecMulVec h h)) := by
  let T := (S s).trace
  let d := T * (h ⬝ᵥ (D *ᵥ h))
  have hadj := signal_adjugate_of_unit_null hsym hn hk
  have hdet : HasDerivAt (fun t ↦ (S t).det) d s := hasDerivAt_det_of_unit_null hd hsym hn hk
  have hd0 : d ≠ 0 := hdet.deriv ▸ hsimple
  have hslope : Tendsto (fun t ↦ (S t).det / (t - s)) (𝓝[≠] s) (𝓝 d) := by
    have hh := hasDerivAt_iff_tendsto_slope.mp hdet
    change Tendsto (fun t ↦ slope (fun z ↦ (S z).det) s t) _ _ at hh
    simpa only [slope_def_field, hzero, sub_zero] using hh
  have hcont : ContinuousAt S s := continuousAt_pi.mpr fun i ↦
    continuousAt_pi.mpr fun j ↦ (hd i j).continuousAt
  have ha : Tendsto (fun t ↦ (S t).adjugate) (𝓝[≠] s) (𝓝 (S s).adjugate) :=
    (continuous_id.matrix_adjugate.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (hslope.inv₀ hd0).smul ha
  have hT : T ≠ 0 := left_ne_zero_of_mul hd0
  change (S s).adjugate = T • vecMulVec h h at hadj
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, inv_div, div_eq_mul_inv,
    hadj, d, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ hT, mul_one] using hlim

end Papers.arxiv_2612_50207.SphericalDesign
