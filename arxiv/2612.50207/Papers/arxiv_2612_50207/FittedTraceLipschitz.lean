/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedTraceDataBound
import Mathlib.Tactic

/-! # Data Lipschitz constant for the smoothed trace correction -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin q
local notation "Data" => Matrix (Fin n) J ℝ

/-- For bandwidth at most one and dimension ratio at most D, each entry of the
complex fitted trace has Lipschitz constant 6D/(√ℓ √n η²) on the raw observations. -/
theorem fittedRidgeEntryTrace_bandwidth_sub_le {Ω Ω' : Type*}
    (R : Fin n → Ω → EuclideanSpace ℝ J) (R' : Fin n → Ω' → EuclideanSpace ℝ J)
    (m : EuclideanSpace ℝ J) (c : Bool) (ω : Ω) (ω' : Ω') (dim : 2 ≤ Fintype.card J)
    {l x y η D : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y)
    (hη : 0 < η) (hη' : η ≤ 1) (hD : ((p:ℝ)+q)/n ≤ D) (i j : Fin 2) :
    ‖fittedRidgeEntryTrace (ccaAnalysisRows R m c ω) dim x y η i j -
      fittedRidgeEntryTrace (ccaAnalysisRows R' m c ω') dim x y η i j‖ ≤
      (6*D / (Real.sqrt l * Real.sqrt n * η^2)) * ‖rowData R ω-rowData R' ω'‖ := by
  have hband : 4/η^2 + 2/η ≤ 6/η^2 := by
    field_simp [hη.ne']
    linarith
  apply (fittedRidgeEntryTrace_sub_le R R' m c ω ω' dim hl hx hy hη i j).trans
  calc
    _ ≤ (D*(6/η^2))*((Real.sqrt ((n:ℝ)*l))⁻¹ * ‖rowData R ω - rowData R' ω'‖) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hD hband (by positivity) ((by positivity : 0 ≤ ((p:ℝ)+q)/n).trans hD))
        (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n)]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring

/-- The same constant bounds the real trace matrix entries used in the estimator. -/
theorem smoothedRidgeTraceMatrix_data_sub_le {Ω Ω' : Type*}
    (R : Fin n → Ω → EuclideanSpace ℝ J) (R' : Fin n → Ω' → EuclideanSpace ℝ J)
    (m : EuclideanSpace ℝ J) (c : Bool) (ω : Ω) (ω' : Ω') (dim : 2 ≤ Fintype.card J)
    {l x y η D : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y)
    (hη : 0 < η) (hη' : η ≤ 1) (hD : ((p:ℝ)+q)/n ≤ D) (i j : Fin 2) :
    |smoothedRidgeTraceMatrix n (empiricalGram (ccaAnalysisRows R m c ω)) dim x y η i j -
      smoothedRidgeTraceMatrix n (empiricalGram (ccaAnalysisRows R' m c ω')) dim x y η i j| ≤
      (6*D / (Real.sqrt l * Real.sqrt n * η^2)) * ‖rowData R ω-rowData R' ω'‖ := by
  rw [← fittedRidgeEntryTrace_re _ _ (hl.trans_le hx) (hl.trans_le hy) hη,
      ← fittedRidgeEntryTrace_re _ _ (hl.trans_le hx) (hl.trans_le hy) hη, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (fittedRidgeEntryTrace_bandwidth_sub_le R R' m c ω ω' dim hl hx hy hη hη' hD i j)

/-- As a function on raw data matrices with Frobenius distance, each real trace
entry is globally Lipschitz. This is the map to which Gaussian concentration applies. -/
theorem smoothedRidgeTraceMatrix_data_lipschitzWith
    (m : EuclideanSpace ℝ J) (c : Bool) (dim : 2 ≤ Fintype.card J)
    {l x y η D : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y)
    (hη : 0 < η) (hη' : η ≤ 1) (hD : ((p:ℝ)+q)/n ≤ D) (i j : Fin 2) :
    LipschitzWith (Real.toNNReal (6*D / (Real.sqrt l * Real.sqrt n * η^2)))
      (fun U : Data ↦ smoothedRidgeTraceMatrix n (empiricalGram
        (ccaAnalysisRows (fun k (V : Data) ↦ WithLp.toLp 2 (V k)) m c U)) dim x y η i j) := by
  have hD' : 0 ≤ D := (by positivity : 0 ≤ ((p:ℝ)+q)/n).trans hD
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
  let rows (k : Fin n) (Z : Data) : EuclideanSpace ℝ J := WithLp.toLp 2 (Z k)
  exact smoothedRidgeTraceMatrix_data_sub_le rows rows m c U V dim hl hx hy hη hη' hD i j

end Papers.arxiv_2612_50207
