/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeHatContraction
public import Papers.arxiv_2612_50207.HermitianEigenvalueContinuity

/-! # Continuity of the ridge hat spectrum in the observed data -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder

/-- The spectrum used in the finite Schur equation, with the indexing of
`Matrix.IsHermitian.eigenvalues`. This indexing differs from `eigenvalues₀` by a
fixed equivalence, independent of the matrix. -/
noncomputable def ridgeHatSpectrum {n q : ℕ} (hn : 0 < n) (y : ℝ) (hy : 0 < y)
    (Y : Matrix (Fin n) (Fin q) ℝ) : Fin n → ℝ :=
  (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).isHermitian.eigenvalues

/-- The ridge hat eigenvalues are nonnegative, including for a rank-deficient design. -/
theorem ridgeHatSpectrum_nonneg {n q : ℕ} (hn : 0 < n) (y : ℝ) (hy : 0 < y)
    (Y : Matrix (Fin n) (Fin q) ℝ) (j : Fin n) : 0 ≤ ridgeHatSpectrum hn y hy Y j :=
  (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).eigenvalues_nonneg j

/-- With a positive ridge penalty the hat matrix depends continuously on the observations. -/
theorem ridgeHatMatrix_continuous_data {r n q : ℕ} (hn : 0 < n) (y : ℝ) (hy : 0 < y) :
    Continuous (fun Y : Matrix (Fin r) (Fin q) ℝ ↦ ridgeHatMatrix n Y y) := by
  let D := fun Y : Matrix (Fin r) (Fin q) ℝ ↦
    Yᵀ * Y + ((n : ℝ)*y) • (1 : Matrix (Fin q) (Fin q) ℝ)
  have hD : Continuous D :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).add continuous_const
  have hinv : Continuous (fun Y ↦ (D Y)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro Y
    have hG : (Yᵀ*Y).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Y
    have hpos : (D Y).PosDef := PosDef.posSemidef_add hG
      (PosDef.one.smul (mul_pos (Nat.cast_pos.mpr hn) hy))
    have hr : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    exact (continuousAt_matrix_inv (D Y) (hr.symm ▸ continuousAt_inv₀ hpos.det_pos.ne')).comp
      hD.continuousAt
  exact (continuous_id.matrix_mul hinv).matrix_mul continuous_id.matrix_transpose

/-- The entire spectrum varies continuously, also when eigenvalues coincide. -/
theorem ridgeHatSpectrum_continuous {n q : ℕ} (hn : 0 < n) (y : ℝ) (hy : 0 < y) :
    Continuous (ridgeHatSpectrum (q := q) hn y hy) := by
  let A (Y : Matrix (Fin n) (Fin q) ℝ) : {A : Matrix (Fin n) (Fin n) ℝ // A.IsHermitian} :=
    ⟨_, (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).isHermitian⟩
  have hA : Continuous A := (ridgeHatMatrix_continuous_data hn y hy).subtype_mk _
  apply continuous_pi
  intro j
  exact (continuous_orderedHermitianEigenvalue _).comp hA

end Papers.arxiv_2612_50207
