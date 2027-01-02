/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SmallestSchurSign
public import Papers.arxiv_2612_50207.CenteredRidgeHatKernel
public import Papers.arxiv_2612_50207.SignedSchurEigenvalue
import Mathlib.Tactic

/-! # The signed sample covariance matrix conditional on the second view -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder

/-- The observation projection for the two centering conventions. -/
noncomputable def schurObservationProjection (n : ℕ) (c : Bool) :
    Matrix (Fin n) (Fin n) ℝ := if c then sampleCenter n else 1

theorem schurObservationProjection_transpose (n : ℕ) (c : Bool) :
    (schurObservationProjection n c)ᵀ = schurObservationProjection n c := by
  cases c
  · simp [schurObservationProjection]
  · ext i j
    simp [schurObservationProjection,sampleCenter,Matrix.one_apply,eq_comm]

/-- The signed weight on the original observations. Only the second view enters
this matrix. Sample centering projects on both sides of the signed hat matrix. -/
noncomputable def fanJohnstoneSchurWeight {q : ℕ} (n : ℕ) (c : Bool)
    (Y : Matrix (Fin n) (Fin q) ℝ) (y t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let P := schurObservationProjection n c
  P * (t • 1 - t⁻¹ • ridgeHatMatrix n (P*Y) y) * P

theorem fanJohnstoneSchurWeight_isHermitian {q : ℕ} (n : ℕ) (c : Bool)
    (Y : Matrix (Fin n) (Fin q) ℝ) (y t : ℝ) :
    (fanJohnstoneSchurWeight n c Y y t).IsHermitian := by
  let P := schurObservationProjection n c
  have hP : Pᴴ = P := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact schurObservationProjection_transpose n c
  have hhat : (ridgeHatMatrix n (P*Y) y).IsHermitian := by
    simp only [ridgeHatMatrix, ← conjTranspose_eq_transpose_of_trivial]
    apply isHermitian_mul_mul_conjTranspose
    exact ((isHermitian_conjTranspose_mul_self _).add
      (isHermitian_one.smul (show IsSelfAdjoint ((n:ℝ)*y) from rfl))).inv
  have h := isHermitian_conjTranspose_mul_mul P
    ((isHermitian_one.smul (show IsSelfAdjoint t from rfl)).sub
      (hhat.smul (show IsSelfAdjoint t⁻¹ from rfl)))
  change (P * (t • 1 - t⁻¹ • ridgeHatMatrix n (P*Y) y) * P).IsHermitian
  rw [hP] at h
  exact h

/-- Signed covariance in the unprojected first-view data, with divisor n for
both centering conventions. -/
noncomputable def fanJohnstoneSignedCovariance {p q : ℕ} (n : ℕ) (c : Bool)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) (y t : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (n:ℝ)⁻¹ • (Xᵀ * fanJohnstoneSchurWeight n c Y y t * X)

/-- The observation-coordinate Schur complement is the sum of the scalar shift
and the signed sample covariance of the raw first view. -/
theorem signedSampleSchur_eq_fanJohnstone {p q : ℕ} (n : ℕ) (c : Bool)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) (x y t : ℝ) :
    signedSampleSchur n (schurObservationProjection n c*X) (schurObservationProjection n c*Y)
      x y t = (t*x) • 1 + fanJohnstoneSignedCovariance n c X Y y t := by
  simp only [signedSampleSchur,fanJohnstoneSignedCovariance,fanJohnstoneSchurWeight,
    transpose_mul,schurObservationProjection_transpose,Matrix.mul_assoc]

theorem fanJohnstoneSignedCovariance_isHermitian {p q : ℕ} (n : ℕ) (c : Bool)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) (y t : ℝ) :
    (fanJohnstoneSignedCovariance n c X Y y t).IsHermitian := by
  have h := signedSampleSchur_isHermitian n (schurObservationProjection n c*X)
    (schurObservationProjection n c*Y) 0 y t
  simpa only [signedSampleSchur_eq_fanJohnstone,mul_zero,zero_smul,zero_add] using h

/-- A scalar shift moves the least ordered eigenvalue by exactly that scalar,
including when the least eigenvalue is repeated. -/
theorem signedSampleSchurMinEigenvalue_eq_fanJohnstone {p q : ℕ} (n : ℕ) (c : Bool)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)
    (x y t : ℝ) (hp : 0<p) :
    signedSampleSchurMinEigenvalue n (schurObservationProjection n c*X)
        (schurObservationProjection n c*Y) x y hp t = t*x +
      (fanJohnstoneSignedCovariance_isHermitian n c X Y y t).eigenvalues₀
        ⟨p-1, by simpa using Nat.sub_lt hp zero_lt_one⟩ := by
  let A := fanJohnstoneSignedCovariance n c X Y y t
  let M := signedSampleSchur n (schurObservationProjection n c*X)
    (schurObservationProjection n c*Y) x y t
  have heq : M-A = (t*x) • 1 := by
    rw [show M = (t*x) • 1 + A from signedSampleSchur_eq_fanJohnstone n c X Y x y t]
    abel
  obtain ⟨hl,hh⟩ := hermitian_eigenvalue_increment_bounds
    (fanJohnstoneSignedCovariance_isHermitian n c X Y y t)
    (signedSampleSchur_isHermitian n (schurObservationProjection n c*X)
      (schurObservationProjection n c*Y) x y t) heq.ge heq.le
    ⟨p-1, by simpa using Nat.sub_lt hp zero_lt_one⟩
  exact sub_eq_iff_eq_add.mp (le_antisymm hh hl)

theorem ccaAnalysisRows_zero_eq_schurProjection {d n : ℕ} {Ω : Type*}
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (c : Bool) (ω : Ω) :
    ccaAnalysisRows R 0 c ω = schurObservationProjection n c * rowData R ω := by
  cases c <;> simp [ccaAnalysisRows,schurObservationProjection]

end Papers.arxiv_2612_50207
