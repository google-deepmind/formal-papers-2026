/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorSchurSeparation
public import Papers.arxiv_2612_50207.BulkResolventTraces
import Mathlib.Tactic

/-! # The four posterior Schur entries as Gaussian forms -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory

/-- Scaling the whole matrix scales its Schur complement by the same factor,
including for a singular bulk block, with Lean's totalized matrix inverse. -/
theorem signalSchurComplement_smul {ι : Type*} [Fintype ι]
    (H : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ) {c : ℝ} (hc : c ≠ 0) :
    signalSchurComplement (c • H) = c • signalSchurComplement H := by
  classical
  let D := H.toBlocks₂₂
  have hi : (c • D)⁻¹ = c⁻¹ • D⁻¹ := by
    by_cases hd : IsUnit D.det
    · let := invertibleOfNonzero hc
      simpa only [invOf_eq_inv] using Matrix.inv_smul D c hd
    · have hzero : D.det = 0 := not_ne_iff.mp (isUnit_iff_ne_zero.not.mp hd)
      have hd' : ¬ IsUnit (c • D).det := by simp [isUnit_iff_ne_zero, hzero]
      rw [nonsing_inv_apply_not_isUnit _ hd', nonsing_inv_apply_not_isUnit _ hd, smul_zero]
  change c • H.toBlocks₁₁ - (c • H.toBlocks₁₂) * (c • D)⁻¹ * (c • H.toBlocks₂₁) =
    c • (H.toBlocks₁₁ - H.toBlocks₁₂ * D⁻¹ * H.toBlocks₂₁)
  simp only [hi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc,
    mul_one, smul_sub]

local notation "I[" p "," q "]" => Fin (p+1) ⊕ Fin (q+1)

/-- The full posterior matrix in signal coordinates is a scalar multiple of the
shifted ridge pencil at the empirical oracle penalties. -/
theorem sphericalPosteriorSignalBlocks_eq_scaled_shifted {n p q : ℕ}
    (T : Matrix (Fin n) I[p,q] ℝ)
    (U : Matrix I[p,q] I[p,q] ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (hr : 1-ρ^2 ≠ 0) :
    let x := oracleRidgePenalty (((p+1 : ℕ) : ℝ)/n) ρ
    let y := oracleRidgePenalty (((q+1 : ℕ) : ℝ)/n) ρ
    sphericalPosteriorSignalBlocks n p q ρ (fun i ↦ WithLp.toLp 2 (T i)) U =
      (ρ / (1-ρ^2)) • empiricalShiftedBlocks T x y ρ U (SphericalDesign.order p q) := by
  let gx := (((p+1 : ℕ) : ℝ)/n)
  let gy := (((q+1 : ℕ) : ℝ)/n)
  let S := empiricalGram T
  let K := posteriorOracleMatrix S gx gy ρ
  let e := SphericalDesign.order p q
  let c := ρ / (1-ρ^2)
  have hcancel : c * ((1-ρ^2)/ρ) = 1 := by unfold c; field_simp
  let H := ρ • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (oracleRidgePenalty gx ρ)
    (oracleRidgePenalty gy ρ) - ridgeCrossMatrix S
  have hH : K = c • H := by
    rw [show H = ((1-ρ^2)/ρ) • K from oracle_ridge_pencil_identity _ _ _ _ hρ hr,
      smul_smul, hcancel, one_smul]
  change (Uᵀ*K*U).submatrix e e = c • (Uᵀ*H*U).submatrix e e
  rw [hH, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- At the empirical oracle penalties the posterior Schur complement is a scalar multiple
of the sample ridge pencil's Schur complement, in the same signal coordinates. -/
theorem sphericalPosteriorSchur_eq_scaled_shifted {n p q : ℕ} (T : Matrix (Fin n) I[p,q] ℝ)
    (U : Matrix I[p,q] I[p,q] ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (hr : 1-ρ^2 ≠ 0) :
    let x := oracleRidgePenalty (((p+1 : ℕ) : ℝ)/n) ρ
    let y := oracleRidgePenalty (((q+1 : ℕ) : ℝ)/n) ρ
    signalSchurComplement (sphericalPosteriorSignalBlocks n p q ρ
      (fun i ↦ WithLp.toLp 2 (T i)) U) =
      (ρ / (1-ρ^2)) • signalSchurComplement (empiricalShiftedBlocks T x y ρ U
        (SphericalDesign.order p q)) := by
  intro x y
  rw [sphericalPosteriorSignalBlocks_eq_scaled_shifted T U hρ hr]
  exact signalSchurComplement_smul _ (div_ne_zero hρ hr)

/-- The posterior bulk block is the same multiple of the ridge pencil computed on the
independent noise columns. -/
theorem SphericalDesign.RestoredPencil.posterior_bulk_eq_scaled_shifted
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p q r : ℕ}
    {T : Ω → Matrix (Fin n) I[p,q] ℝ} {U : Matrix I[p,q] I[p,q] ℝ} {ρ : ℝ}
    (H : SphericalDesign.RestoredPencil r P T U ρ) (hρ : ρ ≠ 0) (hr : 1-ρ^2 ≠ 0) (ω : Ω) :
    let x := oracleRidgePenalty (((p+1 : ℕ) : ℝ)/n) ρ
    let y := oracleRidgePenalty (((q+1 : ℕ) : ℝ)/n) ρ
    (sphericalPosteriorSignalBlocks n p q ρ (fun k ↦ WithLp.toLp 2 (T ω k)) U).toBlocks₂₂ =
      (ρ / (1-ρ^2)) • SphericalDesign.bulkShiftedPencil n (H.noise ω) x y ρ := by
  intro x y
  rw [sphericalPosteriorSignalBlocks_eq_scaled_shifted (T ω) U hρ hr]
  change (ρ / (1-ρ^2)) • (empiricalShiftedBlocks (T ω) x y ρ U _).toBlocks₂₂ = _
  rw [H.blocks ω x y ρ]
  exact congrArg ((ρ / (1-ρ^2)) • ·) (SphericalDesign.pencil_design n (H.noise ω) x y ρ).symm

/-- Each actual posterior Schur entry has one quadratic or bilinear signal form whose kernel
depends only on the bulk. Both the aspect ratios and the signal form use the original divisor. -/
theorem SphericalDesign.RestoredPencil.posterior_schur_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p q r : ℕ} {T : Ω → Matrix (Fin n) I[p,q] ℝ}
    {U : Matrix I[p,q] I[p,q] ℝ} {ρ : ℝ} (H : SphericalDesign.RestoredPencil r P T U ρ)
    (hρ : ρ ≠ 0) (hr : 1-ρ^2 ≠ 0) (ω : Ω) (i j : Fin 2) :
    let x := oracleRidgePenalty (((p+1 : ℕ) : ℝ)/n) ρ
    let y := oracleRidgePenalty (((q+1 : ℕ) : ℝ)/n) ρ
    signalSchurComplement (sphericalPosteriorSignalBlocks n p q ρ
      (fun k ↦ WithLp.toLp 2 (T ω k)) U) i j = ρ / (1-ρ^2) *
        (SphericalDesign.signalPenalty ρ x y i j + signalEntry n
          (sphericalSignalMap _ ρ i) (sphericalSignalMap _ ρ j)
          (SphericalDesign.effectiveBlock n x y ρ i j (H.noise ω)) (H.z ω)) := by
  intro x y
  rw [sphericalPosteriorSchur_eq_scaled_shifted (T ω) U hρ hr]
  exact congrArg (fun v : ℝ ↦ ρ / (1-ρ^2) * v) (H.schur_entry ω x y ρ i j)

end Papers.arxiv_2612_50207
