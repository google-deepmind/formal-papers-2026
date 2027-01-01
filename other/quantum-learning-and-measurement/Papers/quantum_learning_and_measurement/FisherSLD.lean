/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.FisherSpectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact optimum at a positive definite total effect

Diagonalizing the half logarithmic derivative supplies both an admissible
velocity and a measurement with one outcome per row. Its information
equals four times the tested squared amplitude norm, even if some rows
have zero probability.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] [DecidableEq n] {A B F D X R S : Mat n}

lemma sandwich_injective (h : R * S = 1) (he : S * A * Sᴴ = S * B * Sᴴ) : A = B := by
  have hh : Sᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul, h, conjTranspose_one]
  have h' (A : Mat n) : R * (S * A * Sᴴ) * Rᴴ = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul, Matrix.mul_assoc, hh, mul_one]
  exact (h' A).symm.trans ((congrArg (fun Z => R * Z * Rᴴ) he).trans (h' B))

/-- Measure the rows of an experiment amplitude. -/
def rowEffect (S : Mat n) (i : n) : Mat n := Sᴴ * single i i 1 * S

lemma rowEffect_psd (S : Mat n) (i : n) : (rowEffect S i).PosSemidef := by
  have hp : (single i i 1 : Mat n).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (single i i 1 : Mat n)
    rwa [conjTranspose_single, star_one, single_mul_single_same, one_mul] at h
  exact hp.conjTranspose_mul_mul_same S

lemma rowEffect_sum (S : Mat n) : ∑ i, rowEffect S i = Sᴴ * S := by
  unfold rowEffect
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_single_one, mul_one]

lemma rowEffect_rp (S X : Mat n) (i : n) : rp (rowEffect S i) X = ((S * X * Sᴴ) i i).re := by
  rw [rp, rowEffect, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm Sᴴ,
    Matrix.mul_assoc (single _ _ _), trace_single_mul, one_smul]

variable [Fintype k] {U W W₀ : Matrix n k ℂ} {d : n → ℝ}

/-- At a positive definite total, put the logarithmic derivative into
diagonal form simultaneously with the lifted amplitude equation. -/
theorem diagonal_velocity (hF : F.PosDef) (hD : D = W₀ * Uᴴ + U * W₀ᴴ) :
    ∃ (W : Matrix n k ℂ) (G : Mat n) (d : n → ℝ), D = W * Uᴴ + U * Wᴴ ∧
      F = Gᴴ * G ∧ G * W = diagonal (fun i => (d i : ℂ)) * (G * U) := by
  obtain ⟨S,R,hs,hr,hr'⟩ := invertible_factor hF
  obtain ⟨L,hL,hl⟩ := half_sld (S * U) (S * W₀)
  let W := R * (L * (S * U))
  have hw : S * W = L * (S * U) := by
    unfold W
    rw [← Matrix.mul_assoc, hr', Matrix.one_mul]
  have hd : D = W * Uᴴ + U * Wᴴ := by
    apply sandwich_injective hr
    rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      transport, transport, transport, transport, hl, hw, conjTranspose_mul L, hL.eq]
    simp only [Matrix.mul_assoc]
  obtain ⟨Q,d,h₁,h₂,he⟩ := real_spectrum hL
  refine ⟨W,Qᴴ * S,d,hd,?_,?_⟩
  · rw [hs, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q, h₂, one_mul]
  · rw [Matrix.mul_assoc, hw, ← he, Matrix.mul_assoc (Qᴴ * L) Q,
      Matrix.mul_assoc Qᴴ S U, ← Matrix.mul_assoc Q, h₂, Matrix.one_mul,
      Matrix.mul_assoc Qᴴ L]

omit [Fintype n] [DecidableEq n] [Fintype k] in
lemma scalar_saturation (d p : ℝ) :
    (d*p + p*d) ^ 2 / p = 4 * (d*p*d) := by
  by_cases hp : p = 0
  · simp [hp]
  · field_simp
    ring

theorem row_saturation (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hw : S * W = diagonal (fun i => (d i : ℂ)) * (S * U)) (i : n) :
    rp (rowEffect S i) D ^ 2 / rp (rowEffect S i) X =
      4 * rp (rowEffect S i) (W * Wᴴ) := by
  let L := diagonal (fun i => (d i : ℂ))
  have hl : Lᴴ = L := by
    rw [show L = diagonal (fun i => (d i : ℂ)) from rfl, diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have h₁ : S * (W * Uᴴ) * Sᴴ = L * (S * X * Sᴴ) := by
    rw [hX, transport, transport, hw, Matrix.mul_assoc]
  have h₂ : S * (U * Wᴴ) * Sᴴ = (S * X * Sᴴ) * L := by
    change S * W = L * (S * U) at hw
    rw [hX, transport, transport, hw, conjTranspose_mul, hl]
    simp only [Matrix.mul_assoc]
  have h₃ : S * (W * Wᴴ) * Sᴴ = L * (S * X * Sᴴ) * L := by
    change S * W = L * (S * U) at hw
    rw [hX, transport, transport, hw, conjTranspose_mul, hl]
    simp only [Matrix.mul_assoc]
  rw [hD, rp_add, rowEffect_rp, rowEffect_rp, rowEffect_rp, rowEffect_rp, h₁, h₂, h₃]
  unfold L
  rw [diagonal_mul, mul_diagonal, mul_diagonal, diagonal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  exact scalar_saturation _ _

omit [DecidableEq n] in
/-- Fixed positive definite total. The witness simultaneously minimizes
the tested amplitude energy and attains the information by a finite measurement. -/
theorem optimal_at_test (hF : F.PosDef) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    ∃ (W : Matrix n k ℂ) (H : n → Mat n), D = W * Uᴴ + U * Wᴴ ∧
      (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = F ∧
      oneFisher H X D = 4 * rp F (W * Wᴴ) := by
  classical
  obtain ⟨W₀,h₀⟩ := had
  obtain ⟨W,G,d,hd,hg,hw⟩ := diagonal_velocity hF h₀
  have he : (∑ i, rowEffect G i) = F := (rowEffect_sum G).trans hg.symm
  refine ⟨W,rowEffect G,hd,rowEffect_psd _,he,?_⟩
  rw [oneFisher, ← he, rp_comm, rp_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rp_comm (W * Wᴴ)]
  exact row_saturation hX hd hw i


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
