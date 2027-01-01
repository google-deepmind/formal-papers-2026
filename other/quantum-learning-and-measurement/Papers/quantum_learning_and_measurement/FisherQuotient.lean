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

public import Papers.quantum_learning_and_measurement.FisherCompletion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The one-copy quotient identity

The positive completion with lower diagonal X is compressed onto the
range of X. Its off-diagonal factors through X, so it yields an admissible
amplitude for every factor U of X, even in the presence of a kernel.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] {A X D Z L : Mat n}

/-- For a positive form, zero compression implies a zero column block. -/
lemma null_compression {R : Matrix n k ℂ} (h : A.PosSemidef) (he : Rᴴ * A * R = 0) :
    A * R = 0 := by
  classical
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [star_eq_conjTranspose] at hB
  have hz : B * R = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Rᴴ Bᴴ B, ← hB]
    exact he
  rw [hB, Matrix.mul_assoc, hz, Matrix.mul_zero]

lemma offdiag_support {R : Mat n} (h : (fromBlocks A Z Zᴴ X).PosSemidef)
    (hr : X * R = 0) : Z * R = 0 := by
  let B := fromRows (0 : Mat n) R
  have he : Bᴴ * (fromBlocks A Z Zᴴ X) * B = 0 := by
    rw [Matrix.mul_assoc]
    unfold B
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromBlocks_mul_fromRows,
      fromCols_mul_fromRows, hr, mul_zero, mul_zero, zero_add, zero_add,
      conjTranspose_zero, zero_mul, mul_zero, add_zero]
  have hz := null_compression h he
  unfold B at hz
  rw [fromBlocks_mul_fromRows, hr, mul_zero, mul_zero, zero_add, zero_add] at hz
  exact (fromRows_inj (hz.trans fromRows_zero.symm)).1

variable [DecidableEq n]

omit [DecidableEq n] in
/-- The Schur bound, without any nonsingularity assumption. -/
theorem supported_schur (h : (fromBlocks A Z Zᴴ X).PosSemidef) :
    ∃ L : Mat n, L * X = Z ∧ (A - L * X * Lᴴ).PosSemidef := by
  classical
  have hx := (psd_corner_right h).isHermitian
  obtain ⟨G,hG⟩ := inner_inverse hx
  let L := Z * G
  have hl : L * X = Z := by
    have hh : X * (1 - G * X) = 0 := by
      rw [mul_sub, mul_one, ← Matrix.mul_assoc, hG, sub_self]
    have hz := offdiag_support h hh
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hz
    exact hz.symm
  have hh := h.mul_mul_conjTranspose_same (fromCols (1 : Mat n) (-L))
  have h₁ : A + -L * Zᴴ = A - L * X * Lᴴ := by
    rw [← hl, conjTranspose_mul, hx.eq, neg_mul, ← Matrix.mul_assoc, sub_eq_add_neg]
  have h₂ : Z + -L * X = 0 := by rw [neg_mul, hl, add_neg_cancel]
  rw [fromCols_mul_fromBlocks, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows, one_mul, one_mul, h₁, h₂, conjTranspose_one, mul_one,
    zero_mul, add_zero] at hh
  exact ⟨L,hl,hh⟩

variable [Fintype k] {U W : Matrix n k ℂ}

omit [DecidableEq n] [Fintype n] in
/-- Convert a dual certificate to an amplitude derivative dominated by
its upper diagonal. -/
theorem velocity_of_completion [Finite n] (hX : X = U * Uᴴ)
    (hp : (fromBlocks A Z Zᴴ X).PosSemidef) (hz : Z + Zᴴ = (-2 : ℝ) • D) :
    ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ ∧ (A - (4 : ℝ) • (W * Wᴴ)).PosSemidef := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨L,hl,ha⟩ := supported_schur hp
  let W := (-1/2 : ℝ) • (L * U)
  have h₁ : L * U * Uᴴ = Z := by rw [Matrix.mul_assoc, ← hX, hl]
  have h₂ : U * (L * U)ᴴ = Zᴴ := by rw [← h₁, conjTranspose_mul (L * U),
      conjTranspose_conjTranspose]
  refine ⟨W,?_,?_⟩
  · unfold W
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, h₁, h₂,
      ← smul_add, hz, smul_smul, show (-1/2 : ℝ) * -2 = 1 by norm_num, one_smul]
  · unfold W
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_smul, show (4 : ℝ) * (-1/2) * (-1/2) = 1 by norm_num, one_smul, ← transport, ← hX]
    exact ha

variable [Nonempty n] {V : Submodule ℝ (Mat n)}

/-- The quotient identity with an actual optimizing velocity and an exact
upper radius s. No assumption on the total mass derivative is needed. -/
theorem optimal_amplitude (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    ∃ (W : Matrix n k ℂ) (s : ℝ), D = W * Uᴴ + U * Wᴴ ∧ 0 ≤ s ∧
      (∀ F, tester V F → rp F (W * Wᴴ) ≤ s ^ 2) ∧ 4 * s ^ 2 = jOne V X D := by
  obtain ⟨A,Z,hp,hz,he⟩ := first_completion hv hX had
  obtain ⟨W,hd,ha⟩ := velocity_of_completion hX hp hz
  have hj := jOne_nonneg hv hX hd
  let s := Real.sqrt (jOne V X D) / 2
  have hs : 4 * s ^ 2 = jOne V X D := by
    unfold s
    rw [div_pow, Real.sq_sqrt hj]
    ring
  refine ⟨W,s,hd,by unfold s; positivity,?_,hs⟩
  intro F hf
  have h := rp_nonneg hf.1 ha
  rw [rp_sub, rp_smul, he F hf, ← hs] at h
  linarith only [h]

/-- All valid amplitude radii, for a fixed amplitude of X. -/
def radii (V : Submodule ℝ (Mat n)) (U : Matrix n k ℂ) (D : Mat n) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ ∧
    ∀ F, tester V F → rp F (W * Wᴴ) ≤ s ^ 2}

/-- The least radius is attained and its square is exactly a quarter of
the supremal one-copy information. -/
theorem quotient_identity (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    ∃ s, IsLeast (radii V U D) s ∧ 4 * s ^ 2 = jOne V X D := by
  obtain ⟨W,s,hd,hs,hu,he⟩ := optimal_amplitude hv hX had
  refine ⟨s,⟨⟨hs,W,hd,hu⟩,?_⟩,he⟩
  rintro t ⟨ht,G,hG,hb⟩
  have h : jOne V X D ≤ 4 * t ^ 2 :=
    jOne_upper hv hX hG (fun F hf => mul_le_mul_of_nonneg_left (hb _ hf) (by norm_num))
  exact (sq_le_sq₀ hs ht).mp (by linarith only [h,he])


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
