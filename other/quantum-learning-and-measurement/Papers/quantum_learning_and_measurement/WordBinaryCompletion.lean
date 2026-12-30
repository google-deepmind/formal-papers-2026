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

public import Papers.quantum_learning_and_measurement.WordBinaryCommon

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equal multipliers in an optimal completion

A scalar congruence followed by a positive rescaling multiplies the two
diagonal weights by reciprocal factors and preserves the off-diagonal
block. Optimality forces the weights to agree even when one vanishes.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.WordBinary

private theorem equal_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ r : ℝ, 0 < r → a + b ≤ r * a + r⁻¹ * b) : a = b := by
  by_contra hn
  have hs : 0 < a + b := by
    by_contra! ht
    exact hn (by linarith)
  have hd : 0 < 2 * a + b := by linarith
  have he : 0 < a + 2 * b := by linarith
  have h' := h ((a + 2 * b) / (2 * a + b)) (div_pos he hd)
  rw [inv_div] at h'
  field_simp at h'
  rw [le_div_iff₀ (by apply mul_pos <;> linarith)] at h'
  linarith only [h', mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hs]

variable {d : Type} [Fintype d] [DecidableEq d] {V : Submodule ℝ (Mat d)} {J P Q : Mat d}

omit [DecidableEq d] [Fintype d] in
theorem reciprocal [Finite d] {a b r : ℝ} (hr : 0 < r)
    (h : (fromBlocks (a • P) J Jᴴ (b • Q)).PosSemidef) :
    (fromBlocks ((r * a) • P) J Jᴴ ((r⁻¹ * b) • Q)).PosSemidef := by
  classical
  let _ := Fintype.ofFinite d
  have hp := h.mul_mul_conjTranspose_same
    (fromBlocks (r • (1 : Mat d)) (0 : Mat d) (0 : Mat d) (1 : Mat d))
  simp only [fromBlocks_multiply, fromBlocks_conjTranspose, conjTranspose_smul,
    star_trivial, conjTranspose_zero, conjTranspose_one, zero_mul, mul_zero, zero_add,
    add_zero, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul] at hp
  have hs := hp.smul (inv_nonneg.mpr hr.le)
  rw [mul_comm r a]
  simpa only [fromBlocks_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul,
    one_smul] using hs

theorem equal_completion [Nonempty d] (hv : traceless V) (J : Mat d) :
    0 ≤ support V J ∧ ∃ P Q, proc V P ∧ proc V Q ∧
      (fromBlocks (support V J • P) J Jᴴ (support V J • Q)).PosSemidef := by
  obtain ⟨hdual, hmin⟩ := (support_duality hv J).2
  obtain ⟨a,b,P,Q,ha,hb,hp,hq,hblock,he⟩ := hdual
  have hab : a = b := by
    refine equal_cost ha hb fun r hr => ?_
    have ht : dual V J ((r * a + r⁻¹ * b)/2) :=
      ⟨_, _, P, Q, mul_nonneg hr.le ha, mul_nonneg (inv_nonneg.mpr hr.le) hb,
        hp, hq, reciprocal hr hblock, rfl⟩
    linarith only [he, hmin ht]
  have h₁ : support V J = a := by linarith only [he,hab]
  rw [h₁]
  exact ⟨ha, P, Q, hp, hq, hab.symm ▸ hblock⟩


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
