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

public import Papers.quantum_learning_and_measurement.CombFactorSquare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Linear and quadratic parts of a tester score

Pointwise positivity and kernel compatibility follow from a square
root of the Choi matrix evaluated at the same frequency.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Frobenius
variable {I : Type} [Fintype I] {F J : Matrix I I ℂ}

/-- `linearTerm` is given by `(trace (F * X * J)).re`. -/
def linearTerm (F J X : Matrix I I ℂ) : ℝ := (trace (F * X * J)).re
/-- `gramTerm` is given by `(trace (F * X * J * Yᴴ)).re`. -/
def gramTerm (F J X Y : Matrix I I ℂ) : ℝ := (trace (F * X * J * Yᴴ)).re

theorem gramTerm_gram (V X Y : Matrix I I ℂ) :
    gramTerm F (V * Vᴴ) X Y = (trace (F * (X*V) * (Y*V)ᴴ)).re := by
  simp only [gramTerm, conjTranspose_mul, Matrix.mul_assoc]

theorem gramTerm_add (F J X Y W : Matrix I I ℂ) :
    gramTerm F J (X + Y) W = gramTerm F J X W + gramTerm F J Y W := by
  simp only [gramTerm, Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]

theorem gramTerm_smul (F J X Y : Matrix I I ℂ) (c : ℝ) :
    gramTerm F J (c • X) Y = c * gramTerm F J X Y := by
  simp only [gramTerm, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    Complex.smul_re, smul_eq_mul]

theorem linearTerm_add (F J X Y : Matrix I I ℂ) :
    linearTerm F J (X + Y) = linearTerm F J X + linearTerm F J Y := by
  simp only [linearTerm, Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]

theorem linearTerm_smul (F J X : Matrix I I ℂ) (c : ℝ) :
    linearTerm F J (c • X) = c * linearTerm F J X := by
  simp only [linearTerm, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    Complex.smul_re, smul_eq_mul]

variable [DecidableEq I]

omit [DecidableEq I] in
theorem gramTerm_symm (hf : F.PosSemidef) (hj : J.PosSemidef) (X Y : Matrix I I ℂ) :
    gramTerm F J X Y = gramTerm F J Y X := by
  classical
  obtain ⟨V,rfl⟩ := constant_square hj
  rw [gramTerm_gram, gramTerm_gram, trace_swap_re hf]

omit [DecidableEq I] in
theorem gramTerm_nonneg (hf : F.PosSemidef) (hj : J.PosSemidef) (X : Matrix I I ℂ) :
    0 ≤ gramTerm F J X X := by
  classical
  obtain ⟨V,rfl⟩ := constant_square hj
  rw [gramTerm_gram]
  exact weight_nonneg hf (X*V)

omit [DecidableEq I] in
theorem linearTerm_null (hf : F.PosSemidef) (hj : J.PosSemidef) (X : Matrix I I ℂ)
    (hz : gramTerm F J X X = 0) : linearTerm F J X = 0 := by
  classical
  obtain ⟨V,rfl⟩ := constant_square hj
  obtain ⟨W,rfl⟩ := constant_square hf
  have he : gramTerm (W * Wᴴ) (V * Vᴴ) X X = ‖Wᴴ * X * V‖^2 := by
    rw [gramTerm_gram, ← Complex.ofReal_re (‖Wᴴ * X * V‖^2), ← frob_trace,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm W]
    simp only [Matrix.mul_assoc]
  have h0 : Wᴴ * X * V = 0 := by
    apply norm_eq_zero.mp
    rw [← sq_eq_zero_iff, ← he]
    exact hz
  rw [linearTerm, ← Matrix.mul_assoc, Matrix.mul_assoc W Wᴴ X, Matrix.mul_assoc W _ V, h0]
  simp

omit [DecidableEq I] in
theorem dualPoint_parts (hf : F.PosSemidef) (hj : J.PosSemidef) (X : Matrix I I ℂ) :
    dualPoint F J X = 2 * linearTerm F J X - gramTerm F J X X := by
  classical
  obtain ⟨V,rfl⟩ := constant_square hj
  rw [gramTerm_gram, dualPoint_gram hf, linearTerm, weight]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem gramTerm_polarization (hf : F.PosSemidef) (hj : J.PosSemidef) (X Y : Matrix I I ℂ) :
    gramTerm F J X Y =
      (dualPoint F J X + dualPoint F J Y - dualPoint F J (X+Y)) / 2 := by
  classical
  rw [dualPoint_parts hf hj, dualPoint_parts hf hj, dualPoint_parts hf hj,
    linearTerm_add, gramTerm_add, gramTerm_symm hf hj X (X+Y), gramTerm_add,
    gramTerm_symm hf hj Y (X+Y), gramTerm_add, gramTerm_symm hf hj Y X]
  ring

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
