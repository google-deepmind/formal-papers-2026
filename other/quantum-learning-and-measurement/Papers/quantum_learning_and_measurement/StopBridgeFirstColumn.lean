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

public import Papers.quantum_learning_and_measurement.StopBridgeAxesUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

namespace Quadratures
variable {n m : ℕ}


/-- `ground` is given by `Matrix.single none none 1`. -/
def ground (n : ℕ) : Mat (Modes n) := Matrix.single none none 1
/-- `field` is given by `pureKet (ground n) (A n (some a))`. -/
def field (a : Axes n) := pureKet (ground n) (A n (some a))
/-- `anchor` is given by `pureKet (ground n) (A n none)`. -/
def anchor (n : ℕ) := pureKet (ground n) (A n none)

theorem ground_trace (n : ℕ) : (ground n * (ground n)ᴴ).trace = 1 := by
  rw [ground,Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,one_mul,
    Matrix.trace_single_eq_same]

theorem field_first (i : Fin n) : field (first i) = pureVec (rise i) := by
  rw [field,first_state,pureKet,pureKet,ground,rise,fall,
    Matrix.single_mul_single_same,one_mul,Matrix.single_mul_single_of_ne _ _ _ _
      (Option.some_ne_none i),show pureVec (0 : Mat (Modes n)) = 0 from rfl,sub_zero]

theorem field_second (i : Fin n) : field (second i) = Complex.I • pureVec (rise i) := by
  rw [field,second_state,pureKet,pureKet,ground,rise,fall,
    Matrix.single_mul_single_same,one_mul,Matrix.single_mul_single_of_ne _ _ _ _
      (Option.some_ne_none i),show pureVec (0 : Mat (Modes n)) = 0 from rfl,add_zero]

theorem field_anchor (a : Axes n) : ⟪field a,anchor n⟫_ℂ = 0 := by
  have ha : anchor n = pureVec (ground n) := by
    change pureVec ((1:Mat (Modes n)) * ground n) = _
    rw [Matrix.one_mul]
  rw [ha]
  obtain ⟨i,rfl|rfl⟩ := axes a
  · rw [field_first,rise,unit_coordinate]
    simp [ground]
  · rw [field_second,inner_smul_left,rise,unit_coordinate]
    simp [ground]

theorem rising (i j : Fin n) :
    ⟪pureVec (rise i),pureVec (rise j)⟫_ℂ = if i = j then 1 else 0 := by
  rw [rise,rise,unit_coordinate]
  simp [Matrix.single_apply,eq_comm]

theorem field_real (a b : Axes n) :
    (⟪field a,field b⟫_ℂ).re = if a = b then 1 else 0 := by
  obtain ⟨i,rfl|rfl⟩ := axes a <;> obtain ⟨j,rfl|rfl⟩ := axes b
  · rw [field_first,field_first,rising]
    by_cases he : i = j <;> simp [first_eq,he]
  · rw [field_first,field_second,inner_smul_right,rising,ite_eq_right (independent i j)]
    split <;> simp
  · rw [field_second,field_first,inner_smul_left,rising,ite_eq_right (independent j i).symm]
    split <;> simp
  · rw [field_second,field_second,inner_smul_left,inner_smul_right,rising]
    by_cases he : i = j <;> simp [second_eq,he]

theorem field_unit (a : Axes n) : ⟪field a,field a⟫_ℂ = 1 := by
  obtain ⟨i,rfl|rfl⟩ := axes a
  · rw [field_first,rising,ite_eq_left rfl]
  · rw [field_second,inner_smul_left,inner_smul_right,rising,ite_eq_left rfl]
    simp

end Quadratures
end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
