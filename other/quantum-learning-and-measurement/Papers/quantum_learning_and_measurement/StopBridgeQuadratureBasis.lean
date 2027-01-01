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

public import Papers.quantum_learning_and_measurement.StopBridgePureGram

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


/-- `mode` is given by `pureVec (generate a)`. -/
def mode (a : Axes n) := pureVec (generate a)

theorem read_first (i : Fin n) (X : Mat (Modes n)) :
    ⟪mode (first i),pureVec X⟫_ℂ = X (some i) none - X none (some i) := by
  have h : mode (first i) = pureVec (rise i) - pureVec (fall i) := by
    rw [mode,gen_first]; rfl
  rw [h,inner_sub_left, rise,fall,unit_coordinate,unit_coordinate]

theorem read_second (i : Fin n) (X : Mat (Modes n)) :
    ⟪mode (second i),pureVec X⟫_ℂ = -Complex.I * (X (some i) none + X none (some i)) := by
  have h : mode (second i) = Complex.I • (pureVec (rise i) + pureVec (fall i)) := by
    rw [mode,gen_second]; rfl
  rw [h,inner_smul_left,Complex.conj_I,inner_add_left,rise,fall,unit_coordinate,
    unit_coordinate]

theorem gen_top (i j : Fin n) :
    generate (first j) (some i) none = if i = j then 1 else 0 := by
  simp [rise,fall,Matrix.single_apply,eq_comm]

theorem gen_bottom (i j : Fin n) :
    generate (first j) none (some i) = if i = j then -1 else 0 := by
  simp [rise,fall,Matrix.single_apply,eq_comm]
  split <;> simp

theorem gen_top_im (i j : Fin n) :
    generate (second j) (some i) none = if i = j then Complex.I else 0 := by
  rw [gen_second,Matrix.smul_apply]
  simp [rise,fall,Matrix.single_apply,eq_comm]

theorem gen_bottom_im (i j : Fin n) :
    generate (second j) none (some i) = if i = j then Complex.I else 0 := by
  rw [gen_second,Matrix.smul_apply]
  simp [rise,fall,Matrix.single_apply,eq_comm]

theorem independent (i j : Fin n) : first i ≠ second j := by
  intro he
  exact Sum.inl_ne_inr (finSumFinEquiv.injective he)

theorem first_eq (i j : Fin n) : first i = first j ↔ i = j := by
  unfold first
  rw [Equiv.apply_eq_iff_eq,Sum.inl.injEq]

theorem second_eq (i j : Fin n) : second i = second j ↔ i = j := by
  unfold second
  rw [Equiv.apply_eq_iff_eq,Sum.inr.injEq]

theorem mode_gram (a b : Axes n) :
    ⟪mode a,mode b⟫_ℂ = if a = b then 2 else 0 := by
  obtain ⟨i,rfl|rfl⟩ := axes a <;> obtain ⟨j,rfl|rfl⟩ := axes b
  · rw [show mode (first j) = pureVec (generate (first j)) from rfl,
      read_first,gen_top,gen_bottom]
    simp only [first_eq]
    split <;> norm_num
  · rw [show mode (second j) = pureVec (generate (second j)) from rfl,
      read_first,gen_top_im,gen_bottom_im,ite_eq_right (independent i j),sub_self]
  · rw [show mode (first j) = pureVec (generate (first j)) from rfl,read_second,
      gen_top,gen_bottom,ite_eq_right (Ne.symm (independent j i))]
    split <;> norm_num
  · by_cases hi : i = j
    · subst j
      change ⟪mode (second i),pureVec (generate (second i))⟫_ℂ = _
      rw [read_second,gen_top_im,gen_bottom_im]
      norm_num [mul_add]
    · change ⟪mode (second i),pureVec (generate (second j))⟫_ℂ = _
      rw [read_second,gen_top_im,gen_bottom_im]
      simp [hi,second_eq]

end Quadratures
end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
