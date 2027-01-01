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

public import Papers.quantum_learning_and_measurement.PaperAuditHeraldRoute

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact identification by three ordered calls to one qutrit
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `states` is given by `Matrix.of fun i g => experiment g i`. -/
def states : Matrix Port Label ℂ := Matrix.of fun i g => experiment g i

lemma term (i : Port) (g k : Label) :
    (statesᴴ) g i * states i k =
    ((1-(w:ℂ))/(3*489^6))* ((raw3 g i.1 i.2 * raw3 k i.1 i.2 : ℤ) : ℂ)
    + ((w:ℂ)/(3*489^2))* ((raw g i.1 i.2 * raw k i.1 i.2 : ℤ) : ℂ)
    + ((direct*rotated)/(3*489^4))*
      (((raw3 g i.1 i.2 * raw k i.1 i.2 : ℤ) : ℂ)
      - ((raw g i.1 i.2 * raw3 k i.1 i.2 : ℤ) : ℂ)) := by
  simp only [states,conjTranspose_apply,of_apply,experiment_eq,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,ket,cube,star_mul',star_add,rotated_imag,direct_real]
  simp only [gate,of_apply,Complex.star_def,map_div₀,map_intCast,map_ofNat,map_pow,
      Complex.conj_ofReal]
  push_cast
  rw [mul_mul_mul_comm,← sq,f_sq_complex]
  have h₁ := direct_sq
  push_cast at h₁
  linear_combination
    ((raw3 g i.1 i.2:ℂ)*raw3 k i.1 i.2)/(3*489^6) * h₁ -
    ((raw g i.1 i.2:ℂ)*raw k i.1 i.2)/(3*489^2) * rotated_sq

theorem distinguish : statesᴴ * states = 1 := by
  ext g k
  rw [Matrix.mul_apply]
  simp only [term,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,← Int.cast_sum,mixed_cancel,sub_self,mul_zero,add_zero,
    first_norm,third_norm,Matrix.one_apply]
  split <;> norm_num [w]

end QuantumLearning.GateTetra.Herald
end

end Papers.quantum_learning_and_measurement
