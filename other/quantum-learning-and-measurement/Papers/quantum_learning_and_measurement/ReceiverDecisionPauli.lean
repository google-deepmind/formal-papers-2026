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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionQubit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Generator of a rotation and its two energy branches
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


open ComplexConjugate

/-- `generator` is given by `two 0 (-Complex.I * r) (Complex.I * r) 0`. -/
def generator (r : ℝ) := two 0 (-Complex.I * r) (Complex.I * r) 0

theorem gen_apply (r : ℝ) (v : Qubit) :
    generator r v = ket (-Complex.I * r * v 1) (Complex.I * r * v 0) := by
  simp only [generator,two_apply,zero_mul,zero_add,add_zero]

theorem gen_symm (r : ℝ) : (generator r).IsSymmetric := by
  intro u v
  simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,gen_apply,
    ket_zero,ket_one,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  ring

theorem gen_diff (r s : ℝ) (v : Qubit) :
    ‖generator r v - generator s v‖ = |r-s| * ‖v‖ := by
  have h : generator r v - generator s v = (↑(r-s:ℝ) : ℂ) • generator 1 v := by
    apply qubit_ext <;>
      simp only [gen_apply,PiLp.sub_apply,PiLp.smul_apply,ket_zero,ket_one,smul_eq_mul,
        Complex.ofReal_sub,Complex.ofReal_one] <;> ring
  rw [h,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [qubit_norm,gen_apply,ket_zero,ket_one,norm_mul,Complex.ofReal_one,norm_one,
    norm_neg,Complex.norm_I,one_mul,add_comm]

theorem opposite_energies (r : ℝ) :
    generator r (ket 1 Complex.I) = (r:ℂ) • ket 1 Complex.I ∧
    generator r (ket 1 (-Complex.I)) = (-(r:ℂ)) • ket 1 (-Complex.I) := by
  constructor <;> apply qubit_ext <;>
    simp only [gen_apply,ket_zero,ket_one,PiLp.smul_apply,smul_eq_mul] <;>
    ring_nf <;> simp

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
