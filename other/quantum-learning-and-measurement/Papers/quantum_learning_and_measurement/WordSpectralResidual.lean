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

public import Papers.quantum_learning_and_measurement.WordSpectralParallel
public import Papers.quantum_learning_and_measurement.GatePairProducts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A qubit carries the unused distinguishability
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.GatePair
    QuantumLearning.CombFactor
open scoped Kronecker

variable {n q d : Type} [Fintype n] [Fintype q] [Fintype d] {x y : Ket n} {u v : Ket q}

lemma of_norm {x : Ket n} (h : ‖x‖ = 1) : ⟪x,x⟫_ℂ = 1 := by
  rw [GatePair.self,h]
  simp

lemma to_norm {x : Ket n} (h : ⟪x, x⟫_ℂ = 1) : ‖x‖ = 1 := by
  have ht := congrArg Complex.re h
  rw [GatePair.self,Complex.ofReal_re,Complex.one_re] at ht
  nlinarith [norm_nonneg x]

lemma unit_tensor (h : ‖x‖ = 1) (k : ‖u‖ = 1) : ‖tensorKet x u‖ = 1 :=
  to_norm (by rw [tensor_inner,of_norm h,of_norm k,one_mul])

theorem residual {z w : ℂ} (h : ‖z‖ ≤ ‖w‖) :
    ∃ a b : Ket Bool, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ z = w * ⟪a,b⟫_ℂ := by
  let c := z/w
  have hc : ‖c‖ ≤ 1 := by
    by_cases hw : w = 0
    · simp [c,hw]
    rw [show c = z / w from rfl,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hw)).mpr (by simpa)
  have hk : 0 ≤ 1-‖c‖^2 := by nlinarith [norm_nonneg c]
  refine ⟨qubit 1 0,qubit c (√(1-‖c‖^2)),to_norm ?_,to_norm ?_,?_⟩
  · rw [qubit_inner]; simp
  · rw [qubit_inner,Complex.conj_mul',Complex.conj_mul',Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),← Complex.ofReal_pow,← Complex.ofReal_pow,Real.sq_sqrt hk]
    push_cast
    ring
  · simp only [qubit_inner,map_one,one_mul,map_zero,zero_mul,add_zero,c]
    by_cases hw : w = 0
    · have hz : z = 0 := norm_le_zero_iff.mp (by simpa [hw] using h)
      simp [hz]
    rw [mul_div_cancel₀ _ hw]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
