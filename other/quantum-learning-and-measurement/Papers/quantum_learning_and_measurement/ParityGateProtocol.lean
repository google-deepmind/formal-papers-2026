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

public import Papers.quantum_learning_and_measurement.ParityGateLab
public import Papers.quantum_learning_and_measurement.ParityGateFigures

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The upper bound for any finite circuit in the class
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ}

/-- `win` is given by `(∑ a : Assignment n, ∑ j : Bool, if truth a = bitSign j then (p a j).re
else 0)/8^n`. -/
def win (p : Report n) :=
  (∑ a : Assignment n, ∑ j : Bool, if truth a = bitSign j then (p a j).re else 0)/8^n

/-- `correlation` is given by `∑ j, bitSign j * (p a j).re`. -/
def correlation (p : Report n) (a : Assignment n) := ∑ j, bitSign j * (p a j).re
/-- `bias` is given by `(∑ a, truth a * correlation p a)/8^n`. -/
def bias (p : Report n) := (∑ a, truth a * correlation p a)/8^n

theorem circuit_statistics {p : Report n} (h : runLab p) :
    ∃ E : Panel n, interleaved E ∧ win p = success E ∧ bias p = gain E := by
  obtain ⟨E,he,hg⟩ := lab_tester h
  have hr (a : Assignment n) (j : Bool) : (p a j).re = ∑ d, chance E a (d,j) := by
    rw [← hg,Complex.re_sum]
    rfl
  refine ⟨E,he,?_,?_⟩
  · unfold win success
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases ht : truth a = bitSign j <;> simp [ht,hr]
  unfold bias correlation gain
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp only [hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _

theorem circuit_upper {p : Report n} (h : runLab p) :
    2*win p = 1+bias p ∧ win p ≤ ceiling n := by
  obtain ⟨_,he,ha,hc⟩ := circuit_statistics h
  rw [ha,hc]
  exact ⟨twice_success he,success_bound he⟩

theorem every_forty (m : ℕ) (hm : m = 40) {p : Report m} (h : runLab p) :
    win p < 50088755991115/10^14 := by
  apply (circuit_upper h).2.trans_lt
  rw [hm]
  exact forty.2

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
