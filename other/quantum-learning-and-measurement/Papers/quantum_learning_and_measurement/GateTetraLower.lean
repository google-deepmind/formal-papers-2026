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

public import Papers.quantum_learning_and_measurement.GateTetraOrder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summing the four constrained overlaps
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {H : Mat Space}

lemma ordered_point (h : Ordered H) (g : Label) :
    2*a * (form H unit (first g) + form H unit (second g)) -
      2*a^2 - 1 ≤ form H unit (both g) := by
  have he := young h.positive unit (first g + second g) (2*a)
  rw [form_add,form_add H (first g + second g),form_symm h.positive (first g + second g) (first g),
    form_symm h.positive (first g + second g) (second g),form_add,form_add,form_symm h.positive
        (first g) (second g),
    (h.step g).1,(h.step g).2,h.reference,h.cross] at he
  linarith

theorem ordered_lower (h : Ordered H) :
    4 * b ≤ ∑ g, form H unit (both g) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => ordered_point h g)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← form_sum,
    first_mean,second_mean,form_smul,h.reference,Finset.sum_const,
    Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul] at hh
  norm_num at hh
  rw [form_sum] at hh
  unfold b
  linarith

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
