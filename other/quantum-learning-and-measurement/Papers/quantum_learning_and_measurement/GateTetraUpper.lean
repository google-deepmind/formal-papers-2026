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

public import Papers.quantum_learning_and_measurement.GateTetraLower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trading the overlap against the success probability
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `success` is given by `(∑ g, form (F g) (both g) (both g)) / 4`. -/
def success (F : Label → Mat Space) :=
  (∑ g, form (F g) (both g) (both g)) / 4

variable {F : Label → Mat Space} {r t : ℝ}

lemma weight (hp : ∀ g, (F g).PosSemidef) (hr : 0 < r) (ht : 0 < t) (g j : Label) :
    2 * form (F j) unit (both g) ≤
      t * form (F j) unit unit + form (F j) (both g) (both g)/t +
      if j = g then (r-t)*form (F g) unit unit +
        (1/r-1/t)*form (F g) (both g) (both g) else 0 := by
  split
  · subst j
    simp only [div_eq_mul_inv] at *
    have hh := young_div (hp g) unit (both g) r hr
    simp only [div_eq_mul_inv] at hh
    linarith
  rw [add_zero]
  exact young_div (hp j) _ _ t ht

lemma weighted_label (hp : ∀ g, (F g).PosSemidef) (ho : Ordered (∑ j, F j))
    (hr : 0 < r) (ht : 0 < t) (g : Label) :
    2 * form (∑ j, F j) unit (both g) ≤ t + 1/t +
      ((r-t) * form (F g) unit unit + (1/r-1/t) * form (F g) (both g) (both g)) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => weight hp hr ht g j)
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.mul_sum,← Finset.sum_div,← sum_form,ho.reference,ho.normal,mul_one] using hh

theorem weighted (hp : ∀ g, (F g).PosSemidef) (ho : Ordered (∑ j, F j))
    (hr : 0 < r) (ht : 0 < t) :
    8 * b ≤ r + 3*t + (4*success F)/r + (4-4*success F)/t := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => weighted_label hp ho hr ht g)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← sum_form,ho.reference,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  rw [show Fintype.card Label = 4 from rfl] at hh
  push_cast at hh
  unfold success
  simp only [div_eq_mul_inv] at hh ⊢
  linarith [ordered_lower ho]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
