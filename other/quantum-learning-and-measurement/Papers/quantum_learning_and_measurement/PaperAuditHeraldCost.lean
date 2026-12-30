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

public import Papers.quantum_learning_and_measurement.PaperAuditHeraldLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The weighted bound with an explicit inconclusive outcome
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {F : Label → Mat Space} {R : Mat Space} {r t : ℝ}

lemma Trial.weighted_label (h : Trial F R) (hr : 0 < r) (ht : 0 < t) (g : Label) :
    2 * form (∑ j, F j) unit (both g) ≤
      t * form (∑ j, F j) unit unit + (1 - form R (both g) (both g))/t +
      ((r-t) * form (F g) unit unit + (1/r-1/t) * form (F g) (both g) (both g)) := by
  have hl := h.law g
  rw [← sum_form,← eq_sub_iff_add_eq] at hl
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => weight h.answer hr ht g j)
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.mul_sum,← Finset.sum_div,← sum_form,hl] using hh

lemma Trial.sum_labels (h : Trial F R) (hr : 0 < r) (ht : 0 < t) :
    2 * ∑ g, form (∑ j, F j) unit (both g) ≤
      (r+3*t) * form (∑ j, F j) unit unit +
      (4*success F)/r + (4*errors F R)/t := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => h.weighted_label hr ht g)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_div,← sum_form,Finset.sum_const,Finset.card_univ,
    show Fintype.card Label = 4 from rfl,nsmul_eq_mul] at hh
  push_cast at hh
  unfold errors lost success
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

lemma Trial.sum_skip (h : Trial F R) {u : ℝ} (hu : 0 < u) :
    2 * ∑ g, form R unit (both g) ≤ 4*u * form R unit unit + (4*lost R)/u := by
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun g _ => young_div h.skip unit (both g) u hu)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_const,Finset.card_univ,show Fintype.card Label = 4 from rfl,nsmul_eq_mul] at hh
  push_cast at hh
  unfold lost
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem Trial.cost (h : Trial F R) (hr : 0 < r) (ht : 0 < t)
    (hw : r + 3 * t = 4 * b) :
    4*b ≤ (4*success F)/r + (4*errors F R)/t + (4*lost R)/b := by
  have hb : 0 < b := by norm_num [b,a]
  have hi := h.sum_labels hr ht
  rw [hw] at hi
  have ho := ordered_lower h.ordered
  simp only [add,Finset.sum_add_distrib] at ho
  have hc := h.ordered.reference
  rw [add] at hc
  linarith only [hi,h.sum_skip hb,ho,congrArg (fun x => 4*b*x) hc]

end QuantumLearning.GateTetra.Herald
end

end Papers.quantum_learning_and_measurement
