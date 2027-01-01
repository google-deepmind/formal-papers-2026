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

public import Papers.quantum_learning_and_measurement.PaperAuditHeraldCircuit
public import Papers.quantum_learning_and_measurement.PaperAuditHeraldTangent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact frontier between errors and inconclusive answers
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {F : Label → Mat Space} {R : Mat Space} {r t : ℝ}

lemma lower_calculation {u d e δ C : ℝ} (hc : 0 < C) (hu : C ≤ u)
    (hl : δ - d = u ^ 2 - C ^ 2) (he : 0 ≤ e)
    (h : ∀ x : ℝ, 0 < x → 3*x*(δ-d) ≤ x*(x+4)*e + 12*C^2) :
    3*((u-C)/2)^2 ≤ e := by
  rcases hu.eq_or_lt with rfl|hh
  · simpa using he
  have hp := sub_pos.mpr hh
  have hh' := h (4*C/(u-C)) (by positivity)
  rw [hl] at hh'
  have hw : 0 < 16*u := by have := hc.trans hh; positivity
  apply le_of_mul_le_mul_left _ hw
  field_simp at hh'
  linarith only [hh']

theorem Trial.lower (h : Trial F R) {u : ℝ} (hu : c ≤ u) (hl : lost R = b ^ 2 - u ^ 2) :
    3*((u-c)/2)^2 ≤ errors F R := by
  apply lower_calculation (δ := threshold) (d := lost R) positive_c hu _
    h.errors_nonneg (fun _ hx => h.tangent hx)
  rw [gap,hl]
  ring

theorem trade (u : ℝ) (hu : u ∈ Icc (0 : ℝ) b) :
    success (answer u) = ((u+3*c)/2)^2 ∧ lost (skip u) = b^2-u^2 ∧
    errors (answer u) (skip u) = 3*((u-c)/2)^2 := by
  have hs : success (answer u) = ((u+3*c)/2)^2 := by
    unfold success
    simp only [entry,ite_true,Finset.sum_const,Finset.card_univ,
      show Fintype.card Label = 4 from rfl,nsmul_eq_mul]
    push_cast
    ring
  have hl : lost (skip u) = b^2-u^2 := by
    unfold lost
    simp only [each_skip hu,Finset.sum_const,Finset.card_univ,
      show Fintype.card Label = 4 from rfl,nsmul_eq_mul]
    push_cast
    ring
  refine ⟨hs,hl,?_⟩
  rw [errors,hs,hl]
  linarith only [c_sq]

theorem sharp_at_zero :
    Trial (answer c) (skip c) ∧ errors (answer c) (skip c) = 0 ∧
    (∀ g, form (skip c) (both g) (both g) = threshold) ∧
    (∀ g j, form (answer c j) (both g) (both g) =
      if j = g then 1-threshold else 0) ∧
    (∀ (F : Label → Mat Space) (R : Mat Space), Trial F R → errors F R = 0 →
      success F ≤ success (answer c)) := by
  have hc : c ∈ Icc (0:ℝ) b := ⟨positive_c.le, by
    have h := weights.1
    unfold wrong at h
    linarith⟩
  have ⟨hs,_,he⟩ := trade c hc
  refine ⟨physical hc,by rw [he]; ring,fun g => (each_skip hc g).trans gap.symm,?_,?_⟩
  · intro g j
    rw [entry]
    split
    · rw [residual]; ring
    ring
  intro F R h he
  rw [hs]
  exact h.ceiling he |>.trans_eq (by rw [residual]; ring)

theorem frontier {u : ℝ} (hu : u ∈ Icc c b) :
    Trial (answer u) (skip u) ∧ lost (skip u) = b^2-u^2 ∧
    errors (answer u) (skip u) = 3*((u-c)/2)^2 ∧
    (∀ (F : Label → Mat Space) (R : Mat Space), Trial F R → lost R = b^2-u^2 →
      errors (answer u) (skip u) ≤ errors F R) := by
  have hp : u ∈ Icc (0:ℝ) b := ⟨positive_c.le.trans hu.1,hu.2⟩
  have ⟨_,hl,he⟩ := trade u hp
  exact ⟨physical hp,hl,he,fun _ _ h hd => he.le.trans (h.lower hu.1 hd)⟩

end QuantumLearning.GateTetra.Herald
end

end Papers.quantum_learning_and_measurement
