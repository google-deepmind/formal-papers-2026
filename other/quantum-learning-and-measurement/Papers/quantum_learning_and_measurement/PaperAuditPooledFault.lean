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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledAddress

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A faulty query can even reveal the label of its chosen device
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} (K : Fin n → ℕ) (i : Fin n)

open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

lemma monotone {X Y : Mat Label} (h : X ≤ Y) : insert K i X ≤ insert K i Y := by
  have he : (insert K i (Y-X)).PosSemidef := by
    unfold insert Stream.slot
    apply Stream.tensor_psd
    intro j
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      exact Matrix.le_iff.mp h
    rw [Function.update_of_ne e]
    exact value_psd _
  unfold insert at *
  rwa [Stream.slot_sub,← Matrix.le_iff] at he

lemma before : (0.9898:ℝ) • idle K i ≤ ledger K := by
  have h := monotone K i (charge_bounds flat (K i)).1
  rw [← now K i,idle]
  unfold insert
  rw [← Stream.slot_smul_real]
  exact h

lemma after : ledger (bump K i) ≤ (1.003:ℝ) • idle K i := by
  have ht : value (K i + 1) ≤ (1.003:ℝ) • (1:Mat Label) := by
    have hb := le_trans (charge_bounds flat (K i+1)).2
      (show high (K i+1) • (1:Mat Label) ≤ (1.003:ℝ) • (1:Mat Label) from
        Matrix.le_iff.mpr (by rw [← sub_smul]
                              exact (show (1:Mat Label).PosSemidef from Matrix.PosSemidef.one).smul
                                (sub_nonneg.mpr (stage _).2.2.2)))
    exact hb
  rw [← later K i,idle]
  unfold insert
  rw [← Stream.slot_smul_real]
  exact monotone K i ht

/-- On a corrupted call the circuit may learn the addressed label in full.
All coherences between assignments agreeing there remain unchanged. -/
def Same (i : Fin n) (C X : Mat (Answers n)) : Prop :=
  ∀ x y : Answers n, x i = y i → X x y = C x y

lemma same_value {C X : Mat (Answers n)} (h : Same i C X) :
    rp X (idle K i) = rp C (idle K i) := by
  apply congrArg Complex.re
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply,diag_apply,Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases he : x i = y i
  · rw [h x y he]
  rw [idle,insert_apply,Matrix.one_apply,ite_eq_right (Ne.symm he),mul_zero,mul_zero,mul_zero]

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
