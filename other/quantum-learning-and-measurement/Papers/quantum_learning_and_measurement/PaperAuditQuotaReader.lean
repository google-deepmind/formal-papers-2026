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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaCircuit
public import Papers.quantum_learning_and_measurement.PaperAuditMReaderBinomial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# What can the rest of the list buy?
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

open Set Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra QuantumLearning.Reset.Ports

variable {n m : ℕ}

open QuantumLearning.PaperAudit.Rotations

/-- The same two-qutrit circuit is within a factor depending only on
the permitted errors, for every list length and every quota at once. -/
theorem all_quotas (n : ℕ) :
    runLab (readerRecord n) ∧
    ∀ (p : Report n), runLab p → ∀ m : ℕ,
      boxRate p ideal ideal m ≤
        Real.sqrt (12*m+1) * boxRate (readerRecord n) ideal ideal m := by
  refine ⟨read_list n,?_⟩
  intro p hp m
  obtain ⟨k,hk,hu,h⟩ := recorded_upper hp m
  exact h.trans (mul_le_mul_of_nonneg_left (reader_binomial hk hu) (Real.sqrt_nonneg _))

theorem hundred_errors {p : Report n} (hp : runLab p) :
    boxRate p ideal ideal 100 ≤ 35 * boxRate (readerRecord n) ideal ideal 100 := by
  have hb : 0 ≤ boxRate (readerRecord n) ideal ideal 100 := by
    apply le_trans _ (reader_binomial (Nat.zero_le n) (Nat.zero_le 100))
    simpa using pow_nonneg optimum_pos.le n
  refine ((all_quotas n).2 p hp 100).trans (mul_le_mul_of_nonneg_right ?_ hb)
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)

theorem no_errors {p : Report n} (hp : runLab p) :
    boxRate p ideal ideal 0 ≤ boxRate (readerRecord n) ideal ideal 0 := by
  simpa using (all_quotas n).2 p hp 0

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
