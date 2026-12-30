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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaReader

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ratios of success probabilities in the two-call experiment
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

/-- Both comparisons concern the ideal rotations. The upper bound only
uses normalization on products of two-turn processes. -/
theorem ordered_quota {E : Panel n} (he : admissibleOn memory E) (m : ℕ) :
    pass guess E m ≤
      Real.sqrt (12*m+1) * boxRate (readerRecord n) ideal ideal m := by
  rcases m.eq_zero_or_pos with rfl|hm
  · have hh := (sharp_list n).2 (show listScore E ∈
        {x | ∃ F : Panel n, admissibleOn memory F ∧ x = listScore F} from ⟨E,he,rfl⟩)
    rw [pass_exact]
    simpa [ideal, reader_exact] using hh
  obtain ⟨k,hk,hl,hu⟩ := single_binomial_bound he clean one_pos hm
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  simpa only [ideal,mass,one_mul,sub_sub_cancel] using reader_binomial hk hl

theorem separate_positive (n m : ℕ) :
    0 < boxRate (readerRecord n) ideal ideal m := by
  refine lt_of_lt_of_le ?_ (reader_binomial (Nat.zero_le n) (Nat.zero_le m))
  simpa using pow_pos optimum_pos n

theorem hundred_ratio {p : Report n} (hp : runLab p) :
    boxRate p ideal ideal 100 / boxRate (readerRecord n) ideal ideal 100 < 35 := by
  apply (div_lt_iff₀ (separate_positive n 100)).2
  exact ((all_quotas n).2 p hp 100).trans_lt
    (mul_lt_mul_of_pos_right (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num))
      (separate_positive n 100))

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
