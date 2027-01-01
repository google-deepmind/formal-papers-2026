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

public import Papers.quantum_learning_and_measurement.WordSelectionQueryCount

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Even one million calls require only fifteen scheduling queries for estimation
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

theorem million : steps 1000000 + 1 = 15 ∧ 32 * (rounds 1000000 + 1) = 416 := by
  have hm : ∀ k : ℕ, 4194304 < k → k ≤ 8388608 → Nat.clog 2 k = 23 := by
    intro k hl hu
    apply Nat.le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide)).mpr hu
    · by_contra! h
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
        (show Nat.clog 2 k ≤ 22 by omega)
      exact (not_le.mpr hl) this
  have hh (k b : ℕ) (hl : 2^k < b) (hu : b ≤ 2^(k+1)) : Nat.clog 2 b = k+1 := by
    apply Nat.le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr hu)
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h =>
      (not_le.mpr hl) ((Nat.clog_le_iff_le_pow (by decide)).mp h))
  rw [steps,rounds,hm (2+6*1000000) (by norm_num) (by norm_num),hm (1+6*1000000) (by norm_num) (by
      norm_num),
    hh 13 (512*23) (by norm_num) (by norm_num),hh 11 (128*23) (by norm_num) (by norm_num)]
  norm_num

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
