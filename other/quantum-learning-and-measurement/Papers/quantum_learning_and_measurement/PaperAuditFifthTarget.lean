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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthProgram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovering the target from the single-word score
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


/-- The largest admissible target can be read from the returned score.
It requires no optimizer over global tests. -/
def target (q : ℝ) : ℝ := sSup {t | t ∈ Set.Icc (0:ℝ) 1 ∧ price t ≤ q}

theorem target_max {q : ℝ} (hq : 0 ≤ q) :
    IsGreatest {t | t ∈ Set.Icc (0:ℝ) 1 ∧ price t ≤ q} (target q) := by
  have hc : Continuous price := by unfold price; fun_prop
  have he : IsCompact {t | t ∈ Set.Icc (0:ℝ) 1 ∧ price t ≤ q} :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  apply he.isGreatest_sSup
  exact ⟨0,⟨le_rfl,zero_le_one⟩,by simpa [price] using hq⟩

theorem increasing {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ 1) :
    price t < price u := by
  have hu' := ht.trans htu.le
  have he : 0 < 18 - u^2 - u*t - t^2 := by
    linarith [pow_le_one₀ hu' hu (n:=2), pow_le_one₀ ht (htu.le.trans hu) (n:=2),
      (mul_le_of_le_one_left ht hu).trans (htu.le.trans hu)]
  unfold price
  linarith only [mul_pos (sub_pos.mpr htu) he]

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
