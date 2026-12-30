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

public import Papers.quantum_learning_and_measurement.PaperAuditMemoryCuts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# No positive constant survives the loss of coherent input memory
-/

noncomputable section
namespace QuantumLearning.Reset.Precision.Clock

open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology QuantumLearning.GuardedPhase
open _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


/-- Relative to a perfectly distinguishable phase pair and the exact
local information for the same gate, both fractions can be arbitrarily small. -/
theorem no_positive_fraction {ε : ℝ} (hε : 0 < ε) (budget : ℕ) :
    ∃ m : ℕ, budget < m ∧
      archiveValue channelSpace (singles m) (X 0) (X (Real.pi/m)) <
        ε * phaseGap m (X 0) (X (Real.pi/m)) branch ∧
      optimum channelSpace X (singles m) 1 < ε * jAll channelSpace m (X 0) (D 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (budget : ℝ) (2 / ε))
  obtain ⟨hb,he⟩ := max_lt_iff.mp hn
  have hb' : budget < n := by exact_mod_cast hb
  have hn₀ : 0 < n := Nat.zero_le _ |>.trans_lt hb'
  have hn₁ : n ≤ n^2 := by nlinarith
  have hm := hn₀.trans_le hn₁
  have h₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have h₁ := (div_lt_iff₀ hε).mp he
  refine ⟨n^2,hb'.trans_le hn₁,?_,?_⟩
  · obtain ⟨h,heq⟩ := contrast_cut _ hm
    rw [heq,mul_one]
    refine h.trans_lt ?_
    rw [Nat.cast_pow,Real.sqrt_sq h₀.le,div_lt_iff₀ (by positivity)]
    linarith only [Real.pi_lt_four,h₁]
  · rw [(information_cut _).1, (information_cut _).2, sq ((↑(n^2 : ℕ)) : ℝ), ← mul_assoc]
    apply lt_mul_of_one_lt_left (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn₁) hε.le
    linarith only [h₁,h₂]

theorem million_resets :
    phaseGap 1000000 (X 0) (X (Real.pi/1000000)) branch = 1 ∧
    archiveValue channelSpace (singles 1000000) (X 0) (X (Real.pi/1000000)) <
      1571/1000000 ∧
    jAll channelSpace 1000000 (X 0) (D 0) = 1000000000000 ∧
    optimum channelSpace X (singles 1000000) 1 = 1000000 := by
  obtain ⟨hc,he⟩ := contrast_cut 1000000 (by decide)
  obtain ⟨hi,hj⟩ := information_cut 1000000
  norm_num only [Nat.cast_ofNat] at hc he hi hj
  refine ⟨he,hc.trans_lt ?_,hj,hi⟩
  linarith only [Real.pi_lt_d4]

end QuantumLearning.Reset.Precision.Clock
end

end Papers.quantum_learning_and_measurement
