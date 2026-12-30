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

public import Papers.quantum_learning_and_measurement.WordSelectionBaseProgram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The query trace for the information search and the common numerical budget
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {Ω : Type}

/-- Trace in the query trace for the information search and the common numerical budget. -/
inductive Trace (ask : Query Ω) : ℕ → ℝ × Ω → List ℝ → ℝ × Ω → Prop where
  | finish (v : ℝ × Ω) : Trace ask 0 v [] v
  | more (s : ℕ) (v : ℝ × Ω) (qs : List ℝ) (w : ℝ × Ω)
      (next : Trace ask s (refineWord ask s v) qs w) :
      Trace ask (s+1) v (stretch s * v.1 :: qs) w

theorem schedule_calls (ask : Query Ω) (s : ℕ) (v : ℝ × Ω) :
    ∃ qs, Trace ask s v qs (search ask s v) ∧ qs.length = s := by
  induction s generalizing v with
  | zero => exact ⟨[],.finish v,rfl⟩
  | succ s ih =>
    obtain ⟨qs,ht,hc⟩ := ih (refineWord ask s v)
    exact ⟨_,.more _ _ _ _ ht,by simp [hc]⟩

lemma rounds_le (m : ℕ) : rounds m ≤ steps m := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  refine le_trans ?_ (Nat.le_pow_clog (by decide : 1 < 2) (512 * Nat.clog 2 (2+6*m)))
  apply Nat.mul_le_mul (by decide)
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  exact (by omega : 1+6*m ≤ 2+6*m).trans (Nat.le_pow_clog (by decide) _)

theorem call_numbers (m : ℕ) : 32 * (rounds m + 1) ≤ 32 * (steps m + 1) ∧
    499 / 50 * (513/512 : ℝ) < 10 ∧ 63 / 64 ≤ (128/129:ℝ) * (199/200) := by
  have h := rounds_le m
  exact ⟨by omega,by norm_num,by norm_num⟩

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
