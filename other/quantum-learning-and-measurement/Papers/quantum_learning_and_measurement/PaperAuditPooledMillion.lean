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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledExponential

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two million freely allocated calls, or even a thousand more
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q m : ℕ} {p : Law n}

theorem shared (h : Tree n q (start n) p) (hbudget : q ≤ 2 * n)
    (hm : 10000 * m ≤ n) : within p m ≤ (0.9101:ℝ)^m := by
  simpa using grouped h (r:=0) hbudget hm

lemma extra (h : Tree n q (start n) p) (hbudget : q ≤ 2 * n + 10 * m)
    (hm : 10000 * m ≤ n) : within p m ≤ (0.9575:ℝ)^m := by
  apply le_of_mul_le_mul_left _ (pow_pos clean_price.1 (10*m))
  apply le_trans (grouped h hbudget hm)
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [discount]) _

lemma more (h : Tree n q (start n) p) (hbudget : q ≤ 2 * n + 18 * m)
    (hm : 10000 * m ≤ n) : within p m ≤ (0.997:ℝ)^m := by
  apply le_of_mul_le_mul_left _ (pow_pos clean_price.1 (18*m))
  apply le_trans (grouped h hbudget hm)
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [discount]) _

lemma finite (h : Tree n q (start n) p) (hn : 1000000 ≤ n) :
    (q ≤ 2*n → within p 100 < 1/12000) ∧
    (q ≤ 2*n+1000 → within p 100 < 1/75) := by
  exact ⟨fun hq => (shared h hq hn).trans_lt (by norm_num),
    fun hq => (extra h hq hn).trans_lt (by norm_num)⟩

theorem million_devices {p : Law 1000000} (h : Tree 1000000 q (start 1000000) p) :
    (q ≤ 2000000 → within p 100 < 1/12000) ∧
    (q ≤ 2001000 → within p 100 < 1/75) :=
  finite h le_rfl

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
