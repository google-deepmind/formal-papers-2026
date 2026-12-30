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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledTree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An arbitrary recorded schedule pays once for each query
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q : ℕ} {C : Mat (Answers n)} {p : Law n}

lemma clean_price : 0 < discount ∧ discount ≤ 1 := by norm_num [discount]

lemma update {h t u v w : ℝ} (hq : discount ^ q * t ≤ v) (hr : discount ^ q * u ≤ w)
    (hx : discount * ((1 - fault) * v + fault * w) ≤ h) :
    discount^(q+1)*((1-fault)*t+fault*u) ≤ h := by
  refine le_trans ?_ hx
  rw [pow_succ',mul_assoc,mul_add (discount^q),mul_left_comm (discount^q),
    mul_left_comm (discount^q) fault]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num [fault]))
      (mul_le_mul_of_nonneg_left hr (by norm_num [fault]))) clean_price.1.le

theorem Tree.pays (h : Tree n q C p) (K : Fin n → ℕ) :
    discount ^ q * moment p ≤ bank K C := by
  induction h generalizing K with
  | stop hc g =>
    apply le_trans _ (terminal_bound K hc g)
    apply mul_le_of_le_one_left _ (pow_le_one₀ clean_price.1.le clean_price.2)
    rw [paid]
    exact rp_nonneg hc (Stream.tensor_psd fun _ => read_psd _)
  | record _ ih =>
    rw [moment,average_sum,bank_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ih j K
  | call i hb hx he _ _ h0 h1 =>
    rw [moment,average_mix]
    exact update (h0 (bump K i)) (h1 (bump K i)) (combined K i hb hx he)

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
