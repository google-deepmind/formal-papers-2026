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

public import Papers.quantum_learning_and_measurement.StopBridgeCapPolicy

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace CoherenceLimit
open Budget
variable {d : Choices} {u : ℕ → Tree} {w : ℕ → ℝ} {v : ℝ}


lemma first_le (hi : i ∈ d.set) : d.point 0 ≤ i := by
  let z : Fin d.count := ⟨0,d.pos⟩
  have hh : z ≤ d.order.symm ⟨i,hi⟩ := Nat.zero_le _
  have he := d.order.monotone hh
  rw [d.order.apply_symm_apply] at he
  rw [show d.point 0 = d.atIndex z from d.point_at z]
  exact he

lemma first_eq (hl : 0 < L) (hr : m % L ≠ 0) (ht : Stock (stock L m) (.node d u)) :
    d.point 0 = m % L := by
  have hi := ht.available.mpr (stock_member.mpr (Or.inl ⟨hr,rfl⟩))
  have hg : d.point 0 ∈ d.set := by
    rw [show d.point 0 = d.atIndex ⟨0,d.pos⟩ from d.point_at ⟨0,d.pos⟩]
    exact d.mem _
  rcases stock_member.mp (ht.available.mp hg) with h|h
  · exact h.2
  have hh := first_le hi
  rw [h.2] at hh
  exact ((Nat.mod_lt m hl).not_ge hh).elim

lemma node_law (hl : 0 < L) (ht : Stock (stock L m) (.node d u)) :
    IsLaw d.count (d.load ((control L).rule m d)) :=
  d.load_law ((node_support ht).weights (stock_bounded hl ht).last
    (rule_law hl (node_positive ht)).toIsLaw)

lemma first_weight (hl : 0 < L) (hr : m % L ≠ 0) (ht : Stock (stock L m) (.node d u)) :
    d.load ((control L).rule m d) 0 = 1 - StopCap.ratio (m/L) ^ 2 := by
  rw [Choices.load,first_eq hl hr ht]
  change rule L m (m % L-1) = _
  rw [rule,StopCap.policy,ite_eq_right hr]
  exact StopCap.mix_at_remainder _ (Nat.mod_lt m hl) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hr))

lemma transmission (hl : 0 < L) (hr : m % L ≠ 0) (ht : Stock (stock L m) (.node d u)) :
    d.grid.b 1 = m % L ∧
    Block.transmit (tail d.count (d.load ((control L).rule m d))) 0 = StopCap.ratio (m/L) := by
  have hh := tail_diff (d.load ((control L).rule m d)) d.pos
  rw [(node_law hl ht).tail_zero,first_weight hl hr ht] at hh
  have he : tail d.count (d.load ((control L).rule m d)) (0+1) = StopCap.ratio (m/L)^2 := by
    linarith
  refine ⟨(d.endpoint 0).trans (first_eq hl hr ht),?_⟩
  rw [Block.transmit,he,(node_law hl ht).tail_zero,div_one,Real.sqrt_sq (StopCap.ratio_nonneg _)]

end CoherenceLimit
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
