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

public import Papers.quantum_learning_and_measurement.StopBridgeCapExact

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


variable {r z : ℕ}

lemma stock_eq (z : ℕ) (hr : r < L) :
    stock L (z*L+r) = StopCap.inventory L z r := by
  have hp := (Nat.zero_le r).trans_lt hr
  rw [stock,Nat.mul_comm z L,Nat.mul_add_div hp,Nat.mul_add_mod,Nat.mod_eq_of_lt hr,
    Nat.div_eq_of_lt hr,Nat.add_zero]

lemma stock_member :
    i ∈ stock L m ↔ (m%L ≠ 0 ∧ i = m%L) ∨ (0 < m/L ∧ i = L) := by
  rw [stock,StopCap.inventory]
  split
  · rename_i he
    simp [he,Multiset.mem_replicate,Nat.pos_iff_ne_zero]
  rename_i he
  simp [he,Multiset.mem_replicate,Nat.pos_iff_ne_zero]

lemma stock_erase (hl : 0 < L) (hi : i ∈ stock L m) :
    (stock L m).erase i = stock L (m-i) := by
  have hr := Nat.mod_lt m hl
  have hh := StopCap.decompose L m
  rcases stock_member.mp hi with ⟨hz,rfl⟩|⟨hp,hiL⟩
  · have he : m - m%L = m/L * L + 0 := by omega
    rw [he,stock_eq _ hl,stock,StopCap.inventory,StopCap.inventory,ite_eq_right hz,
      Multiset.erase_cons_head,ite_eq_left rfl]
  subst i
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hk,Nat.succ_mul] at hh
  have he : m - L = k*L + m%L := by omega
  rw [he,stock_eq _ hr,stock,hk,StopCap.inventory,StopCap.inventory,Multiset.replicate_succ]
  split
  · rw [Multiset.erase_cons_head]
  rw [Multiset.erase_cons_tail _ hr.ne,Multiset.erase_cons_head]

/-- `rule` is given by `StopCap.policy L (m/L) (m%L)`. -/
def rule (L m : ℕ) := StopCap.policy L (m/L) (m%L)

lemma rule_law (hl : 0 < L) (hm : 0 < m) :
    StopCap.Feasible L m (rule L m) := by
  have hh := StopCap.policy_feasible (q:=m/L) (Nat.mod_lt m hl)
    (by rw [StopCap.decompose];exact hm)
  rw [StopCap.decompose] at hh
  exact hh

lemma rule_step (hl : 0 < L) (hm : 0 < m) :
    StopCap.step L m (rule L m) (StopCap.stopped L) = StopCap.stopped L m := by
  have hh := StopCap.policy_step (q:=m/L) (Nat.mod_lt m hl)
    (by rw [StopCap.decompose];exact hm)
  rw [StopCap.decompose] at hh
  exact hh

lemma rule_support (hm : 0 < m) (hp : 0 < rule L m j) :
    j+1 ∈ stock L m := by
  rw [stock_member]
  rw [rule,StopCap.policy] at hp
  split at hp
  · rename_i he
    have hh := StopCap.decompose L m
    have hz : 0 < m/L := by
      by_contra! hx
      rw [Nat.eq_zero_of_le_zero hx,zero_mul,zero_add,he] at hh
      omega
    exact Or.inr ⟨hz,by by_contra hn; simp [StopCap.point,hn] at hp⟩
  rename_i he
  rcases StopCap.mix_support hp with hr|hc
  · exact Or.inl ⟨he,hr⟩
  exact Or.inr hc

end CoherenceLimit
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
