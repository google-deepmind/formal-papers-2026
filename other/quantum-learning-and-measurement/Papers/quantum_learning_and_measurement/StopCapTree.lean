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

public import Papers.quantum_learning_and_measurement.StopCapPolicy
public import Papers.quantum_learning_and_measurement.StopCapInventory
public import Papers.quantum_learning_and_measurement.StopFilterFisher

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact realization with the same inventory on every path

A node uses the analytic filter law, including its two final signs.
The next node is selected by the duration. Deleting that duration from
the multiset is compulsory. A zero nominal duration cannot occur at
another angle for this filter, so this covers all physical records.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopCap

open StopTail StopFilter

variable {L m q r t j : ℕ} {w : ℕ → ℝ} {B : Multiset ℕ} {v : ℝ}

/-- Early duration of zero nominal mass has a zero stopping operator. -/
theorem record_support {E : Type*} (φ : ℕ → E → ℝ) (ht : Last L w t)
    (x : E) (y : Record t) (hy : 0 < law (tail L w) φ t y x) :
    index y < L ∧ 0 < w (index y) := by
  cases y with
  | inr b =>
    exact ⟨ht.lt, ht.final_mass.symm ▸ ht.pos⟩
  | inl i =>
    have hi := i.isLt.trans ht.lt
    refine ⟨hi, ?_⟩
    change 0 < w i.val
    by_contra! h
    have hz := le_antisymm h (ht.law.nonneg i.val hi)
    have he : tail L w (i.val + 1) = tail L w i.val :=
      (sub_eq_zero.mp ((tail_diff w hi).trans hz)).symm
    have hp := ht.reached i.isLt.le
    simp [law, early, mass, stop, he, div_self hp.ne'] at hy

/-- A tree of physical filters, with a fixed remaining multiset at each
node. Every supported duration consumes one copy, even on an early stop. -/
inductive Uses (L : ℕ) : Multiset ℕ → ℝ → Prop where
  | done : Uses L 0 0
  | block {B : Multiset ℕ} {w continuation : ℕ → ℝ} {t : ℕ}
      (ht : Last L w t)
      (available : ∀ j < L, 0 < w j → j + 1 ∈ B)
      (next : ∀ j < L, 0 < w j → Uses L (B.erase (j + 1)) (continuation j)) :
      Uses L B (information (law (tail L w) (gates (fun _ => 1)) t) +
        ∑ j ∈ range L, w j * continuation j)

theorem every_record {E : Type*} (φ : ℕ → E → ℝ) (ht : Last L w t)
    (available : ∀ j < L, 0 < w j → j + 1 ∈ B)
    {continuation : ℕ → ℝ}
    (next : ∀ j < L, 0 < w j → Uses L (B.erase (j + 1)) (continuation j))
    (x : E) (y : Record t) (hy : 0 < law (tail L w) φ t y x) :
    index y + 1 ∈ B ∧ Uses L (B.erase (index y + 1)) (continuation (index y)) := by
  obtain ⟨hi, hp⟩ := record_support φ ht x y hy
  exact ⟨available _ hi hp, next _ hi hp⟩

theorem Uses.from_step {V : ℕ → ℝ} (hw : IsLaw L w)
    (ha : ∀ j < L, 0 < w j → j + 1 ∈ B)
    (hn : ∀ j < L, 0 < w j → Uses L (B.erase (j + 1)) (V (m - (j + 1)))) :
    Uses L B (step L m w V) := by
  obtain ⟨t, ht⟩ := exists_last hw
  have hu := Uses.block (continuation := fun j => V (m - (j + 1))) ht ha hn
  rw [unit_information ht] at hu
  exact hu

theorem Uses.earns (hu : Uses L B v) : Earns L B.sum v := by
  induction hu with
  | done => exact Earns.done
  | @block B w c t ht ha _ ih =>
    have hs (j : ℕ) (hj : j < L) (hp : 0 < w j) :
        j + 1 + (B.erase (j + 1)).sum = B.sum := by
      rw [← Multiset.sum_cons, Multiset.cons_erase (ha j hj hp)]
    have hw : Feasible L B.sum w :=
      ⟨ht.law, fun j hj hp => (Nat.le_add_right _ _).trans_eq (hs j hj hp)⟩
    rw [unit_information ht]
    refine Earns.block (continuation := c) hw fun j hj hp => ?_
    rw [← hs j hj hp, Nat.add_sub_cancel_left]
    exact ih _ hj hp

theorem caps_use (hL : 0 < L) (q : ℕ) :
    Uses L (Multiset.replicate q L) (stopped L (q * L)) := by
  induction q with
  | zero => simp only [Multiset.replicate_zero, Nat.zero_mul, stopped_zero]; exact Uses.done
  | succ q ih =>
    have he (j : ℕ) (hp : 0 < point L j) : j + 1 = L := by
      by_contra h
      simp [point, h] at hp
    rw [← cap_step q hL, Multiset.replicate_succ]
    refine Uses.from_step (point_law hL le_rfl) ?_ ?_
    · exact fun j _ hp => Multiset.mem_cons.mpr (Or.inl (he j hp))
    intro j _ hp
    rw [he j hp, Multiset.erase_cons_head, Nat.succ_mul, Nat.add_sub_cancel]
    exact ih

theorem mixed_use (hr₀ : 0 < r) (hr : r < L) (q : ℕ) :
    Uses L (r ::ₘ Multiset.replicate q L) (stopped L (q * L + r)) := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rw [← mix_step q hr₀ hr]
    refine Uses.from_step (mix_law q hr₀ hr) ?_ ?_
    · intro j _ hp
      rcases mix_support hp with he | ⟨hq, he⟩
      · exact Multiset.mem_cons.mpr (Or.inl he)
      exact Multiset.mem_cons.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hq.ne', he⟩))
    intro j _ hp
    rcases mix_support hp with he | ⟨hq, he⟩
    · rw [he, Multiset.erase_cons_head, Nat.add_sub_cancel]
      exact caps_use (hr₀.trans hr) q
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [he, Multiset.erase_cons_tail _ hr.ne, Multiset.replicate_succ,
      Multiset.erase_cons_head, Nat.succ_mul, Nat.add_right_comm, Nat.add_sub_cancel]
    exact ih k (Nat.lt_succ_self k)

theorem inventory_uses (q : ℕ) (hr : r < L) :
    Uses L (inventory L q r) (stopped L (q * L + r)) := by
  unfold inventory
  split
  next hz => subst r; rw [Nat.add_zero]; exact caps_use hr q
  next hz => exact mixed_use (Nat.pos_of_ne_zero hz) hr q

theorem stopped_optimum (hL : 0 < L) (m : ℕ) :
    IsGreatest {v | Earns L m v} (stopped L m) := by
  constructor
  · have h := (inventory_uses (m / L) (Nat.mod_lt m hL)).earns
    rw [inventory_sum, decompose] at h
    exact h
  · exact fun _ h => Earns.le h

/-- The same inventory attains both optima, with no unused budget. -/
theorem common_inventory (q : ℕ) (hr : r < L) :
    Valid L (inventory L q r) ∧ (inventory L q r).sum = q * L + r ∧
    score (inventory L q r) = (q : ℝ) * (L : ℝ) ^ 2 + (r : ℝ) ^ 2 ∧
    Uses L (inventory L q r) (((q : ℝ) * L + r) * L -
      (r : ℝ) * ((L : ℝ) - r) / ((q : ℝ) + 1)) := by
  rw [← declared_eq q hr, ← stopped_eq q hr]
  exact ⟨inventory_valid _ hr, inventory_sum _ _ _, inventory_score _ hr, inventory_uses _ hr⟩


end QuantumLearning.StopCap
end

end Papers.quantum_learning_and_measurement
