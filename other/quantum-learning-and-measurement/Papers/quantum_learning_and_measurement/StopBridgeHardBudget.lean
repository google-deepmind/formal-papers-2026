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

public import Papers.quantum_learning_and_measurement.StopBridgePotential

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


/-- `charges` is given by `(l.map charge).sum`. -/
def charges (l : List ℕ) := (l.map charge).sum

lemma charges_cons (i : ℕ) (l : List ℕ) : charges (i::l) = charge i + charges l := by
  simp [charges]

lemma charges_ones (n : ℕ) : charges (List.replicate n 1) = 0 := by
  simp [charges,charge]

lemma charge_identity (l : List ℕ) : Tree.cost l = (l.sum:ℝ) + charges l := by
  induction l with
  | nil => simp [Tree.cost,charges]
  | cons i l ih =>
    rw [Tree.cost_cons,ih,charges_cons,List.sum_cons,Nat.cast_add,Nat.cast_add,charge_cast]
    ring

/-- `permitted` is given by `{l | l ∈ compositions n ∧ charges l ≤ b}`. -/
def permitted (n b : ℕ) : Set (List ℕ) := {l | l ∈ compositions n ∧ charges l ≤ b}

lemma complete (n b : ℕ) : List.replicate n 1 ∈ permitted n b := by
  refine ⟨⟨ones_sum n,fun i hi => ones_positive n i (Multiset.mem_coe.mpr hi)⟩,?_⟩
  simp [charges_ones]

lemma family (n b : ℕ) : Family n (permitted n b) :=
  ⟨⟨_,complete n b⟩,fun _ hl => hl.1.1,fun _ hl => hl.1.2⟩

/-- `Allowed` is given by `t.allowed = permitted n b`. -/
def Allowed (n b : ℕ) (t : Tree) := t.allowed = permitted n b

lemma available (n b : ℕ) : ∃ t, Allowed n b t := (family n b).realized

namespace Allowed

variable {d : Choices} {u : ℕ → Tree}

lemma whole (h : Allowed n b t) : Tree.Whole n t := by
  intro l hl
  rw [h] at hl
  exact hl.1.1

lemma cost (h : Allowed n b t) : t.declared ≤ n + (b:ℝ) := by
  obtain ⟨l,hl,he⟩ := t.declared_max.1
  rw [← he,charge_identity,h.whole l hl]
  rw [h] at hl
  exact add_le_add le_rfl (Nat.cast_le.mpr hl.2)

lemma end_time (h : Allowed n b .endRun) : n = 0 :=
  (h.whole [] (by simp [Tree.allowed])).symm

lemma positive (h : Allowed n b (.node d u)) : 0 < n := by
  obtain ⟨i,hi⟩ := d.active
  exact (d.positive i hi).trans_le (h.whole.child hi).1

lemma choices (h : Allowed n b (.node d u)) :
    i ∈ d.set ↔ 0 < i ∧ i ≤ n ∧ charge i ≤ b := by
  constructor
  · intro hi
    obtain ⟨l,hl⟩ := (u i).active
    have hh := (Tree.cons_allowed (d:=d) l).mpr ⟨hi,hl⟩
    rw [h] at hh
    exact ⟨d.positive i hi,(h.whole.child hi).1,(Nat.le_add_right _ (charges l)).trans hh.2⟩
  rintro ⟨hi,hn,hb⟩
  have hl : i :: List.replicate (n-i) 1 ∈ (Tree.node d u).allowed := by
    rw [h]
    refine ⟨⟨?_,List.forall_mem_cons.mpr ⟨hi,(complete (n-i) b).1.2⟩⟩,?_⟩
    · rw [List.sum_cons,(complete (n-i) b).1.1,Nat.add_sub_of_le hn]
    rw [charges_cons,charges_ones,add_zero]
    exact hb
  exact ((Tree.cons_allowed _).mp hl).1

lemma child (h : Allowed n b (.node d u)) (hi : i ∈ d.set) :
    Allowed (n-i) (b-charge i) (u i) := by
  obtain ⟨h1,h2,h3⟩ := h.choices.mp hi
  ext l
  have he := Tree.cons_allowed (d:=d) (c:=u) (i:=i) l
  rw [h,and_iff_right hi] at he
  rw [← he]
  simp only [permitted,compositions,Set.mem_ofPred_eq,List.sum_cons,List.forall_mem_cons,
    charges_cons,h1,true_and]
  have hs : i + l.sum = n ↔ l.sum = n-i := by omega
  have hc : charge i + charges l ≤ b ↔ charges l ≤ b-charge i := by omega
  rw [hs,hc]

lemma ones (h : Allowed n b (.node d u)) : 1 ∈ d.set :=
  h.choices.mpr ⟨by decide,h.positive,by simp [charge]⟩

lemma attempts (h : Allowed n b (.node d u)) (hl : b.sqrt ≤ n) :
    durations b.sqrt ⊆ d.set := by
  intro i hi
  have hh := durations_iff.mp hi
  exact h.choices.mpr ⟨hh.1,hh.2.trans hl,charge_allowed hi⟩

end Allowed
end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
