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

public import Papers.quantum_learning_and_measurement.StopBridgePointMass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `Positive` is given by `∀ i ∈ B, 0 < i`. -/
def Positive (B : Multiset ℕ) := ∀ i ∈ B, 0 < i
/-- `Cap` is given by `∀ i ∈ B, i ≤ L`. -/
def Cap (B : Multiset ℕ) (L : ℕ) := ∀ i ∈ B, i ≤ L
/-- `Stock` is given by `∀ l : List ℕ, l ∈ t.allowed ↔ (l:Multiset ℕ) = B`. -/
def Stock (B : Multiset ℕ) (t : Tree) := ∀ l : List ℕ, l ∈ t.allowed ↔ (l:Multiset ℕ) = B

/-- `energy` is given by `(B.map (fun i : ℕ => (i:ℝ)^2)).sum`. -/
def energy (B : Multiset ℕ) := (B.map (fun i : ℕ => (i:ℝ)^2)).sum

lemma energy_list (l : List ℕ) : energy l = Tree.cost l := by
  rw [energy,Multiset.map_coe,Multiset.sum_coe,Tree.cost]

lemma energy_cons (i : ℕ) (B : Multiset ℕ) :
    energy (i ::ₘ B) = (i:ℝ)^2 + energy B := by simp [energy]

lemma energy_erase (hi : i ∈ B) : (i:ℝ)^2 + energy (B.erase i) = energy B := by
  rw [← energy_cons,Multiset.cons_erase hi]

lemma energy_ge (B : Multiset ℕ) : (B.sum:ℝ) ≤ energy B := by
  induction B using Multiset.induction_on with
  | empty => simp [energy]
  | cons i B ih =>
    rw [energy_cons,Multiset.sum_cons,Nat.cast_add]
    exact add_le_add (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) i) ih

lemma Positive.count (h : Positive B) : B.card ≤ B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons i B ih =>
    have hi := h i (by simp)
    have hh := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    rw [Multiset.card_cons,Multiset.sum_cons]
    omega

lemma Positive.tree (h : Positive B) : ∃ t, Stock B t := by
  let F := {l : List ℕ | (l:Multiset ℕ) = B}
  have hf : Family B.sum F := by
    refine ⟨⟨B.toList,Multiset.coe_toList B⟩,?_,?_⟩
    · intro l hl
      rw [← show (l:Multiset ℕ) = B from hl,Multiset.sum_coe]
    · intro l hl i hi
      apply h
      rw [← show (l:Multiset ℕ) = B from hl]
      exact Multiset.mem_coe.mpr hi
  obtain ⟨t,ht⟩ := hf.realized
  exact ⟨t,fun l => by rw [ht]; rfl⟩

lemma Cap.total (B : Multiset ℕ) : Cap B B.sum := fun _ h => Multiset.le_sum_of_mem h

lemma Cap.erase (h : Cap B L) (i : ℕ) : Cap (B.erase i) L :=
  fun j hj => h j (Multiset.mem_of_mem_erase hj)

namespace Stock

variable {d : Choices} {c : ℕ → Tree}

lemma whole (h : Stock B t) : t.Whole B.sum := by
  intro l hl
  rw [← (h l).mp hl,Multiset.sum_coe]

lemma positive (h : Stock B t) : Positive B :=
  fun _ hi => Tree.positive ((h B.toList).mpr (Multiset.coe_toList _))
    _ (Multiset.mem_toList.mpr hi)

lemma unique (h : Stock B t) {u : Tree} (hu : Stock B u) : t.stopped = u.stopped :=
  Tree.same (Set.ext fun l => (h l).trans (hu l).symm)

lemma fixed_cost (h : Stock B t) : t.declared = energy B := by
  obtain ⟨l,hl,he⟩ := t.declared_max.1
  rw [← he,← (h l).mp hl,energy_list]

lemma cost (h : Stock B t) : energy B ≤ t.stopped := by
  rw [← h.fixed_cost]
  exact t.at_least_declared

lemma empty (h : Stock B .endRun) : B = 0 :=
  ((h []).mp (by simp [Tree.allowed])).symm

lemma choices (h : Stock B (.node d c)) : d.set = B.toFinset := by
  ext i
  rw [Multiset.mem_toFinset]
  constructor
  · intro hi
    obtain ⟨l,hl⟩ := (c i).active
    have he := (h _).mp ((Tree.cons_allowed l).mpr ⟨hi,hl⟩)
    rw [← he]
    exact Multiset.mem_coe.mpr List.mem_cons_self
  intro hi
  have he : ((i :: (B.erase i).toList : List ℕ) : Multiset ℕ) = B := by
    change i ::ₘ ((B.erase i).toList : Multiset ℕ) = B
    rw [Multiset.coe_toList,Multiset.cons_erase hi]
  exact ((Tree.cons_allowed _).mp ((h _).mpr he)).1

lemma available (h : Stock B (.node d c)) : i ∈ d.set ↔ i ∈ B := by
  rw [h.choices,Multiset.mem_toFinset]

lemma child (h : Stock B (.node d c)) (hi : i ∈ d.set) : Stock (B.erase i) (c i) := by
  intro l
  have he := h (i :: l)
  rw [Tree.cons_allowed,and_iff_right hi] at he
  refine he.trans ?_
  change i ::ₘ (l : Multiset ℕ) = B ↔ (l : Multiset ℕ) = B.erase i
  exact ⟨fun hh => by rw [← hh,Multiset.erase_cons_head],
    fun hh => by rw [hh,Multiset.cons_erase (h.available.mp hi)]⟩

lemma limit (h : Stock B (.node d c)) (hc : Cap B L) : d.last ≤ L :=
  hc _ (h.available.mp d.last_mem)

lemma nonempty (h : Stock B (.node d c)) : B ≠ 0 :=
  Multiset.toFinset_nonempty.mp (h.choices ▸ d.active)

end Stock

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
