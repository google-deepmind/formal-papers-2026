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

public import Papers.quantum_learning_and_measurement.StopBridgeCapSupport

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


/-- `fullSet` is given by `{l | l ∈ compositions m ∧ ∀ i ∈ l, i ≤ L}`. -/
def fullSet (L m : ℕ) : Set (List ℕ) :=
  {l | l ∈ compositions m ∧ ∀ i ∈ l, i ≤ L}

/-- `Full` is given by `t.allowed = fullSet L m`. -/
def Full (L m : ℕ) (t : Tree) := t.allowed = fullSet L m

lemma full_tree (hl : 0 < L) (m : ℕ) : ∃ t, Full L m t := by
  have hf : Family m (fullSet L m) := by
    refine ⟨⟨List.replicate m 1,(Budget.complete m 0).1,?_⟩,fun _ h => h.1.1,
      fun _ h => h.1.2⟩
    exact fun i hi => ones_cap m hl i (Multiset.mem_coe.mpr hi)
  exact hf.realized

lemma Full.whole (h : Full L m t) : Tree.Whole m t := by
  intro l hl
  rw [h] at hl
  exact hl.1.1

lemma Full.bound (h : Full L m t) : Tree.Bounded L t := by
  intro l hl
  rw [h] at hl
  exact hl.2

/-- `stock` is given by `StopCap.inventory L (m/L) (m%L)`. -/
def stock (L m : ℕ) := StopCap.inventory L (m/L) (m%L)

lemma stock_sum (L m : ℕ) : (stock L m).sum = m :=
  (StopCap.inventory_sum _ _ _).trans (StopCap.decompose L m)

lemma stock_valid (hl : 0 < L) (m : ℕ) : StopCap.Valid L (stock L m) :=
  StopCap.inventory_valid _ (Nat.mod_lt _ hl)

lemma stock_tree (hl : 0 < L) (m : ℕ) : ∃ t, Stock (stock L m) t :=
  Positive.tree (fun i hi => (stock_valid hl m i hi).1)

lemma stock_bounded (hl : 0 < L) (ht : Stock (stock L m) t) :
    Tree.Bounded L t := by
  intro l hh i hi
  apply (stock_valid hl m i _).2
  rw [← (ht _).mp hh]
  exact Multiset.mem_coe.mpr hi

lemma stock_whole (ht : Stock (stock L m) t) : Tree.Whole m t := by
  have hh := ht.whole
  rwa [stock_sum] at hh

theorem stock_exact (hl : 0 < L) (ht : Stock (stock L m) t) :
    t.stopped = StopCap.stopped L m ∧ t.declared = StopCap.declared L m := by
  have hr := Nat.mod_lt m hl
  have hu := StopCap.inventory_uses (m/L) hr
  rw [StopCap.decompose] at hu
  have he := StopCap.inventory_score (m/L) hr
  rw [StopCap.decompose] at he
  exact ⟨le_antisymm (cap_upper (stock_whole ht) (stock_bounded hl ht))
      (uses hu ht (fun i hi => (stock_valid hl m i hi).2)),ht.fixed_cost.trans he⟩

lemma Full.contains (h : Full L m t) {u : Tree} (hu : Tree.Whole m u)
    (hb : Tree.Bounded L u) : u.allowed ⊆ t.allowed := by
  rw [h]
  exact fun l hl => ⟨⟨hu _ hl,Tree.positive hl⟩,hb l hl⟩

lemma declared_mono {u : Tree} (h : t.allowed ⊆ u.allowed) : t.declared ≤ u.declared :=
  u.declared_max.2 (Set.image_mono h t.declared_max.1)

theorem Full.exact_values (h : Full L m t) (hl : 0 < L) :
    t.stopped = StopCap.stopped L m ∧ t.declared = StopCap.declared L m := by
  obtain ⟨u,hu⟩ := stock_tree hl m
  have hh := h.contains (stock_whole hu) (stock_bounded hl hu)
  have he := stock_exact hl hu
  exact ⟨le_antisymm (cap_upper h.whole h.bound) (he.1.ge.trans (Tree.mono hh)),
    le_antisymm (declared_upper hl h.whole h.bound) (he.2.ge.trans (declared_mono hh))⟩

end CoherenceLimit
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
