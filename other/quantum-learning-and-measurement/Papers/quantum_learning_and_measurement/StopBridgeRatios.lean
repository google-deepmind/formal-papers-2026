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

public import Papers.quantum_learning_and_measurement.StopBridgeSorted

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `ones` is given by `List.replicate m 1`. -/
def ones (m : ℕ) : Multiset ℕ := List.replicate m 1

lemma ones_positive (m : ℕ) : Positive (ones m) := by
  intro i hi
  rw [(List.mem_replicate.mp (Multiset.mem_coe.mp hi)).2]
  decide

@[simp] lemma ones_sum (m : ℕ) : (ones m).sum = m := by
  simp [ones,List.sum_replicate]

@[simp] lemma ones_energy (m : ℕ) : energy (ones m) = m := by
  simp [ones,energy,List.sum_replicate]

lemma ones_cap (m : ℕ) (hl : 0 < L) : Cap (ones m) L := by
  intro i hi
  rw [(List.mem_replicate.mp (Multiset.mem_coe.mp hi)).2]
  exact hl

/-- `compositions` is given by `{l | l.sum = m ∧ ∀ i ∈ l, 0 < i}`. -/
def compositions (m : ℕ) : Set (List ℕ) :=
  {l | l.sum = m ∧ ∀ i ∈ l, 0 < i}

lemma compositions_family (m : ℕ) : Family m (compositions m) :=
  ⟨⟨List.replicate m 1,ones_sum m,fun i hi =>
    ones_positive m i (Multiset.mem_coe.mpr hi)⟩,fun _ hl => hl.1,fun _ hl => hl.2⟩

lemma Tree.finite (t : Tree) : t.allowed.Finite := by
  induction t with
  | endRun => rw [allowed]; exact Set.finite_singleton _
  | node d c ih =>
    have hh := d.set.finite_toSet.biUnion (t:=fun i => List.cons i '' (c i).allowed)
      (fun i _ => (ih i).image _)
    apply hh.subset
    rintro (_|⟨i,l⟩) hl
    · exact (nil_forbidden hl).elim
    obtain ⟨hi,hs⟩ := (cons_allowed _).mp hl
    exact Set.mem_iUnion₂.mpr ⟨i,hi,l,hs,rfl⟩

lemma compositions_finite (m : ℕ) : (compositions m).Finite := by
  obtain ⟨t,ht⟩ := (compositions_family m).realized
  rw [← ht]
  exact t.finite

/-- `Tree.ratio` is given by `t.stopped / t.declared`. -/
def Tree.ratio (t : Tree) := t.stopped / t.declared

lemma Tree.ratio_eq {u : Tree} (h : t.allowed = u.allowed) : t.ratio = u.ratio := by
  have he : t.declared = u.declared := t.declared_max.unique (by rw [h]; exact u.declared_max)
  rw [ratio,ratio,same h,he]

lemma Tree.Whole.declared (h : Tree.Whole m t) : (m:ℝ) ≤ t.declared := by
  obtain ⟨l,hl,he⟩ := t.declared_max.1
  rw [← he,← energy_list,← h _ hl]
  simpa using energy_ge (l:Multiset ℕ)

/-- `allRatios` is given by `{x | ∃ t : Tree, Tree.Whole m t ∧ t.ratio = x}`. -/
def allRatios (m : ℕ) : Set ℝ := {x | ∃ t : Tree, Tree.Whole m t ∧ t.ratio = x}
/-- `fixedRatios` is given by `{x | ∃ B t, B.sum = m ∧ Stock B t ∧ t.ratio = x}`. -/
def fixedRatios (m : ℕ) : Set ℝ := {x | ∃ B t, B.sum = m ∧ Stock B t ∧ t.ratio = x}

lemma ratios_subset (m : ℕ) : fixedRatios m ⊆ allRatios m := by
  rintro _ ⟨B,t,rfl,h,rfl⟩
  exact ⟨t,h.whole,rfl⟩

lemma ratios_nonempty (m : ℕ) : (fixedRatios m).Nonempty := by
  obtain ⟨t,ht⟩ := (ones_positive m).tree
  exact ⟨_,ones m,t,ones_sum m,ht,rfl⟩

lemma ratios_finite (m : ℕ) : (allRatios m).Finite := by
  let S := {x : ℝ | ∃ t : Tree, Tree.Whole m t ∧ t.ratio = x}
  have hh : ∀ x : ℝ, ∃ t : Tree, x ∈ S → Tree.Whole m t ∧ t.ratio = x := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨t,ht,he⟩ := hx
      exact ⟨t,fun _ => ⟨ht,he⟩⟩
    exact ⟨.endRun,fun h => (hx h).elim⟩
  choose T ht using hh
  have hf : ((fun x => (T x).allowed) '' S).Finite := by
    apply (compositions_finite m).powerset.subset
    rintro _ ⟨x,hx,rfl⟩
    exact fun l hl => ⟨(ht x hx).1 l hl, Tree.positive hl⟩
  exact hf.of_finite_image (fun x hx y hy he =>
    (ht x hx).2.symm.trans ((Tree.ratio_eq he).trans (ht y hy).2))

/-- `rho` is given by `sSup (fixedRatios m)`. -/
def rho (m : ℕ) := sSup (fixedRatios m)
/-- `rhoAll` is given by `sSup (allRatios m)`. -/
def rhoAll (m : ℕ) := sSup (allRatios m)

theorem fixed_max (m : ℕ) : IsGreatest (fixedRatios m) (rho m) := by
  have hf := (ratios_finite m).subset (ratios_subset m)
  exact ⟨hf.isCompact.sSup_mem (ratios_nonempty m),fun _ h => le_csSup hf.bddAbove h⟩

theorem all_max (m : ℕ) : IsGreatest (allRatios m) (rhoAll m) := by
  exact ⟨(ratios_finite m).isCompact.sSup_mem ((ratios_nonempty m).mono (ratios_subset m)),
    fun _ h => le_csSup (ratios_finite m).bddAbove h⟩

lemma fixed_le_all (m : ℕ) : rho m ≤ rhoAll m :=
  (all_max m).2 (ratios_subset m (fixed_max m).1)

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
