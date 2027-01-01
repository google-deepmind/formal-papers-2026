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

public import Papers.quantum_learning_and_measurement.PaperFigureRuns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exactly one representative of each physical register order
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

lemma prefix_order {a b : ℕ} {x y : List ℕ}
    (h : List.replicate a 16 ++ 1 :: x = List.replicate b 16 ++ 1 :: y) : a ≤ b := by
  by_contra! hg
  have he := congrArg (fun z : List ℕ => z[b]?) h
  rw [List.getElem?_append_left (by simpa using hg),
    List.getElem?_append_right (by simp),List.getElem?_replicate] at he
  simp [hg] at he

lemma cuts_injective (s : ℕ) (u v : List ℕ) (hu : u.length = s + 1) (hv : v.length = s + 1)
    (he : cuts 16 1 u = cuts 16 1 v) : u = v := by
  induction s generalizing u v with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hu
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hv
    have hl := congrArg List.length he
    simp only [cuts_single,List.length_replicate] at hl
    rw [hl]
  | succ s ih =>
    obtain _|⟨a,us⟩ := u
    · simp at hu
    obtain _|⟨b,vs⟩ := v
    · simp at hv
    simp only [List.length_cons,Nat.succ.injEq] at hu hv
    have peel (c : ℕ) (w : List ℕ) (hw : w.length = s+1) :
        cuts 16 1 (c::w) = List.replicate c 16 ++ 1 :: cuts 16 1 w := by
      cases w with
      | nil => simp at hw
      | cons x l => exact cuts_cons _ _ _ _ _
    rw [peel a us hu,peel b vs hv] at he
    have h : a = b := le_antisymm (prefix_order he) (prefix_order he.symm)
    subst b
    have ht := (List.cons.inj (List.append_cancel_left he)).2
    rw [ih us vs hu hv ht]

lemma cuts_inventory (l : List ℕ) (h : l ≠ []) :
    (cuts 16 1 l).Perm (List.replicate l.sum 16 ++ List.replicate (l.length-1) 1) := by
  induction l with
  | nil => contradiction
  | cons a ls ih =>
    cases ls with
    | nil => simp [cuts_single]
    | cons b ls =>
      rw [cuts_cons,List.sum_cons,List.replicate_add,List.append_assoc]
      apply List.Perm.append_left
      have ht := ih (by simp)
      refine (ht.cons 1).trans ?_
      simp only [List.length_cons,Nat.add_sub_cancel]
      rw [List.replicate_succ (n:=ls.length) (a:=1)]
      exact List.perm_middle.symm

/-- `schedules` is given by `(runs s g).map (cuts 16 1)`. -/
def schedules (s g : ℕ) := (runs s g).map (cuts 16 1)

theorem exact_schedules (s g : ℕ) (l : List ℕ) :
    l ∈ schedules s g ↔ l.Perm (List.replicate g 16 ++ List.replicate s 1) := by
  rw [schedules,List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h := cuts_inventory u (runs_nonempty hu)
    obtain ⟨hl,hs⟩ := (runs_mem _ _ _).mp hu
    simpa only [hl,hs,Nat.add_sub_cancel] using h
  intro h
  obtain ⟨a,rs,rfl,rfl,rfl⟩ := decompose h
  exact ⟨a::rs,by simp [runs_mem],rfl⟩

theorem unique_schedules (s g : ℕ) : (schedules s g).Nodup := by
  rw [schedules,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (runs_nodup s g).pairwise_of_forall_ne
  intro u hu v hv h
  exact fun he => h (cuts_injective s u v ((runs_mem _ _ _).mp hu).1
    ((runs_mem _ _ _).mp hv).1 he)
end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
