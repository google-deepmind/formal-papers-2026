module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Mathlib.InformationTheory.Hamming
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity

/-!
# Assignments, indexed clauses and forcing

A sign is the value making a literal true. Signs off the scope are ignored.
Clause indices are retained, so two occurrences may have identical scopes and signs.
-/

namespace Papers.arxiv_2611_05981

public section

open BooleanFunction

/-- An assignment on the variables of a formula. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- A simple signed clause with one literal per variable in its scope. -/
structure Clause (n : ℕ) where
  /-- Variables occurring in the clause. -/
  vars : Finset (Fin n)
  /-- Polarity at each variable. -/
  sign : Assignment n

/-- A formula with `n` variables and `m` indexed clause occurrences. -/
abbrev Formula (n m : ℕ) := Fin m → Clause n

variable {n m : ℕ}

/-- The disagreement set from §2. -/
@[expose] def delta (x y : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ y i

@[simp] theorem mem_delta {x y : Assignment n} {i : Fin n} :
    i ∈ delta x y ↔ x i ≠ y i := by simp [delta]

theorem card_delta (x y : Assignment n) : (delta x y).card = hammingDist x y := rfl

/-- Definition 3.1. Variables whose literals are true. -/
@[expose] def sat (C : Clause n) (x : Assignment n) : Finset (Fin n) :=
  C.vars.filter fun i => x i = C.sign i

@[simp] theorem mem_sat {C : Clause n} {x : Assignment n} {i : Fin n} :
    i ∈ sat C x ↔ i ∈ C.vars ∧ x i = C.sign i :=
  Finset.mem_filter

/-- Definition 3.1. The clause has exactly one true literal, at `v`. -/
@[expose] def Forces (C : Clause n) (x : Assignment n) (v : Fin n) : Prop :=
  sat C x = {v}

instance (C : Clause n) (x : Assignment n) (v : Fin n) : Decidable (Forces C x v) :=
  inferInstanceAs (Decidable (sat C x = {v}))

/-- Satisfaction of the subformula selected by a set of clause indices. -/
@[expose] def Satisfies (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) : Prop :=
  ∀ j ∈ I, (sat (F j) x).Nonempty

instance (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :
    Decidable (Satisfies F I x) :=
  inferInstanceAs (Decidable (∀ j ∈ I, (sat (F j) x).Nonempty))

/-- The solutions of the selected subformula, including the empty solution set. -/
@[expose] def solutions (F : Formula n m) (I : Finset (Fin m)) : Finset (Assignment n) :=
  Finset.univ.filter (Satisfies F I)

@[simp] theorem mem_solutions {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n} :
    x ∈ solutions F I ↔ Satisfies F I x := by simp [solutions]

/-- When a forced variable changes, another literal must change to become true. -/
theorem Forces.other_change {C : Clause n} {x y : Assignment n} {v : Fin n}
    (h : Forces C x v) (hy : (sat C y).Nonempty) (hv : x v ≠ y v) :
    ∃ w ∈ C.vars, w ≠ v ∧ x w ≠ y w := by
  obtain ⟨w, hw⟩ := hy
  obtain ⟨hwC, hwy⟩ := mem_sat.mp hw
  have hxv : v ∈ sat C x := h.symm ▸ Finset.mem_singleton_self v
  have hne : w ≠ v := by
    rintro rfl
    exact hv ((mem_sat.mp hxv).2.trans hwy.symm)
  refine ⟨w, hwC, hne, fun heq => hne ?_⟩
  have hwx : w ∈ sat C x := mem_sat.mpr ⟨hwC, heq.trans hwy⟩
  rw [show sat C x = {v} from h] at hwx
  exact Finset.mem_singleton.mp hwx

/-- The legal moves in Algorithm 4 can be found by marking the unique true
literal of each singly satisfied clause in one scan of the formula. -/
theorem satisfies_flip_iff {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
    (hx : Satisfies F I x) (v : Fin n) :
    Satisfies F I (flipCoord v x) ↔ ∀ j ∈ I, ¬ Forces (F j) x v := by
  constructor
  · intro hy j hj h
    obtain ⟨w, _, hw, hdiff⟩ := h.other_change (hy j hj) (by simp)
    exact hdiff (flipCoord_of_ne x hw).symm
  · intro h j hj
    by_contra hnone
    have hsub : ∀ w ∈ sat (F j) x, w = v := by
      intro w hw
      by_contra hwv
      obtain ⟨hwC, hwx⟩ := mem_sat.mp hw
      exact hnone ⟨w, mem_sat.mpr ⟨hwC, (flipCoord_of_ne x hwv).trans hwx⟩⟩
    apply h j hj
    obtain ⟨u, hu⟩ := hx j hj
    have hv : v ∈ sat (F j) x := hsub u hu ▸ hu
    exact Finset.ext fun w => by
      rw [Finset.mem_singleton]
      exact ⟨hsub w, fun e => e.symm ▸ hv⟩

end

end Papers.arxiv_2611_05981
