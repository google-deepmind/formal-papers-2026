/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.Boxes
public import Mathlib.Data.Finset.Sum

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Labels for a stack of frusta

The layer number is written in unary. Two consecutive layers therefore
differ in one sign. The six remaining directions record the corners of
each horizontal cube.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.Frusta

/-- The levels of a stack of `t + 1` frusta. -/
abbrev Layer (t : ℕ) := Fin (t + 2)
/-- The intervals between successive levels. -/
abbrev Gap (t : ℕ) := Fin (t + 1)
/-- Signs of a vertex in a six-dimensional layer. -/
abbrev Corner := Bits (Fin 6)
/-- A vertex identified by its height and its six signs. -/
abbrev Label (t : ℕ) := Layer t × Corner
/-- Each direction either crosses a gap or changes a sign within a layer. -/
abbrev Dir (t : ℕ) := Gap t ⊕ Fin 6

variable {t : ℕ}

/-- An increasing unary code with `r` true bits. -/
def step (r : Layer t) : Bits (Gap t) := fun i => decide (i.val < r.val)

theorem step_injective : Function.Injective (step (t := t)) := by
  intro r s h
  have hn (r s : Layer t) (h : step r = step s) : ¬r.val < s.val := by
    intro hrs
    have he := congrFun h (⟨r.val, by omega⟩ : Gap t)
    simp [step, hrs] at he
  exact Fin.ext (le_antisymm (not_lt.mp (hn s r h.symm)) (not_lt.mp (hn r s h)))

/-- Concatenate the unary height code with the six signs of the corner. -/
def code (t : ℕ) : Label t ↪ Bits (Dir t) where
  toFun x := Sum.elim (step x.1) x.2
  inj' := fun _ _ h => Prod.ext
    (step_injective (funext fun i => congrFun h (.inl i)))
    (funext fun i => congrFun h (.inr i))

@[simp] theorem code_left (r : Layer t) (s : Corner) (i : Gap t) :
    code t (r, s) (.inl i) = step r i := rfl
@[simp] theorem code_right (r : Layer t) (s : Corner) (i : Fin 6) :
    code t (r, s) (.inr i) = s i := rfl

theorem mem_box_disjSum {s : Corner} {r : Layer t}
    {B : Finset (Gap t)} {A : Finset (Fin 6)} {y : Bits (Dir t)} :
    y ∈ box (code t (r, s)) (B.disjSum A) ↔
      (fun i => y (.inl i)) ∈ box (step r) B ∧
      (fun i => y (.inr i)) ∈ box s A := by
  constructor
  · intro h
    exact ⟨fun i hi => h (.inl i) (by simpa using hi),
      fun i hi => h (.inr i) (by simpa using hi)⟩
  · rintro ⟨hl, hr⟩ (i | j) h
    · exact hl i (by simpa using h)
    · exact hr j (by simpa using h)

/-- The only unary words in an edge are its endpoints, and both occur. -/
theorem step_box (i : Gap t) :
    box (step i.castSucc) {i} = {step i.castSucc, step i.succ} := by
  have he (j : Gap t) (hj : j ≠ i) : step i.succ j = step i.castSucc j := by
    simp only [step, Fin.val_succ, Fin.val_castSucc]
    have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
    have heq : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp only [heq]
  ext u
  constructor
  · intro h
    cases hu : u i
    · left
      ext j
      by_cases hj : j = i
      · subst j
        simp [hu, step]
      exact h j (by simp [hj])
    · right
      ext j
      by_cases hj : j = i
      · subst j
        simp [hu, step]
      exact (h j (by simp [hj])).trans (he j hj).symm
  · rintro (rfl | h)
    · exact mem_box _ _
    · rw [Set.mem_singleton_iff.mp h]
      exact fun j hj => he j (by simpa using hj)

theorem image_level (r : Layer t) (s : Corner) (A : Finset (Fin 6)) :
    code t '' {x | x.1 = r ∧ x.2 ∈ box s A} =
      box (code t (r, s)) ((∅ : Finset (Gap t)).disjSum A) := by
  ext y
  rw [mem_box_disjSum, box_empty]
  constructor
  · rintro ⟨⟨k, u⟩, ⟨h, hu⟩, rfl⟩
    change k = r at h
    subst k
    exact ⟨rfl, hu⟩
  · rintro ⟨h, hu⟩
    refine ⟨(r, fun i => y (.inr i)), ⟨rfl, hu⟩, ?_⟩
    ext (i | i)
    · exact congrFun (Set.mem_singleton_iff.mp h).symm i
    · rfl

theorem image_pair (i : Gap t) (s : Corner) (A : Finset (Fin 6)) :
    code t '' {x | (x.1 = i.castSucc ∨ x.1 = i.succ) ∧ x.2 ∈ box s A} =
      box (code t (i.castSucc, s)) (({i} : Finset (Gap t)).disjSum A) := by
  ext y
  rw [mem_box_disjSum, step_box]
  constructor
  · rintro ⟨⟨k, u⟩, ⟨h, hu⟩, rfl⟩
    refine ⟨?_, hu⟩
    change k = i.castSucc ∨ k = i.succ at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨h, hu⟩
    have he : ∃ k : Layer t, (k = i.castSucc ∨ k = i.succ) ∧
        (fun j => y (.inl j)) = step k := by
      rcases h with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩
    obtain ⟨k, hk, hky⟩ := he
    refine ⟨(k, fun j => y (.inr j)), ⟨hk, hu⟩, ?_⟩
    ext (j | j)
    · exact congrFun hky.symm j
    · rfl

end Cubical.ConeSeven.Frusta

end
end Papers.arxiv_2612_40165
