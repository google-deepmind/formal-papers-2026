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

public import Papers.arxiv_2612_40165.ConeSeven.ElementaryData

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The two elementary five-polytopes on page 7

Use signs on six coordinates, with the point of projection selecting
five or all six of the positive sides. For fixed free-coordinate set
`A`, exactly two patterns on its complement are excluded. This gives
the same number of faces for the two choices of visible sides.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.ConeSeven.ElementaryFive

open ElementaryData

/-- The visible facets defining the four-elementary example. -/
def four : Data 5 where
  visible := univ.erase 5
  zero_mem := by decide
  size := by decide

/-- The visible facets defining the five-elementary example. -/
def five : Data 5 where
  visible := univ
  zero_mem := by decide
  size := by decide

variable (D : Data 5) (A : Finset (Index 5))

/-- The nonzero excluded pattern. If a hidden coordinate is fixed,
that coordinate alone distinguishes it from the zero pattern. -/
def excluded (i : Index 5) : Bool :=
  if ∃ j ∉ A, j ∉ D.visible then decide (i ∉ D.visible) else true

theorem excluded_nonzero (hA : A.card < 6) : ∃ i ∉ A, excluded D A i = true := by
  by_cases h : ∃ j ∉ A, j ∉ D.visible
  · obtain ⟨j, hj, hj'⟩ := h
    exact ⟨j, hj, by simp [excluded, show ∃ j ∉ A, j ∉ D.visible from ⟨j, hj, hj'⟩, hj']⟩
  have ha : A.card < (univ : Finset (Index 5)).card := by simpa [Index] using hA
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card ha
  exact ⟨i, hi, by simp [excluded, h]⟩

theorem failed_iff (hd : 5 ≤ D.visible.card) (s : Word 5) :
    ¬ Fixed D.visible s A ↔ ∃ b : Bool, ∀ i ∉ A, s i = (b && excluded D A i) := by
  have unique {i j : Index 5} (hi : i ∉ D.visible) (hj : j ∉ D.visible) : i = j := by
    have hc : D.visibleᶜ.card ≤ 1 := by rw [card_compl, Fintype.card_fin]; omega
    exact card_le_one.mp hc i (Finset.mem_compl.mpr hi) j (Finset.mem_compl.mpr hj)
  constructor
  · intro hn
    by_cases h : ∃ i ∈ D.visible, i ∉ A ∧ s i = true
    · have h' (i : Index 5) (hi : i ∉ A) : i ∈ D.visible ∧ s i = true := by
        by_contra! hbad
        refine hn ⟨h, i, hi, ?_⟩
        by_cases hit : i ∈ D.visible
        · exact Or.inr (by simpa using hbad hit)
        · exact Or.inl hit
      have hh : ¬∃ j ∉ A, j ∉ D.visible := fun ⟨j, hj, hu⟩ => hu (h' j hj).1
      exact ⟨true, fun i hi => by simp [excluded, hh, (h' i hi).2]⟩
    have hz (i : Index 5) (hi : i ∉ A) (hv : i ∈ D.visible) : s i = false := by
      cases he : s i
      · rfl
      · exact (h ⟨i, hv, hi, he⟩).elim
    by_cases hh : ∃ j ∉ A, j ∉ D.visible
    · obtain ⟨j, hj, hv⟩ := hh
      have hh' : ∃ j ∉ A, j ∉ D.visible := ⟨j, hj, hv⟩
      refine ⟨s j, fun i hi => ?_⟩
      by_cases hit : i ∈ D.visible
      · simp [excluded, hh', hit, hz i hi hit]
      · rw [unique hit hv]
        simp [excluded, hh', hv]
    · refine ⟨false, fun i hi => ?_⟩
      have hv : i ∈ D.visible := by_contra fun hn => hh ⟨i, hi, hn⟩
      simp [hz i hi hv]
  · rintro ⟨b, hb⟩ ⟨⟨i, hv, hi, hsi⟩, j, hj, hj'⟩
    cases b
    · simp [hb i hi] at hsi
    by_cases hh : ∃ j ∉ A, j ∉ D.visible
    · simp [hb i hi, excluded, hh, hv] at hsi
    · rcases hj' with hj' | hj'
      · exact hh ⟨j, hj, hj'⟩
      · simp [hb j hj, excluded, hh] at hj'

theorem failed_card (hd : 5 ≤ D.visible.card) (hA : A.card < 6) :
    Fintype.card {s : Word 5 // ¬Fixed D.visible s A} = 2 * 2 ^ A.card := by
  let f (z : Bool × (↥A → Bool)) : {s : Word 5 // ¬Fixed D.visible s A} :=
    ⟨fun i => if hi : i ∈ A then z.2 ⟨i, hi⟩ else z.1 && excluded D A i,
      (failed_iff D A hd _).mpr ⟨z.1, fun i hi => by simp [hi]⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨b, x⟩ ⟨c, y⟩ he
      have h (i : Index 5) := congrFun (congrArg Subtype.val he) i
      apply Prod.ext
      · obtain ⟨i, hi, hv⟩ := excluded_nonzero D A hA
        simpa [f, hi, hv] using h i
      · funext i
        simpa [f, i.property] using h i.val
    · rintro ⟨s, hs⟩
      obtain ⟨b, hb⟩ := (failed_iff D A hd s).mp hs
      refine ⟨(b, fun i => s i.val), Subtype.ext ?_⟩
      funext i
      by_cases hi : i ∈ A
      · simp [f, hi]
      · simp [f, hi, hb i hi]
  rw [← Fintype.card_congr (Equiv.ofBijective f hbij)]
  simp

end Cubical.ConeSeven.ElementaryFive

end
end Papers.arxiv_2612_40165
