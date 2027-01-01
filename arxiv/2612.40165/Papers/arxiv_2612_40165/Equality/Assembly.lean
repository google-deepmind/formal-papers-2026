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

public import Papers.arxiv_2612_40165.Equality.Glue

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Injectivity of a glued boundary

Two labels that agree on a coordinate lie in one induced side.
If opposite labels coincided, an edge leaving one of them would join
two vertices differing on at least two coordinates of another side.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical

variable {V I : Type*} [DecidableEq I] {G : SimpleGraph V}

/-- Compatibility of a single vertex labelling with both families of cube sides. -/
structure Assembly (L U : (i : I) → Tile G i) (x : Finset I → V) : Prop where
  /-- If the bit is absent, use the lower side. -/
  lower : ∀ s i, i ∉ s → x s = (L i).map s
  /-- If the bit is present, use the upper side. -/
  upper : ∀ s i, i ∈ s → x s = (U i).map s

namespace Assembly

variable {L U : (i : I) → Tile G i} {x : Finset I → V} (h : Assembly L U x)
include h

theorem same_side {s t : Finset I} {i : I} (hi : i ∈ s ↔ i ∈ t) (he : x s = x t) :
    s = t := by
  ext j
  by_cases hj : j = i
  · exact hj.symm ▸ hi
  by_cases hs : i ∈ s
  · rw [h.upper s i hs, h.upper t i (hi.mp hs)] at he
    exact (U i).same he j hj
  · rw [h.lower s i hs, h.lower t i (mt hi.mpr hs)] at he
    exact (L i).same he j hj

variable [Fintype I]

theorem adjacent (hk : 3 ≤ Fintype.card I) (s : Finset I) (i : I) (hi : i ∉ s) :
    G.Adj (x s) (x (insert i s)) := by
  obtain ⟨j, hji, _⟩ := third hk i i
  by_cases hj : j ∈ s
  · rw [h.upper s j hj, h.upper _ j (mem_insert_of_mem hj)]
    exact (U j).adjacent s i hji.symm hi
  · rw [h.lower s j hj, h.lower _ j (by simp [hji, hj])]
    exact (L j).adjacent s i hji.symm hi

theorem separated (hk : 3 ≤ Fintype.card I) (s t : Finset I) (he : x s = x t)
    (i : I) (hi : i ∈ t) : s = t := by
  by_cases hs : i ∈ s
  · exact h.same_side (i := i) (iff_of_true hs hi) he
  have ha := h.adjacent hk s i hs
  rw [he, h.upper t i hi, h.upper _ i (mem_insert_self _ _)] at ha
  obtain ⟨j, hj⟩ := (U i).detects _ _ ha
  obtain ⟨l, hli, hlj⟩ := third hk i j
  have hl := hj l hli hlj
  rw [Finset.mem_insert, or_iff_right hli] at hl
  exact h.same_side hl.symm he

theorem injective (hk : 3 ≤ Fintype.card I) : Function.Injective x := by
  intro s t he
  rcases t.eq_empty_or_nonempty with ht | ⟨i, hi⟩
  · rcases s.eq_empty_or_nonempty with hs | ⟨i, hi⟩
    · exact hs.trans ht.symm
    · exact (h.separated hk t s he.symm i hi).symm
  · exact h.separated hk s t he i hi

end Assembly
end Cubical

end
end Papers.arxiv_2612_40165
