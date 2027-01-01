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

public import Papers.arxiv_2612_40165.Equality.Neighborhood

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Two neighbourhoods of a square in dimension four

Each of two white vertices in a cubical facet sees three of its four
black vertices. Their neighbourhoods meet. For distinct white vertices,
the cap of two common neighbours also forces the union to be the whole
black side of the facet.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Four

open Bipartite

variable {V F : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : G.Coloring Bool} {d : ℕ} {p : White c → Fin d → ℝ}
    (C : FacetCover (black c) (white c) F)
    {f : F} {w x : White c}

theorem intersection_nonempty (hcard : Fintype.card {b : Black c // C.blackMem f b} = 4)
    (hw : (sector C f w).card = 3) (hx : (sector C f x).card = 3) :
    x.val ∈ second G w.val := by
  have ht := card_le_univ (sector C f w ∪ sector C f x)
  have he := card_union_add_card_inter (sector C f w) (sector C f x)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (sector C f w ∩ sector C f x).card by omega)
  rw [mem_second]
  exact common_pos G ((mem_sector _ _ _ a).mp (mem_inter.mp ha).1)
    ((mem_sector _ _ _ a).mp (mem_inter.mp ha).2)

theorem union_all (hcard : Fintype.card {b : Black c // C.blackMem f b} = 4)
    (hw : (sector C f w).card = 3) (hx : (sector C f x).card = 3)
    (hle : common G w.val x.val ≤ 2) :
    sector C f w ∪ sector C f x = univ := by
  have he := card_union_add_card_inter (sector C f w) (sector C f x)
  have hcap : (sector C f w ∩ sector C f x).card ≤ 2 := by
    apply le_trans _ hle
    apply card_le_card_of_injOn (fun a => a.val.val)
    · intro a ha
      exact mem_filter.mpr ⟨(G.mem_neighborFinset w.val _).mpr
        ((mem_sector _ _ _ a).mp (mem_inter.mp ha).1),
        (mem_sector _ _ _ a).mp (mem_inter.mp ha).2⟩
    · exact fun _ _ _ _ h => Subtype.ext (Subtype.ext h)
  have ht := card_le_univ (sector C f w ∪ sector C f x)
  apply eq_univ_of_card
  omega

theorem vanishes_of_two_stars (hsharp : SharpSystem C d p)
    (hcard : Fintype.card {b : Black c // C.blackMem f b} = 4)
    (hw : (sector C f w).card = 3) (hx : (sector C f x).card = 3)
    (hle : common G w.val x.val ≤ 2)
    (m : Solutions c p) (hmw : ZeroOn c p m (G.neighborFinset w.val))
    (hmx : ZeroOn c p m (G.neighborFinset x.val)) : m = 0 := by
  apply solution_zero_of_black C hsharp.localPropagation m f
  intro b hb
  have h : (⟨b, hb⟩ : {b : Black c // C.blackMem f b}) ∈ sector C f w ∪ sector C f x := by
    rw [union_all C hcard hw hx hle]
    exact mem_univ _
  rcases mem_union.mp h with hw' | hx'
  · exact hmw b ((G.mem_neighborFinset w.val _).mpr ((mem_sector _ _ _ _).mp hw'))
  · exact hmx b ((G.mem_neighborFinset x.val _).mpr ((mem_sector _ _ _ _).mp hx'))

/-- With colours reversed the second neighbourhood contains all vector
coordinates of a facet, so projection onto it is injective. -/
theorem reversed_projection (hd : d = 4) (hsharp : SharpSystem C d p)
    (w : V) (hall : ∀ a ∈ second G w, c a = false)
    (hfacet : ∀ b, C.blackMem f b → b.val ∈ second G w) :
    8 + ∑ q, (inward G w q - 1) ≤ 4 * (second G w).card := by
  have hp := projection_inequality c p hsharp.surjective (second G w) hall
  have he := dimOn_eq_of_determines c p (second G w) (fun m hm =>
    solution_zero_of_black C hsharp.localPropagation m f (fun a ha => hm a (hfacet a ha)))
  rw [he, hsharp.rank, hd] at hp
  exact hp

end Cubical.Four

end
end Papers.arxiv_2612_40165
