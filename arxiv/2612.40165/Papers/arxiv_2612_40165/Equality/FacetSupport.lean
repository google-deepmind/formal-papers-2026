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

public import Papers.arxiv_2612_40165.Equality.SquareCounting
public import Papers.arxiv_2612_40165.Equality.Multiplicities
public import Papers.arxiv_2612_40165.Cube.Labels

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Projection on the neighbours in one facet

In a cube two distinct vertices have at most two common neighbours.
We apply this to the scalar multiplicities inside one facet, where
independence of the row vectors gives the exact projected dimension.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Cube

variable {k : ℕ}

theorem flip_of_adj_of_ne {x z : Vertex k} (h : (graph k).Adj x z)
    {i : Fin k} (hi : z i ≠ x i) : z = flip x i := by
  obtain ⟨j, rfl⟩ := h
  have he : i = j := by
    by_contra hn
    exact hi (flip_other x j i hn)
  rw [he]

/-- At a coordinate separating two vertices, any common neighbour
must be the flip at this coordinate of one of them. -/
theorem common_neighbors_le_two {I : Type*} [Fintype I] {x y : Vertex k} (h : x ≠ y)
    (f : I → Vertex k) (hinj : Function.Injective f)
    (hx : ∀ a, (graph k).Adj x (f a)) (hy : ∀ a, (graph k).Adj y (f a)) :
    Fintype.card I ≤ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hsub : univ.image f ⊆ {flip x i, flip y i} := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz
    by_cases ha : f a i = x i
    · exact mem_insert_of_mem (mem_singleton.mpr (flip_of_adj_of_ne (hy a)
        (fun he => hi (ha.symm.trans he))))
    · exact mem_insert.mpr (Or.inl (flip_of_adj_of_ne (hx a) ha))
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ] at hcard
  exact hcard.trans card_le_two

end Cubical.Cube

namespace Cubical.Projection

variable {B W E : Type*} {d : ℕ}
    [Finite B] [Finite W] [Fintype E]
    {b : E → B} {w : E → W} {p : W → Fin d → ℝ}

/-- The exact dimension formula and the cube estimate give a lower
bound with the same constant as the simplicial edge theorem. -/
theorem facet_lower (hd : 2 ≤ d) (s : Finset B) (hcard : s.card = d - 1)
    (z : W) (hdeg : ∀ a ∈ s, Nat.card {e : E // b e = a} = d - 1)
    (hind : ∀ a, LinearIndependent ℝ (fun e : {e : E // b e = a} => p (w e.val)))
    (hcenter : multiplicity b w s z = d - 1)
    (hother : ∀ y ≠ z, multiplicity b w s y ≤ 2) :
    1 + d.choose 2 ≤ dim b w p s := by
  let : Fintype W := Fintype.ofFinite W
  have hr := card_rows_of_degree (b := b) s (d - 1) (fun a ha =>
    Nat.card_eq_fintype_card.symm.trans (hdeg a ha))
  rw [hcard] at hr
  have hs := Counting.facet_support (by omega : 1 ≤ d - 1) z
    (multiplicity b w s) hcenter hother
    ((sum_multiplicity s).trans hr) ((sum_excess s).trans hr)
  have he := exact_of_independent hind s
  rw [hcard, hr] at he
  have hmul : d * (d - 1) = (d - 1) * (d - 1) + (d - 1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hc := Nat.choose_succ_succ (d - 1) 1
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), Nat.choose_one_right] at hc
  change d.choose 2 = (d - 1) + (d - 1).choose 2 at hc
  omega

end Cubical.Projection

end
end Papers.arxiv_2612_40165
