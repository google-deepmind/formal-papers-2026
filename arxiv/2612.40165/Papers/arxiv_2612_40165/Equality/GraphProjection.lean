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

public import Papers.arxiv_2612_40165.Equality.Multiplicities
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Projection on a set of vertices in a properly two-coloured graph

Summing over the whole graph is useful when reversing the colouring.
Vertices on the vector side have no scalar contribution.
-/

open Module
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Bipartite

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  (c : G.Coloring Bool) {d : ℕ} (p : White c → Fin d → ℝ)

/-- Vertices of a set on the vector side. -/
def vectorSet (s : Finset V) : Finset (Black c) := Finset.univ.filter fun a => a.val ∈ s

@[simp] theorem mem_vectorSet (s : Finset V) (a : Black c) :
    a ∈ vectorSet c s ↔ a.val ∈ s := by simp [vectorSet]

theorem card_vectorSet (s : Finset V) (hs : ∀ a ∈ s, c a = false) :
    (vectorSet c s).card = s.card := by
  let e : ↥(vectorSet c s) ≃ ↥s :=
    { toFun := fun a => ⟨a.val.val, (mem_vectorSet _ _ _).mp a.property⟩
      invFun := fun a => ⟨⟨a.val, hs a.val a.property⟩, (mem_vectorSet _ _ _).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- Number of neighbours of `z` in the selected set. -/
def incidences (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (z : V) : ℕ :=
  (s.filter (G.Adj z)).card

variable [DecidableRel G.Adj]

theorem multiplicity_eq_incidences (s : Finset V) (z : White c) :
    Projection.multiplicity (black c) (white c) (vectorSet c s) z =
      incidences G s z.val := by
  let e : {e : Projection.Rows (black c) (vectorSet c s) // white c e.val = z} ≃
      ↥(s.filter (G.Adj z.val)) :=
    { toFun := fun e => ⟨(black c e.val.val).val, Finset.mem_filter.mpr
        ⟨(mem_vectorSet _ _ _).mp e.val.property, by
          exact (congrArg (fun y : White c => G.Adj y.val (black c e.val.val).val)
            e.property).mp e.val.val.property.symm⟩⟩
      invFun := fun a =>
        let h := Finset.mem_filter.mp a.property
        let b : Black c := ⟨a.val, color_black_of_adj_white c z h.2⟩
        ⟨⟨⟨(b, z), h.2.symm⟩, (mem_vectorSet _ _ b).mpr h.1⟩, rfl⟩
      left_inv := by
        intro a
        exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl a.property.symm)))
      right_inv := fun _ => rfl }
  rw [Projection.multiplicity_eq_natCard, Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- Projection dimension using the original vertex labels. -/
def dimOn (s : Finset V) : ℕ :=
  Projection.dim (black c) (white c) p (vectorSet c s)

theorem projection_inequality
    (hsurj : Function.Surjective (bipartiteSystem d (black c) (white c) p))
    (s : Finset V) (hs : ∀ a ∈ s, c a = false) :
    dimOn c p s + ∑ z, (incidences G s z - 1) ≤ d * s.card := by
  have h := Projection.projection_inequality hsurj (vectorSet c s)
  rw [card_vectorSet c s hs] at h
  have hr : ∑ z, (incidences G s z - 1) =
      ∑ z : White c, (incidences G s z.val - 1) := by
    let T := Finset.univ.filter (fun z => c z = true)
    have hT (z : V) : z ∈ T ↔ c z = true := by simp [T]
    rw [← Finset.sum_subtype T hT (fun z => incidences G s z - 1)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have hz' : c z ≠ true := fun h => hz ((hT z).mpr h)
    have hempty : s.filter (G.Adj z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha', hza⟩ := Finset.mem_filter.mp ha
      exact hz' (color_white_of_adj_black c ⟨a, hs a ha'⟩ hza.symm)
    simp [incidences, hempty]
  simp_rw [multiplicity_eq_incidences] at h
  rw [hr]
  exact h

end Cubical.Bipartite

end
end Papers.arxiv_2612_40165
