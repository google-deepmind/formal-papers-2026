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
   Registered source snapshot at caiusfolkerts/cubical_lower_bound,
   99eebcc7ea45b1bc2638160db1100941a4ff77a9.
-/

public import Papers.arxiv_2612_40165.Manifolds.SquareStars
public import Papers.arxiv_2612_40165.Manifolds.FacetCounts
public import Papers.arxiv_2612_40165.Manifolds.FaceCounts
public import Papers.arxiv_2612_40165.Rigidity.AbstractCardBound

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The edge inequality for connected facet covers with rigid links
-/

noncomputable section

namespace Cubical.PL.CubeComplex

open Cubical.Bipartite
attribute [local instance low] Classical.propDecidable

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (K : CubeComplex V)

theorem asymmetric_edge_bound_of_rigid_links {m : ℕ} (hK : K.ConnectedFacetCover m)
    (hfacet : Nonempty (K.Facet m))
    (hrigid : ∀ v, Cubical.Rigidity.GenericallyRigid (K.neighborGraph v)
      (EuclideanSpace ℝ (Fin m))) (hm : 3 ≤ m)
    (c : K.graph.Coloring Bool) :
    (m + 1) * Fintype.card (Black c) + Fintype.card (White c) ≤
      K.faceNumber 1 + 2 ^ m := by
  have hm1 : 1 ≤ m := by omega
  let C := K.facetCoverOfConnected hK hm1 c
  let D := K.starCoverOfConnected hK hm1 c
  have hpin : ∀ j : C.WhiteIncidence,
      Fintype.card (K.FacetPins j.val.1 j.val.2.val) = m := by
    intro j
    exact K.facetPins_card j.val.1 j.val.2.val j.property
  have hlink : ∀ j : C.WhiteIncidence,
      Cubical.Rigidity.GenericallyRigid (D.link j) (EuclideanSpace ℝ (Fin m)) := by
    intro j
    exact hrigid j.val.2.val
  have hwhite : ∀ F (b : {b : Black c // C.blackMem F b}),
      Function.Injective (fun e : C.EdgeAtBlack F b => white c e.val.val) := by
    intro F b
    exact K.facet_global_whiteEndpoint_injective_of_connected hK hm1 c F b
  have hdegree : ∀ F (b : {b : Black c // C.blackMem F b}),
      Nat.card (C.EdgeAtBlack F b) ≤ m + 1 := by
    intro F b
    have hcard := K.facet_black_degree_of_connected hK hm1 c F b
    have heq : Fintype.card (C.EdgeAtBlack F b) = m := by
      exact (Fintype.card_congr (Equiv.refl _)).trans hcard
    rw [Nat.card_eq_fintype_card, heq]
    exact Nat.le_succ _
  have hblack_count : ∀ F, Nat.card {b : Black c // C.blackMem F b} = 2 ^ (m - 1) := by
    intro F
    change Nat.card {b : Black c // b.val ∈ F.val.val} = _
    rw [Nat.card_eq_fintype_card]
    exact (K.facet_color_cards c F hm1).1
  have hwhite_count : ∀ F, Nat.card {w : White c // C.whiteMem F w} = 2 ^ (m - 1) := by
    intro F
    change Nat.card {w : White c // w.val ∈ F.val.val} = _
    rw [Nat.card_eq_fintype_card]
    exact (K.facet_color_cards c F hm1).2
  have hedge_count : ∀ F, Nat.card {e : Edge c // C.edgeMem F e} = m * 2 ^ (m - 1) := by
    intro F
    rw [Nat.card_eq_fintype_card]
    exact K.facet_edges_card_of_connected hK hm1 c F
  obtain ⟨F⟩ := hfacet
  have h := D.asymmetric_edge_bound_intrinsic m (by omega) hpin hlink hwhite hdegree
    hblack_count hwhite_count hedge_count F
  rwa [K.card_edges c] at h
theorem strengthened_edge_bound_of_rigid_links (d : ℕ) (hd : 4 ≤ d)
    (hK : K.ConnectedFacetCover (d - 1)) (hfacet : Nonempty (K.Facet (d - 1)))
    (hrigid : ∀ v, Cubical.Rigidity.GenericallyRigid (K.neighborGraph v)
      (EuclideanSpace ℝ (Fin (d - 1)))) (c : K.graph.Coloring Bool) :
    ((d : ℝ) + 1) / 2 * K.faceNumber 0 - 2 ^ (d - 1) +
      ((d : ℝ) - 1) / 2 *
        |(Fintype.card (Black c) : ℝ) - Fintype.card (White c)| ≤ K.faceNumber 1 := by
  have hd' : d - 1 + 1 = d := by omega
  have hbN := K.asymmetric_edge_bound_of_rigid_links hK hfacet hrigid (by omega) c
  have hwN := K.asymmetric_edge_bound_of_rigid_links hK hfacet hrigid (by omega) (swapColoring c)
  rw [hd'] at hbN hwN
  rw [Fintype.card_congr (swappedBlackEquiv c),
    Fintype.card_congr (swappedWhiteEquiv c)] at hwN
  have hb : (d : ℝ) * Fintype.card (Black c) + Fintype.card (White c) ≤
      (K.faceNumber 1 : ℝ) + 2 ^ (d - 1) := by exact_mod_cast hbN
  have hw : (Fintype.card (Black c) : ℝ) + (d : ℝ) * Fintype.card (White c) ≤
      (K.faceNumber 1 : ℝ) + 2 ^ (d - 1) := by
    exact_mod_cast (by simpa only [Nat.add_comm] using hwN :
      Fintype.card (Black c) + d * Fintype.card (White c) ≤
        K.faceNumber 1 + 2 ^ (d - 1))
  have hsum : (Fintype.card (Black c) : ℝ) + Fintype.card (White c) = K.faceNumber 0 := by
    rw [K.faceNumber_zero]
    exact_mod_cast Cubical.Bipartite.card_vertices c
  have h := Cubical.Counting.strengthened_of_asymmetric (d : ℝ)
    (Fintype.card (Black c)) (Fintype.card (White c)) (K.faceNumber 1)
    (2 ^ (d - 1)) (by exact_mod_cast (by omega : 1 ≤ d)) hb hw
  rwa [hsum] at h
end Cubical.PL.CubeComplex

end
end Papers.arxiv_2612_40165
