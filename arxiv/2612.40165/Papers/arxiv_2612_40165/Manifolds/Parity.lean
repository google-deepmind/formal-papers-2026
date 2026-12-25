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

public import Papers.arxiv_2612_40165.Manifolds.ColourCoverConnected
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Mod-two parity on a finite cubical complex

The observation in §2 only needs vanishing first cohomology. On the
order complex assign to an inclusion of cells the difference between
their local vertex parities. The difference is independent of the chosen
vertex and is additive along chains. A potential then makes the local
colourings agree. Over the field of two elements the finite chain and
cochain complexes have the same Betti numbers.
-/

namespace Cubical.PL.CubeComplex

open OrderCohomology

variable {V : Type*} [Fintype V] [DecidableEq V] (K : CubeComplex V)

/-- The Babson–Chan parity observation in §2. Exactness in degree one is
required only on the ordinary cochains of the order complex of nonempty
cells. No connectedness or manifold hypothesis is needed. -/
theorem bipartite_of_exact_one
    (hex : LinearMap.ker (coboundary (ZMod 2) K.Cell 1) ≤
      LinearMap.range (coboundary (ZMod 2) K.Cell 0)) :
    Nonempty (K.graph.Coloring Bool) := by
  classical
  let a (F : K.Cell) := K.cellVertex F (fun _ => false)
  let e (F G : K.Cell) : ZMod 2 :=
    if h : F ≤ G then K.localParity F (a F) +
      K.localParity G (K.includeVertex F G h (a F)) else 0
  have he (F G : K.Cell) (h : F ≤ G) (v : F.val) :
      e F G = K.localParity F v + K.localParity G (K.includeVertex F G h v) := by
    unfold e
    rw [dite_eq_left h]
    exact K.localParity_difference_constant F G h (a F) v
  have hr (F : K.Cell) : e F F = 0 := by
    rw [he F F le_rfl (a F)]
    exact CharTwo.add_self_eq_zero _
  have ht (F G H : K.Cell) (h : F < G) (k : G < H) : e F G + e G H = e F H := by
    rw [he F G h.le (a F), he G H k.le (K.includeVertex F G h.le (a F)),
      he F H (h.le.trans k.le) (a F), add_assoc, ← add_assoc (K.localParity G _),
      CharTwo.add_self_eq_zero, zero_add]
    rfl
  obtain ⟨f, hf⟩ := exactOneModTwo hex e hr ht
  let S (v : V) : K.Cell := ⟨{v}, K.singleton_mem v⟩
  let c (v : V) := f (S v) + K.localParity (S v) ⟨v, Finset.mem_singleton_self v⟩
  have hc (v : V) (F : K.Cell) (hv : v ∈ F.val) :
      c v = f F + K.localParity F ⟨v, hv⟩ := by
    have h : S v ≤ F := Finset.singleton_subset_iff.mpr hv
    have hp := hf _ _ h
    rw [he _ _ h ⟨v, Finset.mem_singleton_self v⟩] at hp
    change K.localParity (S v) _ + K.localParity F ⟨v, hv⟩ = _ at hp
    unfold c
    linear_combination (norm := ring_nf) hp
    simp [show (2 : ZMod 2) = 0 by decide]
  refine ⟨SimpleGraph.Coloring.mk (fun v => ColourCover.asBool (c v)) ?_⟩
  intro v w h hsame
  let F : K.Cell := ⟨{v, w}, h.2.1⟩
  have hv : v ∈ F.val := by simp [F]
  have hw : w ∈ F.val := by simp [F]
  have heq : c v = c w := ColourCover.asBool.injective hsame
  rw [hc _ _ hv, hc _ _ hw, add_right_inj] at heq
  have hsum := K.localParity_adj F ⟨v, hv⟩ ⟨w, hw⟩ h
  rw [heq, CharTwo.add_self_eq_zero] at hsum
  exact zero_ne_one hsum

/-- The homological formulation on the barycentric subdivision. Chains
are dual to cochains, so the two boundary maps are the transposes of the
degree-zero and degree-one coboundaries. -/
theorem bipartite_of_vanishing_first_homology
    (h : LinearMap.ker (coboundary (ZMod 2) K.Cell 0).dualMap ≤
      LinearMap.range (coboundary (ZMod 2) K.Cell 1).dualMap) :
    Nonempty (K.graph.Coloring Bool) := by
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    Subspace.dualAnnihilator_le_dualAnnihilator_iff] at h
  exact K.bipartite_of_exact_one h

end Cubical.PL.CubeComplex

end Papers.arxiv_2612_40165
