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

public import Papers.arxiv_2612_40165.Manifolds.ManifoldLinksBounds
public import Papers.arxiv_2612_40165.Manifolds.ColourCoverConnected
public import Papers.arxiv_2612_40165.FaceBounds.IncidenceReduction

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Theorem 5.2. Face numbers of closed cubical homology manifolds

All formulas are cross-multiplied in the natural numbers. The improvement
is on the left, so the effective constant is the difference `base - gain`
in the integers. In particular no truncated subtraction occurs there.
-/

noncomputable section

namespace Cubical.PL.CubeComplex

open Cubical.PL.OrderCohomology Cubical.Bipartite

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (K : CubeComplex V)

/-- Both displayed face inequalities, including the separate formula for
facets. The two parameters keep the signs unambiguous over ℕ. -/
def FaceBounds (d base gain : ℕ) : Prop :=
  (∀ i : ℕ, 1 ≤ i → i ≤ d - 2 →
    (d.choose i + (d - 1).choose (i - 1)) * K.faceNumber 0 +
      (d - 1).choose (i - 1) * gain ≤
    2 ^ i * K.faceNumber i + (d - 1).choose (i - 1) * base) ∧
  2 * (d - 1) * K.faceNumber 0 + (d - 2) * gain ≤
    2 ^ (d - 1) * K.faceNumber (d - 1) + (d - 2) * base

/-- Absolute colour-class difference. -/
def imbalance (c : K.graph.Coloring Bool) : ℕ :=
  Nat.dist (Fintype.card (Black c)) (Fintype.card (White c))

variable {K} {d : ℕ}

theorem FaceBounds.weaken {b b' g : ℕ} (h : K.FaceBounds d b g) (hb : b ≤ b') :
    K.FaceBounds d b' 0 := by
  constructor
  · intro i hi hi'
    rw [Nat.mul_zero, Nat.add_zero]
    exact (Nat.le_add_right _ _).trans ((h.1 i hi hi').trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _))
  · rw [Nat.mul_zero, Nat.add_zero]
    exact (Nat.le_add_right _ _).trans (h.2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _))

/-- The asymmetric count and the same count with the colours exchanged
give the integer form of the registered strengthened edge bound. -/
theorem NormalIncidence.edge_bound_nat (hK : K.NormalIncidence (d - 1))
    (hd : 4 ≤ d) (c : K.graph.Coloring Bool) :
    (d + 1) * K.faceNumber 0 + (d - 1) * K.imbalance c ≤ 2 * K.faceNumber 1 + 2 ^ d := by
  obtain ⟨R⟩ := hK.connected.nonempty
  obtain ⟨F, _⟩ := hK.pure R
  have count := K.asymmetric_edge_bound_of_rigid_links hK.connectedFacetCover ⟨F⟩
    (fun v => hK.linkRigid v (by omega)) (by omega)
  have hd' : d - 1 + 1 = d := by omega
  have hb := count c
  have hw := count (swapColoring c)
  rw [hd'] at hb hw
  rw [Fintype.card_congr (swappedBlackEquiv c),
    Fintype.card_congr (swappedWhiteEquiv c)] at hw
  rw [Nat.add_comm] at hw
  have h := Cubical.Counting.strengthened_nat d (Fintype.card (Black c))
    (Fintype.card (White c)) (K.faceNumber 1) (2 ^ (d - 1)) (by omega) hb hw
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← hd', pow_succ]
    exact Nat.mul_comm _ _
  rw [Cubical.Bipartite.card_vertices, ← K.faceNumber_zero, ← hpow] at h
  exact h

theorem NormalIncidence.bipartite_face_bounds (hK : K.NormalIncidence (d - 1))
    (hd : 4 ≤ d) (c : K.graph.Coloring Bool) :
    K.FaceBounds d (2 ^ d) ((d - 1) * K.imbalance c) := by
  have hedge := hK.edge_bound_nat hd c
  rw [K.faceNumber_zero] at hedge
  constructor
  · intro i hi hi'
    have h := Cubical.MPW.face_bound_of_simplicial_links hd hi hi'
      (K.linkFacets (d - 1)) hK.linkFacets_nonempty (K.linkFacets_pure (d - 1))
      hK.linkFacets_hasCircuitLinks hK.sum_link_vertices (hK.sum_link_faces i) hedge
    simpa only [K.faceNumber_zero, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  · have h := Cubical.MPW.facet_bound_of_simplicial_links hd
      (K.linkFacets (d - 1)) hK.linkFacets_nonempty (K.linkFacets_pure (d - 1))
      hK.linkFacets_hasCircuitLinks hK.linkFacets_ridgeDegreeTwo
      hK.sum_link_vertices hK.sum_link_facets hedge
    simpa only [K.faceNumber_zero, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

variable {k : Type*} [Field k]

/-- Theorem 5.2, bipartite graph. The effective constant is
`2^d − (d−1) |#B − #W|` for each proper two-colouring. -/
theorem IsClosedHomologyManifold.bipartite_face_bounds
    (h : K.IsClosedHomologyManifold k (d - 1)) (hc : (comparableGraph K.Cell).Connected)
    (hd : 4 ≤ d) (c : K.graph.Coloring Bool) :
    K.FaceBounds d (2 ^ d) ((d - 1) * K.imbalance c) :=
  (h.normalIncidence hc).bipartite_face_bounds hd c

/-- Theorem 5.2, non-bipartite graph. Every face has two lifts and the
cover is connected, so the single correction term is halved. -/
theorem IsClosedHomologyManifold.nonbipartite_face_bounds
    (h : K.IsClosedHomologyManifold k (d - 1)) (hc : (comparableGraph K.Cell).Connected)
    (hd : 4 ≤ d) (hn : ¬ Nonempty (K.graph.Coloring Bool)) :
    K.FaceBounds d (2 ^ (d - 1)) 0 := by
  have hc' := ColourCover.connected K hc hn
  have bound := (h.colourCover.bipartite_face_bounds hc' hd (ColourCover.coloring K)).weaken le_rfl
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
    exact Nat.mul_comm _ _
  constructor
  · intro i hi hi'
    have hh := bound.1 i hi hi'
    rw [ColourCover.faceNumber, ColourCover.faceNumber, hpow] at hh
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    simpa only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hh
  · have hh := bound.2
    rw [ColourCover.faceNumber, ColourCover.faceNumber, hpow] at hh
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    simpa only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hh

/-- Theorem 5.2 without any restriction on the graph. -/
theorem IsClosedHomologyManifold.face_bounds
    (h : K.IsClosedHomologyManifold k (d - 1)) (hc : (comparableGraph K.Cell).Connected)
    (hd : 4 ≤ d) : K.FaceBounds d (2 ^ d) 0 := by
  by_cases hb : Nonempty (K.graph.Coloring Bool)
  · obtain ⟨c⟩ := hb
    exact (h.bipartite_face_bounds hc hd c).weaken le_rfl
  · exact (h.nonbipartite_face_bounds hc hd hb).weaken
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

end Cubical.PL.CubeComplex

end

end Papers.arxiv_2612_40165
