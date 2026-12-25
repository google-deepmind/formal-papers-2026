module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Obligatory Triple Systems: An Alternative Proof and Lean Verification",
Hexagon 2611.00563v1 (2026), https://hexagonmath.org/2611.00563v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos593-formalization/tree/f4b4f91128d1ba8d65daf3f92fc3a03e5355cad5
Shared proof architecture credited to Eric Li (arXiv:2606.24882).
-/

public import Mathlib.Data.Set.Card.Arithmetic
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberSupportIndex

/-!
# Finite cardinality decomposition of sequence-lift base fibres

For a finite selected family of sequence-lift edges, the canonical base fibres
give an exact finite partition indexed by its active base nodes.  For an
embedded finite source, that partition can equivalently be expressed by the
subtypes of source-edge indices at each active base node.

These are finite selected-edge identities only.  In particular, this module
does not assert a global decomposition of base-letter images or of a trace.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v w

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- A finite selected family has cardinality equal to the sum of the
cardinalities of its nonempty canonical base fibres. -/
theorem ncard_eq_sum_baseFiber_activeBaseNodeIndex
    {S : Set (Edge G)} (hS : S.Finite) :
    S.ncard =
      (@Finset.univ (activeBaseNodeIndex S) (activeBaseNodeIndexFintype hS)).sum
        (fun q => (baseFiber S q.val).ncard) := by
  classical
  let : Fintype (activeBaseNodeIndex S) := activeBaseNodeIndexFintype hS
  have hsum := Set.ncard_iUnion_of_finite
    (s := fun q : activeBaseNodeIndex S => baseFiber S q.val)
    (fun q => hS.subset (baseFiber_subset S q.val))
    (fun q r hqr =>
      (pairwiseDisjoint_baseFiber_activeBaseNodeIndex S) (by simp) (by simp) hqr)
  simpa only [iUnion_baseFiber_activeBaseNodeIndex, finsum_eq_sum_of_fintype] using hsum

/-- An embedded source-edge index is exactly a pair of an active base-node
index and a source-edge index in its corresponding canonical base fibre. -/
noncomputable def edgeIndexEquivSigmaBaseFiberIndex
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    (f : F.Embedding (system G)) :
    Equiv (Sigma (fun q : activeBaseNodeIndex f.edgeImage => baseFiberIndex f q.val)) E where
  toFun := fun x => x.2.val
  invFun := fun i => Sigma.mk (baseNodeIndexMap f i) (Subtype.mk i rfl)
  left_inv := by
    intro x
    cases x with
    | mk q i =>
      cases i with
      | mk i hi =>
        have hq : baseNodeIndexMap f i = q := Subtype.ext hi
        subst q
        rfl
  right_inv := by
    intro i
    rfl

/-- The finite edge image of an embedded source has cardinality equal to the
sum of the exact source-edge index subtypes in its active canonical base
fibres. -/
theorem edgeImage_ncard_eq_sum_baseFiberIndex
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    [Fintype E] (f : F.Embedding (system G)) :
    f.edgeImage.ncard =
      (@Finset.univ (activeBaseNodeIndex f.edgeImage)
        (activeBaseNodeIndexFintype (Set.finite_range f.edge))).sum
        (fun q =>
          @Fintype.card (baseFiberIndex f q.val) (baseFiberIndexFintype f q.val)) := by
  calc
    f.edgeImage.ncard =
        (@Finset.univ (activeBaseNodeIndex f.edgeImage)
          (activeBaseNodeIndexFintype (Set.finite_range f.edge))).sum
          (fun q => (baseFiber f.edgeImage q.val).ncard) :=
      ncard_eq_sum_baseFiber_activeBaseNodeIndex (Set.finite_range f.edge)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      exact baseFiber_edgeImage_ncard_eq_baseFiberIndex_card f q.val

/-- The number of source edges equals the sum of the exact source-edge index
subtypes in its active canonical base fibres. -/
theorem edge_card_eq_sum_baseFiberIndex_card
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    [Fintype E] (f : F.Embedding (system G)) :
    Fintype.card E =
      Finset.sum
        (@Finset.univ (activeBaseNodeIndex f.edgeImage)
          (activeBaseNodeIndexFintype (Set.finite_range f.edge)))
        (fun q => @Fintype.card (baseFiberIndex f q.val) (baseFiberIndexFintype f q.val)) := by
  let : Fintype (activeBaseNodeIndex f.edgeImage) :=
    activeBaseNodeIndexFintype (Set.finite_range f.edge)
  let : (q : activeBaseNodeIndex f.edgeImage) -> Fintype (baseFiberIndex f q.val) :=
    fun q => baseFiberIndexFintype f q.val
  calc
    Fintype.card E = Fintype.card
        (Sigma (fun q : activeBaseNodeIndex f.edgeImage => baseFiberIndex f q.val)) :=
      (Fintype.card_congr (edgeIndexEquivSigmaBaseFiberIndex f)).symm
    _ = Finset.sum Finset.univ (fun q : activeBaseNodeIndex f.edgeImage =>
        Fintype.card (baseFiberIndex f q.val)) := Fintype.card_sigma
    _ = Finset.sum
        (@Finset.univ (activeBaseNodeIndex f.edgeImage)
          (activeBaseNodeIndexFintype (Set.finite_range f.edge)))
        (fun q => @Fintype.card (baseFiberIndex f q.val) (baseFiberIndexFintype f q.val)) := rfl

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
