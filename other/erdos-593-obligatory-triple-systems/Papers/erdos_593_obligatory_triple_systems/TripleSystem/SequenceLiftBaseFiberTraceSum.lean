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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberCardinality

/-!
# Finite local-letter sums of sequence-lift base fibres

For a finite linear selected family of sequence-lift edges, the exact
cardinality sum over canonical base fibres can be written using the distinct
base letters inside each fibre.  The embedded-source specializations and the
trace-key cardinality identity then follow from this local sum.

These statements sum separate fibres.  They neither identify base letters
across different base nodes nor assert a global base-letter union or a full
trace decomposition.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v w

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- A finite linear selected family has cardinality equal to the sum of the
distinct base-letter images inside its separate active canonical base fibres.
Multiplicity across different base nodes is deliberately retained. -/
theorem ncard_eq_sum_baseLetter_image_activeBaseNodeIndex_of_linear
    {S : Set (Edge G)} (hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    S.ncard =
      (@Finset.univ (activeBaseNodeIndex S) (activeBaseNodeIndexFintype hS)).sum
        (fun q => (baseLetter '' baseFiber S q.val).ncard) := by
  calc
    S.ncard =
        (@Finset.univ (activeBaseNodeIndex S)
          (activeBaseNodeIndexFintype hS)).sum
          (fun q => (baseFiber S q.val).ncard) :=
      ncard_eq_sum_baseFiber_activeBaseNodeIndex hS
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      exact (ncard_baseLetter_image_eq_on_baseFiber_of_linear q.val hlinear).symm

/-- For a finite linear source with no isolated points, the embedded edge image
has cardinality equal to the sum of its distinct local base-letter images over
the active canonical base nodes. -/
theorem edgeImage_ncard_eq_sum_baseLetter_image_ncard
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    [Finite E] (f : F.Embedding (system G)) (hF : F.HasNoIsolatedPoints)
    (hlinear : F.Linear) :
    f.edgeImage.ncard =
      (@Finset.univ (activeBaseNodeIndex f.edgeImage)
        (activeBaseNodeIndexFintype (Set.finite_range f.edge))).sum
        (fun q => (baseLetter '' baseFiber f.edgeImage q.val).ncard) := by
  exact ncard_eq_sum_baseLetter_image_activeBaseNodeIndex_of_linear
    (Set.finite_range f.edge) (f.imageEdgeRestriction_linear hF hlinear)

/-- The number of source edges equals the sum of distinct local base-letter
images in the active canonical base fibres of its sequence-lift embedding. -/
theorem edge_card_eq_sum_baseLetter_image_ncard
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    [Fintype E] (f : F.Embedding (system G)) (hF : F.HasNoIsolatedPoints)
    (hlinear : F.Linear) :
    Fintype.card E =
      (@Finset.univ (activeBaseNodeIndex f.edgeImage)
        (activeBaseNodeIndexFintype (Set.finite_range f.edge))).sum
        (fun q => (baseLetter '' baseFiber f.edgeImage q.val).ncard) := by
  calc
    Fintype.card E =
        (@Finset.univ (activeBaseNodeIndex f.edgeImage)
          (activeBaseNodeIndexFintype (Set.finite_range f.edge))).sum
          (fun q => @Fintype.card (baseFiberIndex f q.val)
            (baseFiberIndexFintype f q.val)) :=
      edge_card_eq_sum_baseFiberIndex_card f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      exact (finiteLinear_baseLetter_image_ncard_eq_baseFiberIndex_card
        f hF hlinear q.val).symm

/-- The finite canonical trace-key image has cardinality equal to the sum of
distinct base-letter images inside its separate active canonical base fibres. -/
theorem traceKey_image_ncard_eq_sum_baseLetter_image_ncard
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    [Finite E] (f : F.Embedding (system G)) (hF : F.HasNoIsolatedPoints)
    (hlinear : F.Linear) :
    (traceKey '' f.edgeImage).ncard =
      (@Finset.univ (activeBaseNodeIndex f.edgeImage)
        (activeBaseNodeIndexFintype (Set.finite_range f.edge))).sum
        (fun q => (baseLetter '' baseFiber f.edgeImage q.val).ncard) := by
  let : Fintype E := Fintype.ofFinite E
  calc
    (traceKey '' f.edgeImage).ncard = Fintype.card E :=
      (finiteLinear_traceKey_image f hF hlinear).2
    _ = _ := edge_card_eq_sum_baseLetter_image_ncard f hF hlinear

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
