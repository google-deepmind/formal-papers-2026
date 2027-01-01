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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.EmbeddingEdgeRestriction
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ObligatoryIsolatedReduction

/-!
# Finite linear image traces

An embedding is generally not induced, but its selected host-edge indices form
an exact edge restriction.  For a finite linear source this restriction is
finite, linear, and isomorphic to the source after isolated vertices have
been removed.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v w x

namespace TripleSystem

namespace Embedding

variable {V : Type u} {E : Type v} {W : Type w} {D : Type x}
variable {F : TripleSystem V E} {H : TripleSystem W D}

/-- A finite linear source with no isolated vertices determines a finite
linear exact host-edge trace, isomorphic to the source. -/
theorem finiteLinear_imageTrace [Finite E]
    (f : F.Embedding H) (hF : F.HasNoIsolatedPoints) (hlinear : F.Linear) :
    f.edgeImage.Finite ∧
      (H.edgeRestriction f.edgeImage).Linear ∧
      Nonempty (Iso F (H.edgeRestriction f.edgeImage)) := by
  refine ⟨Set.finite_range f.edge, f.imageEdgeRestriction_linear hF hlinear,
    ⟨f.imageEdgeRestrictionIso hF⟩⟩

/-- Removing isolated source vertices yields the same finite linear exact
trace for an arbitrary finite linear source. -/
theorem finiteLinear_isolatedReduction_imageTrace [Finite E]
    (f : F.Embedding H) (hlinear : F.Linear) :
    let f' := (isolatedReductionEmbedding F).trans f
    f'.edgeImage.Finite ∧
      (H.edgeRestriction f'.edgeImage).Linear ∧
      Nonempty (Iso F.isolatedReduction (H.edgeRestriction f'.edgeImage)) := by
  dsimp
  have hlinear' : F.isolatedReduction.Linear :=
    F.isolatedReduction_linear hlinear
  refine ⟨Set.finite_range _, ?_, ?_⟩
  · exact ((isolatedReductionEmbedding F).trans f).imageEdgeRestriction_linear
      F.isolatedReduction_hasNoIsolatedPoints hlinear'
  · exact ⟨((isolatedReductionEmbedding F).trans f).imageEdgeRestrictionIso
      F.isolatedReduction_hasNoIsolatedPoints⟩

end Embedding

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
