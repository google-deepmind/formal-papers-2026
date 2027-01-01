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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.CardinalPairPartition

/-!
# Pair-colouring transport for the Erdos--Rado plan

This module isolates the same-universe reindexing facts used to transport
pair colourings and homogeneous vertex sets across an equivalence. It makes
no Erdos--Rado assertion.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593
namespace TripleSystem
namespace TriangleHost

universe u

/-- Equivalences transport the project's two-element pair faces. -/
def pairEquiv {α β : Type u} (e : α ≃ β) : Pair α ≃ Pair β :=
  e.finsetCongr.subtypeEquiv (by
    intro s
    simp [Equiv.finsetCongr_apply])

theorem coe_pairEquiv {α β : Type u} (e : α ≃ β) (p : Pair α) :
    ((pairEquiv e p).val : Set β) = e '' (p.val : Set α) := by
  change ((Set.powersetCard.map 2 e.toEmbedding p).val : Set β) = _
  exact Set.powersetCard.coe_map 2 e.toEmbedding p

/-- Pull a pair colouring forward along an equivalence. -/
def transportedColor {α β : Type u} (e : α ≃ β) (c : Pair α → ℕ) : Pair β → ℕ :=
  fun q => c ((pairEquiv e).symm q)

/-- Pair homogeneity is preserved when its vertex set is mapped along an
equivalence. -/
theorem pairHomogeneous_image {α β : Type u} (e : α ≃ β) (c : Pair α → ℕ)
    (H : Set α) (h : PairHomogeneous c H) :
    PairHomogeneous (transportedColor e c) (e '' H) := by
  intro p q hp hq
  change c ((pairEquiv e).symm p) = c ((pairEquiv e).symm q)
  apply h
  · change ((pairEquiv e.symm p).val : Set α) ⊆ H
    rw [coe_pairEquiv]
    rintro x ⟨y, hpy, rfl⟩
    rcases hp hpy with ⟨z, hz, hzy⟩
    rw [← hzy]
    simpa using hz
  · change ((pairEquiv e.symm q).val : Set α) ⊆ H
    rw [coe_pairEquiv]
    rintro x ⟨y, hqy, rfl⟩
    rcases hq hqy with ⟨z, hz, hzy⟩
    rw [← hzy]
    simpa using hz

/-- Pull homogeneous vertices back along a same-universe equivalence.

The colouring is the forward transport of `c`, so applying `e.symm` to a
homogeneous set for that transported colouring recovers a homogeneous set for
the original colouring. -/
theorem pairHomogeneous_symm_image {α β : Type u} (e : α ≃ β) (c : Pair α → ℕ)
    (H : Set β) (h : PairHomogeneous (transportedColor e c) H) :
    PairHomogeneous c (e.symm '' H) := by
  intro p q hp hq
  have hp' : ((pairEquiv e p).val : Set β) ⊆ H := by
    rw [coe_pairEquiv]
    rintro z ⟨x, hxp, rfl⟩
    rcases hp hxp with ⟨y, hyH, hyx⟩
    have hexy : e x = y := by
      calc
        e x = e (e.symm y) := congrArg e hyx.symm
        _ = y := e.apply_symm_apply y
    simpa [hexy] using hyH
  have hq' : ((pairEquiv e q).val : Set β) ⊆ H := by
    rw [coe_pairEquiv]
    rintro z ⟨x, hxq, rfl⟩
    rcases hq hxq with ⟨y, hyH, hyx⟩
    have hexy : e x = y := by
      calc
        e x = e (e.symm y) := congrArg e hyx.symm
        _ = y := e.apply_symm_apply y
    simpa [hexy] using hyH
  have htransported := h (pairEquiv e p) (pairEquiv e q) hp' hq'
  change c ((pairEquiv e).symm (pairEquiv e p)) =
    c ((pairEquiv e).symm (pairEquiv e q)) at htransported
  simpa using htransported

/-- The image of a set under a same-universe equivalence has the same
cardinality. Cross-universe uses require explicit cardinal lifts. -/
theorem mk_image_eq_of_equiv {α β : Type u} (e : α ≃ β) (H : Set α) :
    Cardinal.mk (e '' H) = Cardinal.mk H :=
  Cardinal.mk_image_eq e.injective

end TriangleHost
end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
