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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Intrinsic

/-!
# Bridge selectors

This optional interface records one incident Levi bridge at every hyperedge
node.  It is equivalent to `BridgeAtEveryEdge` and allows the all-bridges
decomposition used by the core formalization to interoperate with the
selected-incidence formulation in Eric Li's contemporaneous proof
(`arXiv:2606.24882`, Sections 3--5).  No result from that paper is assumed here.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

open scoped Sym2

universe u v

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- A choice of one point on every hyperedge whose corresponding Levi
incidence is an actual bridge. -/
structure BridgeSelector where
  /-- Field `point`. -/
  point : E → V
  /-- Field `inc`. -/
  inc : ∀ e, F.Inc (point e) e
  /-- Field `isBridge`. -/
  isBridge : ∀ e, F.levi.IsBridge s(Sum.inl (point e), Sum.inr e)

/-- The intrinsic bridge condition supplies a bridge selector. -/
noncomputable def bridgeSelectorOfBridgeAtEveryEdge
    (h : F.BridgeAtEveryEdge) : F.BridgeSelector where
  point e := Classical.choose (h e)
  inc e := by
    have hs := Classical.choose_spec (h e)
    change F.levi.Adj (Sum.inl (Classical.choose (h e))) (Sum.inr e) ∧
      F.levi.IsBridge
        s(Sum.inl (Classical.choose (h e)), Sum.inr e) at hs
    exact F.levi_adj_point_edge.mp hs.1
  isBridge e := by
    have hs := Classical.choose_spec (h e)
    change F.levi.Adj (Sum.inl (Classical.choose (h e))) (Sum.inr e) ∧
      F.levi.IsBridge
        s(Sum.inl (Classical.choose (h e)), Sum.inr e) at hs
    exact hs.2

/-- Selecting one incident bridge at every hyperedge-node is exactly the
intrinsic bridge-at-every-edge condition. -/
theorem nonempty_bridgeSelector_iff :
    Nonempty F.BridgeSelector ↔ F.BridgeAtEveryEdge := by
  constructor
  · rintro ⟨p⟩ e
    refine ⟨p.point e, ?_⟩
    change F.levi.Adj (Sum.inl (p.point e)) (Sum.inr e) ∧
      F.levi.IsBridge s(Sum.inl (p.point e), Sum.inr e)
    exact ⟨F.levi_adj_point_edge.mpr (p.inc e), p.isBridge e⟩
  · intro h
    exact ⟨F.bridgeSelectorOfBridgeAtEveryEdge h⟩

end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
