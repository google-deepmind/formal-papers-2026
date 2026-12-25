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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ErdosRado.TraceExtension
public import Mathlib.SetTheory.Ordinal.Rank

/-!
# Conditional canonical trace tree

This is a source-facing interface for a *supplied* coherent trace system.  It
does not construct a trace system from a coloring, assert a global choice
principle, or state the eventual partition relation.  The construction of an
inhabitant belongs upstream; reduced-color coding and its injectivity belong
downstream.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593.TripleSystem.TriangleHost.ErdosRado

/-- An ordinal-indexed coherent trace family supplied for a fixed coloring.

`node a h` is the trace entry at index `eta`, where `h : eta < height a`.
The terminal case `height a = TraceHeight` is allowed. -/
structure CoherentTraceSystem (c : TraceColoring) where
  /-- Field `height`. -/
  height : TraceCarrier → Ordinal
  /-- Field `height_le`. -/
  height_le : ∀ a, height a ≤ TraceHeight
  /-- Field `node`. -/
  node : ∀ (a : TraceCarrier) {eta : Ordinal}, eta < height a → TraceCarrier
  /-- Field `node_lt_anchor`. -/
  node_lt_anchor : ∀ (a : TraceCarrier) {eta : Ordinal} (heta : eta < height a),
    node a heta < a
  /-- Field `node_strict`. -/
  node_strict : ∀ (a : TraceCarrier) {eta zeta : Ordinal}
    (heta : eta < height a) (hzeta : zeta < height a), eta < zeta →
    node a heta < node a hzeta
  /-- Field `coherent_height`. -/
  coherent_height : ∀ (a : TraceCarrier) {eta : Ordinal} (heta : eta < height a),
    height (node a heta) = eta
  /-- Field `coherent_prefix`. -/
  coherent_prefix : ∀ (a : TraceCarrier) {eta zeta : Ordinal}
    (heta : eta < height a) (hzetaChild : zeta < height (node a heta))
    (hzetaParent : zeta < height a),
    node (node a heta) hzetaChild = node a hzetaParent

namespace CoherentTraceSystem

variable {c : TraceColoring} (T : CoherentTraceSystem c)

/-- The supplied trace of an endpoint, packaged as a `TracePrefix`. -/
noncomputable def tracePrefix (a : TraceCarrier) : TracePrefix a where
  length := T.height a
  length_le := T.height_le a
  node eta := T.node a (Set.mem_Iio.mp eta.toOrd.property)
  node_lt_anchor eta := T.node_lt_anchor a (Set.mem_Iio.mp eta.toOrd.property)
  strictMono_node := by
    intro eta theta heta
    apply T.node_strict a (Set.mem_Iio.mp eta.toOrd.property)
      (Set.mem_Iio.mp theta.toOrd.property)
    exact (Ordinal.ToType.mk (o := T.height a)).symm.lt_iff_lt.mpr heta

@[simp]
theorem tracePrefix_length (a : TraceCarrier) :
    (T.tracePrefix a).length = T.height a :=
  rfl

@[simp]
theorem tracePrefix_node (a : TraceCarrier) (eta : (T.height a).ToType) :
    (T.tracePrefix a).node eta = T.node a (Set.mem_Iio.mp eta.toOrd.property) :=
  rfl

/-- Every earlier supplied node sees every later supplied node in the same
colour as it sees the endpoint. -/
def IsEndhomogeneous : Prop :=
  ∀ (a : TraceCarrier) {eta zeta : Ordinal}
      (heta : eta < T.height a) (hzeta : zeta < T.height a) (h : eta < zeta),
      c (tracePair (T.node a heta) (T.node a hzeta)
        (ne_of_lt (T.node_strict a heta hzeta h))) =
        c (tracePair (T.node a heta) a
          (ne_of_lt (T.node_lt_anchor a heta)))

/-- A trace entry is a predecessor of the endpoint containing it. -/
def predecessor (b a : TraceCarrier) : Prop :=
  ∃ (eta : Ordinal) (heta : eta < T.height a), T.node a heta = b

theorem predecessor_lt {b a : TraceCarrier} (h : T.predecessor b a) : b < a := by
  rcases h with ⟨eta, heta, rfl⟩
  exact T.node_lt_anchor _ heta

theorem predecessor_height {b a : TraceCarrier} (h : T.predecessor b a) :
    ∃ eta : Ordinal, eta < T.height a ∧ T.height b = eta := by
  rcases h with ⟨eta, heta, rfl⟩
  exact ⟨eta, heta, T.coherent_height _ heta⟩

theorem predecessor_height_lt {b a : TraceCarrier} (h : T.predecessor b a) :
    T.height b < T.height a := by
  rcases T.predecessor_height h with ⟨eta, heta, hb⟩
  simpa [hb] using heta

/-- Coherence makes the trace predecessor relation transitive. -/
theorem predecessor_trans {d b a : TraceCarrier}
    (hdb : T.predecessor d b) (hba : T.predecessor b a) :
    T.predecessor d a := by
  rcases hba with ⟨eta, heta, rfl⟩
  rcases hdb with ⟨zeta, hzeta, hd⟩
  have hzeta_eta : zeta < eta := by
    simpa [T.coherent_height _ heta] using hzeta
  have hzeta_a : zeta < T.height a := hzeta_eta.trans heta
  refine ⟨zeta, hzeta_a, ?_⟩
  rw [← T.coherent_prefix _ heta hzeta hzeta_a]
  exact hd

theorem predecessor_subrelation :
    Subrelation T.predecessor (fun b a : TraceCarrier => b < a) :=
  fun h => T.predecessor_lt h

theorem predecessor_wellFounded : WellFounded T.predecessor := by
  refine wellFounded_lt.mono ?_
  intro b a h
  exact T.predecessor_lt h

theorem predecessor_isWellFounded : WellFounded T.predecessor :=
  T.predecessor_wellFounded

/-- The well-founded rank of a trace node for the predecessor relation. -/
noncomputable def treeRank (a : TraceCarrier) : Ordinal :=
  @WellFounded.rank TraceCarrier T.predecessor T.predecessor_wellFounded a

theorem treeRank_lt_of_predecessor {b a : TraceCarrier}
    (h : T.predecessor b a) : T.treeRank b < T.treeRank a := by
  have : WellFounded T.predecessor := T.predecessor_wellFounded
  exact WellFounded.rank_lt_of_rel h

theorem treeRank_eq_iSup (a : TraceCarrier) :
    T.treeRank a =
      ⨆ b : {b : TraceCarrier // T.predecessor b a},
        Order.succ (T.treeRank b) := by
  unfold treeRank
  have : WellFounded T.predecessor := T.predecessor_wellFounded
  exact WellFounded.rank_eq _ _

/-- The trace height is exactly the well-founded rank of its endpoint.

This is a theorem of the supplied interface, not an additional coherence field. -/
theorem treeRank_eq_height (a : TraceCarrier) : T.treeRank a = T.height a := by
  refine (wellFounded_lt : WellFounded (fun x y : TraceCarrier => x < y)).induction
    (C := fun x => T.treeRank x = T.height x) a ?_
  intro a ih
  apply le_antisymm
  · rw [T.treeRank_eq_iSup a]
    apply Ordinal.iSup_le
    rintro ⟨b, hb⟩
    rcases hb with ⟨eta, heta, rfl⟩
    rw [ih _ (T.node_lt_anchor a heta), T.coherent_height a heta]
    exact Order.succ_le_iff.mpr heta
  · by_contra hnot
    have hrank_lt_height : T.treeRank a < T.height a :=
      lt_of_not_ge hnot
    have hnode_lt : T.node a hrank_lt_height < a :=
      T.node_lt_anchor a hrank_lt_height
    have hpred : T.predecessor (T.node a hrank_lt_height) a :=
      ⟨T.treeRank a, hrank_lt_height, rfl⟩
    have hdown := T.treeRank_lt_of_predecessor hpred
    rw [ih _ hnode_lt, T.coherent_height a hrank_lt_height] at hdown
    exact (lt_irrefl _ hdown)

/-- The nodes whose supplied trace height is `rho`. -/
def level (rho : Ordinal) : Set TraceCarrier := {a | T.height a = rho}

end CoherentTraceSystem

end Erdos593.TripleSystem.TriangleHost.ErdosRado

end

end Papers.erdos_593_obligatory_triple_systems
