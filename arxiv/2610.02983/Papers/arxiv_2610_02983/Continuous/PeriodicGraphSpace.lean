module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Continuous.FormTimeGraph
public import Papers.arxiv_2610_02983.Continuous.WeakTimeSpace

/-! A complete space of genuine periodic H¹ trajectories with Au in L².
Only the H representative has continuous traces; D(A) membership is a.e. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace TimeGrid
variable (g : TimeGrid)
/-- Fields of a periodic solution in the graph domain. -/
structure PeriodicFields where
  /-- Continuous representative of the trajectory. -/
  path : g.TracePath (H := H)
  /-- Spacetime class of its weak time derivative. -/
  derivative : Lp H 2 g.timeMeasure
  /-- Spacetime class of the image under the spatial operator. -/
  operatorImage : Lp H 2 g.timeMeasure

/-- Ambient Banach product used to take kernels and closed subspaces of field triples. -/
abbrev PeriodicFieldSpace := g.TracePath (H := H) × (Lp H 2 g.timeMeasure × Lp H 2 g.timeMeasure)

namespace PeriodicFieldSpace
variable {g}

/-- Read the three mathematical fields of a point in the ambient Banach product. -/
abbrev fields (p : g.PeriodicFieldSpace (H := H)) : g.PeriodicFields (H := H) :=
  ⟨p.fst, p.snd.fst, p.snd.snd⟩

end PeriodicFieldSpace

/-- The spacetime L² class of the trace-path component of a triple of periodic fields. -/
@[expose] def fieldsValue : g.PeriodicFieldSpace (H := H) →L[ℝ] Lp H 2 g.timeMeasure :=
  g.pathL2.comp (ContinuousLinearMap.fst ℝ _ _)

/-- Projection of a triple of periodic fields onto its L² time-derivative component. -/
@[expose]
def fieldsDerivative : g.PeriodicFieldSpace (H := H) →L[ℝ] Lp H 2 g.timeMeasure :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Projection of a triple of periodic fields onto its L² operator component. -/
@[expose] def fieldsOperator : g.PeriodicFieldSpace (H := H) →L[ℝ] Lp H 2 g.timeMeasure :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The initial trace minus the final trace of the path component. -/
@[expose]
def fieldsTraceDefect : g.PeriodicFieldSpace (H := H) →L[ℝ] H :=
  ((ContinuousMap.evalCLM ℝ (M := H) (⟨0, by simp [g.period_pos.le]⟩ : Icc 0 g.period)) -
    ContinuousMap.evalCLM ℝ (M := H)
      (⟨g.period, by simp [g.period_pos.le]⟩ : Icc 0 g.period)).comp
      (ContinuousLinearMap.fst ℝ _ _)
end TimeGrid

namespace CoerciveForm
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (b : CoerciveForm H V) (g : TimeGrid)

/-- The subspace satisfying the weak time derivative, operator graph, and matching endpoint
conditions simultaneously. -/
@[expose]
def periodicGraphSubmodule : Submodule ℝ (g.PeriodicFieldSpace (H := H)) :=
  (weakTimeSubmodule g).comap (g.fieldsValue.prod g.fieldsDerivative).toLinearMap ⊓
    ((b.timeOperatorGraph g.timeMeasure).comap
      (g.fieldsValue.prod g.fieldsOperator).toLinearMap ⊓ g.fieldsTraceDefect.ker)

/-- The space of periodic graph elements for the coercive form on the given time grid. -/
abbrev PeriodicGraph : Type _ := b.periodicGraphSubmodule g

theorem periodicGraph_mem (p : g.PeriodicFieldSpace (H := H)) :
    p ∈ b.periodicGraphSubmodule g ↔
      IsWeakTimeClass g (g.pathL2 p.fields.path) p.fields.derivative ∧
      (g.pathL2 p.fields.path,p.fields.operatorImage) ∈ b.timeOperatorGraph g.timeMeasure ∧
      p.fields.path ⟨0, by simp [g.period_pos.le]⟩ =
        p.fields.path ⟨g.period, by simp [g.period_pos.le]⟩ := by
  simp only [periodicGraphSubmodule, Submodule.mem_inf, Submodule.mem_comap,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  -- The trace-defect map evaluates the path at the endpoints and subtracts.
  change (IsWeakTimeClass g (g.pathL2 p.fields.path) p.fields.derivative ∧
    (g.pathL2 p.fields.path,p.fields.operatorImage) ∈ b.timeOperatorGraph g.timeMeasure ∧
    p.fields.path ⟨0, by simp [g.period_pos.le]⟩ -
      p.fields.path ⟨g.period, by simp [g.period_pos.le]⟩ = 0) ↔ _
  rw [sub_eq_zero]

theorem periodicGraph_isClosed :
    IsClosed (b.periodicGraphSubmodule g : Set (g.PeriodicFieldSpace (H := H))) :=
  ((weakTimeSubmodule_isClosed g).preimage (g.fieldsValue.prod g.fieldsDerivative).continuous).inter
    (((b.timeOperatorGraph_isClosed g.timeMeasure).preimage
      (g.fieldsValue.prod g.fieldsOperator).continuous).inter g.fieldsTraceDefect.isClosed_ker)

instance periodicGraph_completeSpace [CompleteSpace H] : CompleteSpace (b.PeriodicGraph g) := by
  let : IsClosed (b.periodicGraphSubmodule g : Set (g.PeriodicFieldSpace (H := H))) :=
    b.periodicGraph_isClosed g
  exact IsClosed.completeSpace_coe

namespace PeriodicGraph
variable {b : CoerciveForm H V} {g : TimeGrid}

/-- Continuous path of a periodic graph element. -/
abbrev path (p : b.PeriodicGraph g) := p.val.fields.path

/-- Weak time derivative of a periodic graph element. -/
abbrev derivative (p : b.PeriodicGraph g) := p.val.fields.derivative

/-- Spatial operator applied to a periodic graph element, as a spacetime L² class. -/
abbrev operatorImage (p : b.PeriodicGraph g) := p.val.fields.operatorImage

variable [CompleteSpace H]

/-- The periodic weak trajectory read from a periodic graph element, using the clamped path and
its derivative component. -/
@[expose]
def toTrajectory (p : b.PeriodicGraph g) : PeriodicWeakTrajectory g b.domain b.operator where
  value := g.clampPath p.path
  derivative := p.derivative
  continuous := (g.clampPath p.path).continuous.continuousOn
  periodic_trace := by
    rw [g.clampPath_on _ 0 (by simp [g.period_pos.le]),
      g.clampPath_on _ g.period (by simp [g.period_pos.le])]
    exact ((b.periodicGraph_mem g p.val).mp p.property).right.right
  value_L2 := g.pathL2_memLp p.path
  derivative_L2 := Lp.memLp p.derivative
  domain_ae := (b.timeOperatorGraph_representative g.timeMeasure
    ((b.periodicGraph_mem g p.val).mp p.property).right.left _ (g.pathL2_ae p.path)).1
  operator_L2 := (Lp.memLp p.operatorImage).ae_eq
    (b.timeOperatorGraph_representative g.timeMeasure
      ((b.periodicGraph_mem g p.val).mp p.property).right.left _
        (g.pathL2_ae p.path)).right.symm
  weak_derivative :=
    (IsWeakTimeClass.iff_weakDerivative.mp
      ((b.periodicGraph_mem g p.val).mp p.property).left).congr (g.pathL2_ae p.path)

theorem toTrajectory_operator_ae (p : b.PeriodicGraph g) :
    (fun t => b.operator (p.toTrajectory.domainValue t)) =ᵐ[g.timeMeasure]
      p.operatorImage :=
  (b.timeOperatorGraph_representative g.timeMeasure
    ((b.periodicGraph_mem g p.val).mp p.property).right.left _ (g.pathL2_ae p.path)).2
end PeriodicGraph
end CoerciveForm
end Papers.arxiv_2610_02983
