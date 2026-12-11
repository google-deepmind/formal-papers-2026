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

public import Papers.arxiv_2610_02983.Continuous.PeriodicGraphSpace

/-! Every original B1 weak trajectory belongs to the complete periodic graph
space. The conversion preserves the entire closed-period trace and the actual
weak derivative and operator in L²; it adds no timewise D(A) hypothesis. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {g : TimeGrid} {b : CoerciveForm H V}

namespace PeriodicWeakTrajectory
variable (u : PeriodicWeakTrajectory g b.domain b.operator)

/-- The continuous restriction of the trajectory's value to the closed time interval from zero
to the period. -/
@[expose]
def tracePath : g.TracePath (H := H) :=
  ⟨(Icc 0 g.period).domRestrict u.value, continuousOn_iff_continuous_domRestrict.mp u.continuous⟩

theorem tracePath_on (t : ℝ) (ht : t ∈ Icc 0 g.period) :
    g.clampPath u.tracePath t = u.value t := g.clampPath_on u.tracePath t ht

theorem tracePath_ae : (g.clampPath u.tracePath : ℝ → H) =ᵐ[g.timeMeasure] u.value := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact u.tracePath_on t ⟨ht.1.le, ht.2.le⟩

theorem tracePathL2_ae : g.pathL2 u.tracePath =ᵐ[g.timeMeasure] u.value :=
  (g.pathL2_ae u.tracePath).trans u.tracePath_ae

variable [CompleteSpace V]

/-- The periodic graph element consisting of the trajectory's continuous trace, its L² time
derivative and its L² operator value. -/
@[expose]
def toPeriodicGraph : b.PeriodicGraph g :=
  ⟨(u.tracePath, u.derivative_L2.toLp u.derivative,
      u.operator_L2.toLp (fun t => b.operator (u.domainValue t))), by
    apply (b.periodicGraph_mem g _).mpr
    refine ⟨?_, ?_, u.periodic_trace⟩
    · apply IsWeakTimeClass.iff_weakDerivative.mpr
      exact (u.weak_derivative.congr u.tracePathL2_ae.symm).congr_derivative
        u.derivative_L2.coeFn_toLp.symm
    · apply (b.timeOperatorGraph_ae g.timeMeasure _ _).mpr
      filter_upwards [u.domainValue_ae, u.tracePathL2_ae, u.operator_L2.coeFn_toLp]
        with t ht hv ha
      apply (b.operatorGraph_mem _ _).mpr
      exact ⟨u.domainValue t, ht.trans hv.symm, ha.symm⟩⟩

theorem toPeriodicGraph_value_on (t : ℝ) (ht : t ∈ Icc 0 g.period) :
    u.toPeriodicGraph.toTrajectory.value t = u.value t := u.tracePath_on t ht

theorem toPeriodicGraph_derivative_ae :
    u.toPeriodicGraph.toTrajectory.derivative =ᵐ[g.timeMeasure] u.derivative :=
  u.derivative_L2.coeFn_toLp

theorem toPeriodicGraph_operator_ae :
    (fun t => b.operator (u.toPeriodicGraph.toTrajectory.domainValue t)) =ᵐ[g.timeMeasure]
      (fun t => b.operator (u.domainValue t)) :=
  u.toPeriodicGraph.toTrajectory_operator_ae.trans u.operator_L2.coeFn_toLp
end PeriodicWeakTrajectory

namespace CoerciveForm.PeriodicGraph
variable [CompleteSpace V]

theorem trace_injective : Function.Injective
    (fun p : b.PeriodicGraph g => p.path) := by
  intro p q he
  have he : p.path = q.path := he
  have hp := (b.periodicGraph_mem g p.val).mp p.property
  have hq := (b.periodicGraph_mem g q.val).mp q.property
  have hd : p.derivative = q.derivative := by
    have hq' : IsWeakTimeClass g (g.pathL2 q.path) q.derivative := hq.left
    rw [← he] at hq'
    exact hp.left.unique hq'
  have ha : p.operatorImage = q.operatorImage := by
    apply Lp.ext
    have hpA := b.timeOperatorGraph_representative g.timeMeasure hp.right.left _
      (g.pathL2_ae p.path)
    have hqA := b.timeOperatorGraph_representative g.timeMeasure hq.right.left _
      (g.pathL2_ae q.path)
    rw [← he] at hqA
    exact hpA.2.symm.trans hqA.2
  apply Subtype.ext
  exact Prod.ext he (Prod.ext hd ha)

theorem toTrajectory_toPeriodicGraph (p : b.PeriodicGraph g) :
    p.toTrajectory.toPeriodicGraph = p := by
  apply trace_injective
  apply ContinuousMap.ext
  intro t
  exact g.clampPath_on p.path t t.property
end CoerciveForm.PeriodicGraph
end Papers.arxiv_2610_02983
