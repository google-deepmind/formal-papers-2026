/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AnalyticEdgeValues
public import Papers.arxiv_2612_50207.PenaltyPartial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Penalty derivatives of the square root of the spectral function -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter
open scoped Topology

/-- Along a differentiable scalar coordinate, the log root has half the derivative
of log q. The second term accounts for the change in the scalar coordinate. -/
theorem penaltyPartial_log_spectral_graph (j : Bool) {g k : ℝ} {p : ℝ × ℝ}
    {ψ : ℝ × ℝ → ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hw : 0 < ψ p) (hψ : DifferentiableAt ℝ ψ p) :
    penaltyPartial j (fun z ↦ Real.log (scalarSpectral g k z.1 z.2 (ψ z))) p =
      (1/2 : ℝ) * (penaltyPartial j (fun z ↦ Real.log (scalarSpectralSq g k z.1 z.2 (ψ p))) p +
        deriv (fun a ↦ Real.log (scalarSpectralSq g k p.1 p.2 a)) (ψ p) * penaltyPartial j ψ p) := by
  let Q (a : (ℝ × ℝ) × ℝ) := scalarSpectralSq g k a.1.1 a.1.2 a.2
  let L (a : (ℝ × ℝ) × ℝ) := Real.log (Q a)
  have hQ : DifferentiableAt ℝ Q (p,ψ p) :=
    (scalarSpectralSq_joint_analyticAt hg hk hx hy hw).differentiableAt
  have hpos : 0 < Q (p,ψ p) := Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1
  have hL : DifferentiableAt ℝ L (p,ψ p) := hQ.log hpos.ne'
  have hq : ContinuousAt (fun z ↦ Q (z,ψ z)) p :=
    hQ.continuousAt.comp (f := fun z ↦ (z,ψ z)) (continuousAt_id.prodMk hψ.continuousAt)
  have heq : (fun z ↦ Real.log (scalarSpectral g k z.1 z.2 (ψ z))) =ᶠ[𝓝 p]
      (fun z ↦ (1/2 : ℝ) * L (z,ψ z)) := by
    filter_upwards [hq.eventually (lt_mem_nhds hpos)] with z hz
    change Real.log (Real.sqrt (Q (z,ψ z))) = (1/2 : ℝ) * Real.log (Q (z,ψ z))
    rw [Real.log_sqrt hz.le]
    ring
  rw [penaltyPartial_congr j heq]
  have hmul : penaltyPartial j (fun z ↦ (1/2 : ℝ) * L (z,ψ z)) p =
      (1/2 : ℝ) * penaltyPartial j (fun z ↦ L (z,ψ z)) p := by
    cases j <;> simp only [penaltyPartial, Bool.false_eq_true, ↓reduceIte, deriv_const_mul_field]
  rw [hmul, penaltyPartial_graph j hL hψ]

end Papers.arxiv_2612_50207.SphericalDesign
