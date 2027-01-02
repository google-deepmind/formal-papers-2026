/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! # Partial derivatives in the two ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter
open scoped Topology

/-- The ordinary partial derivative in the first penalty (`false`) or the second (`true`). -/
noncomputable def penaltyPartial (j : Bool) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if j then deriv (fun y ↦ f (p.1,y)) p.2 else deriv (fun x ↦ f (x,p.2)) p.1

private theorem graph_deriv_along {γ : ℝ → ℝ × ℝ} {a : ℝ} {v : ℝ × ℝ}
    (hγ : HasDerivAt γ v a) {H : (ℝ × ℝ) × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hH : DifferentiableAt ℝ H (γ a,ψ (γ a))) (hψ : DifferentiableAt ℝ ψ (γ a)) :
    deriv (fun t ↦ H (γ t,ψ (γ t))) a = deriv (fun t ↦ H (γ t,ψ (γ a))) a +
      deriv (fun w ↦ H (γ a,w)) (ψ (γ a)) * deriv (fun t ↦ ψ (γ t)) a := by
  let D := fderiv ℝ H (γ a,ψ (γ a))
  let d := fderiv ℝ ψ (γ a) v
  have h : HasDerivAt (fun t ↦ ψ (γ t)) d a := hψ.hasFDerivAt.comp_hasDerivAt a hγ
  have h₁ : HasDerivAt (fun t ↦ H (γ t,ψ (γ t))) (D (v,d)) a :=
    hH.hasFDerivAt.comp_hasDerivAt a (hγ.prodMk h)
  have h₂ : HasDerivAt (fun t ↦ H (γ t,ψ (γ a))) (D (v,0)) a :=
    hH.hasFDerivAt.comp_hasDerivAt a (hγ.prodMk (hasDerivAt_const _ _))
  have h₃ : HasDerivAt (fun w ↦ H (γ a,w)) (D (0,1)) (ψ (γ a)) :=
    hH.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hv : (v,d) = (v,0) + d • ((0,1) : (ℝ × ℝ) × ℝ) := by simp
  rw [h₁.deriv,h₂.deriv,h₃.deriv,h.deriv,hv,map_add,map_smul,smul_eq_mul,mul_comm d]

/-- The derivative along a scalar graph is the fixed-coordinate penalty derivative
plus the scalar derivative times the penalty derivative of the graph. -/
theorem penaltyPartial_graph (j : Bool) {H : (ℝ × ℝ) × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hH : DifferentiableAt ℝ H (p,ψ p)) (hψ : DifferentiableAt ℝ ψ p) :
    penaltyPartial j (fun z ↦ H (z,ψ z)) p =
      penaltyPartial j (fun z ↦ H (z,ψ p)) p +
      deriv (fun w ↦ H (p,w)) (ψ p) * penaltyPartial j ψ p := by
  cases j
  · exact graph_deriv_along ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ p.2)) hH hψ
  · exact graph_deriv_along ((hasDerivAt_const _ p.1).prodMk (hasDerivAt_id p.2)) hH hψ

/-- Differentiable functions with the same total derivative have the same penalty derivatives. -/
theorem penaltyPartial_eq_of_fderiv_eq (j : Bool) {f h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p)
    (heq : fderiv ℝ f p = fderiv ℝ h p) : penaltyPartial j f p = penaltyPartial j h p := by
  have hd := heq ▸ hf.hasFDerivAt
  cases j
  · have hs := (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ p.2)
    exact (hd.comp_hasDerivAt p.1 hs).deriv.trans ((hh.hasFDerivAt.comp_hasDerivAt p.1 hs).deriv.symm)
  · have hs := (hasDerivAt_const _ p.1).prodMk (hasDerivAt_id p.2)
    exact (hd.comp_hasDerivAt p.2 hs).deriv.trans ((hh.hasFDerivAt.comp_hasDerivAt p.2 hs).deriv.symm)

/-- Locally equal functions have the same ordinary penalty derivatives. -/
theorem penaltyPartial_congr (j : Bool) {f h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (heq : f =ᶠ[𝓝 p] h) :
    penaltyPartial j f p = penaltyPartial j h p := by
  cases j
  · exact (heq.comp_tendsto ((hasDerivAt_id p.1).prodMk
      (hasDerivAt_const _ p.2)).continuousAt.tendsto).deriv_eq
  · exact (heq.comp_tendsto ((hasDerivAt_const _ p.1).prodMk
      (hasDerivAt_id p.2)).continuousAt.tendsto).deriv_eq

end Papers.arxiv_2612_50207.SphericalDesign
