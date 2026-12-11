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

public import Papers.arxiv_2610_02983.Spatial.ComponentNorms

/-! Finite coordinate assembly in every original Euclidean derivative
fiber, retaining the manuscript's unordered multi-index convention. -/
public noncomputable section

open MeasureTheory
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d k : ℕ} {ν : Measure (SpatialCoordinates d)}

/-- Inserts a scalar in derivative coordinate α and sets the remaining coordinates to zero. -/
@[expose]
def derivativeFiberInjection (α : Sym (Fin d) k) : ℝ →L[ℝ] DerivativeFiber d k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Sym (Fin d) k => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun β => if β=α then ContinuousLinearMap.id ℝ ℝ else 0))

theorem derivativeFiberInjection_component (α β : Sym (Fin d) k) (u : Lp ℝ 2 ν) :
    derivativeComponent α ((OperatorMultiplier.const (derivativeFiberInjection β)).map u) =
      if α=β then u else 0 := by
  classical
  apply Lp.ext
  filter_upwards [derivativeComponent_ae α ((OperatorMultiplier.const
      (derivativeFiberInjection β)).map u),
    OperatorMultiplier.const_map_ae (derivativeFiberInjection β) u,Lp.coeFn_zero ℝ 2 ν]
        with x hc hi hz
  rw [hc,hi]
  change (if α=β then ContinuousLinearMap.id ℝ ℝ else 0) (u x) = _
  by_cases h : α=β
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    exact hz.symm

/-- Assembles the scalar L² components into a single symmetric derivative tensor field. -/
@[expose]
def derivativeFieldAssembly : (Sym (Fin d) k → Lp ℝ 2 ν) →L[ℝ] Lp (DerivativeFiber d k) 2 ν :=
  ∑ α : Sym (Fin d) k,
    (OperatorMultiplier.const (derivativeFiberInjection α)).continuousLinearMap.comp
    (ContinuousLinearMap.proj α)

theorem derivativeFieldAssembly_component (v : Sym (Fin d) k → Lp ℝ 2 ν) (α : Sym (Fin d) k) :
    derivativeComponent α (derivativeFieldAssembly v) = v α := by
  classical
  simp only [derivativeFieldAssembly,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,OperatorMultiplier.continuousLinearMap,
        OperatorMultiplier.linearMap,
    LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
        derivativeFiberInjection_component]
  simp

theorem derivativeFieldAssembly_norm_sq (v : Sym (Fin d) k → Lp ℝ 2 ν) :
    ‖derivativeFieldAssembly v‖^2 = ∑ α, ‖v α‖^2 := by
  rw [derivativeField_norm_sq]
  simp only [derivativeFieldAssembly_component]

end Papers.arxiv_2610_02983
