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
public import Papers.arxiv_2610_02983.Spatial.FirstOrderSobolevJet

/-! Finite coordinate assembly in the actual first Euclidean derivative
fiber, as a bounded linear map on L² coordinate fields. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {ν : Measure (SpatialCoordinates d)}

/-- The injection placing a scalar in derivative coordinate `i` and setting the other
coordinates to zero. -/
@[expose]
def firstDerivativeInjection (i : Fin d) : ℝ →L[ℝ] DerivativeFiber d 1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Sym (Fin d) 1 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun α => if α=Sym.oneEquiv i then ContinuousLinearMap.id ℝ ℝ else 0))

theorem firstDerivativeInjection_component (i j : Fin d) (u : Lp ℝ 2 ν) :
    derivativeComponent (Sym.cons i Sym.nil)
      ((OperatorMultiplier.const (firstDerivativeInjection j)).map u) =
      if i=j then u else 0 := by
  classical
  apply Lp.ext
  filter_upwards [derivativeComponent_ae (Sym.cons i Sym.nil)
    ((OperatorMultiplier.const (firstDerivativeInjection j)).map u),
    OperatorMultiplier.const_map_ae (firstDerivativeInjection j) u,
    (Lp.coeFn_zero ℝ 2 ν)] with x hc hi hz
  rw [hc,hi]
  change (if Sym.oneEquiv i=Sym.oneEquiv j then ContinuousLinearMap.id ℝ ℝ else 0) (u x) = _
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rfl
  · have hn : Sym.oneEquiv i ≠ Sym.oneEquiv j := fun hh => h (Sym.oneEquiv.injective hh)
    rw [ite_eq_right hn,ite_eq_right h]
    exact hz.symm

/-- The continuous linear map assembling scalar `L²` coordinate derivatives into a first-order
derivative field. -/
@[expose] def firstGradientAssembly : (Fin d → Lp ℝ 2 ν) →L[ℝ] Lp (DerivativeFiber d 1) 2 ν :=
  ∑ i : Fin d, (OperatorMultiplier.const (firstDerivativeInjection i)).continuousLinearMap.comp
    (ContinuousLinearMap.proj i)

theorem firstGradientAssembly_component (v : Fin d → Lp ℝ 2 ν) (i : Fin d) :
    derivativeComponent (Sym.cons i Sym.nil) (firstGradientAssembly v) = v i := by
  classical
  simp only [firstGradientAssembly,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,OperatorMultiplier.continuousLinearMap,
        OperatorMultiplier.linearMap,
    LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
        firstDerivativeInjection_component]
  simp

end Papers.arxiv_2610_02983
