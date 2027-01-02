/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Tactic

/-! # Exterior resolvents determine a finite measure on the ridge-root interval -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

local notation "I" => Set.Icc (-1 : ℝ) 1

/-- The exterior resolvent kernel on the interval containing all ridge roots. -/
noncomputable def bulkResolventKernel (t : Set.Ioi (1 : ℝ)) : C(I, ℝ) where
  toFun x := (t.val-x.val)⁻¹
  continuous_toFun := (continuous_const.sub continuous_subtypeVal).inv₀
    (fun x ↦ (sub_pos.mpr (x.property.2.trans_lt t.property)).ne')

/-- The real linear span of the exterior resolvent kernels is uniformly dense.
Expanding the resolvent at infinity recovers all monomials in the closed span. -/
theorem bulkResolventKernel_closedSpan :
    (Submodule.span ℝ (range bulkResolventKernel)).topologicalClosure = ⊤ := by
  let V := (Submodule.span ℝ (range bulkResolventKernel)).topologicalClosure
  have hclosed : IsClosed (V : Set C(I, ℝ)) := Submodule.isClosed_topologicalClosure _
  let X : C(I, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  let F : C(ℝ × I, ℝ) := ⟨fun w ↦ (max (1/2:ℝ) (1 - w.1*w.2.val))⁻¹,
    (continuous_const.max (continuous_const.sub (continuous_fst.mul
      (continuous_subtypeVal.comp continuous_snd)))).inv₀ (fun _ ↦
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left ..)).ne')⟩
  have Fval {a : ℝ} (ha : 0 < a) (hb : a < 1/2) (x : I) :
      F.curry a x = (1-a*x.val)⁻¹ := by
    change (max (1/2:ℝ) _ )⁻¹ = _
    rw [max_eq_right (by nlinarith only [hb, mul_le_mul_of_nonneg_left x.property.2 ha.le])]
  have Fzero : F.curry 0 = 1 := by
    ext x
    change (max (1/2:ℝ) (1-0*x.val))⁻¹ = 1
    norm_num
  have Flim (n : ℕ) (h : ∀ a : ℝ, 0 < a → a < 1/2 → X^n * F.curry a ∈ V) : X^n ∈ V := by
    have lim := ((continuous_const.mul F.curry.continuous :
      Continuous (fun a ↦ X^n * F.curry a)).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    change Tendsto (fun a ↦ X^n * F.curry a) (𝓝[>] (0:ℝ)) (𝓝 (X^n * F.curry 0)) at lim
    rw [Fzero, mul_one] at lim
    apply hclosed.mem_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with a ha hb
    exact h a ha hb
  have powers (n : ℕ) : ∀ a : ℝ, 0 < a → a < 1/2 → X^n * F.curry a ∈ V := by
    induction n with
    | zero =>
      intro a ha hb
      let t : Ioi (1:ℝ) := ⟨a⁻¹, (one_lt_inv₀ ha).2 (by linarith)⟩
      have hin : bulkResolventKernel t ∈ V :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t,rfl⟩)
      rw [pow_zero, one_mul]
      convert V.smul_mem a⁻¹ hin using 1
      ext x
      rw [Fval ha hb]
      change _ = a⁻¹ * (a⁻¹ - x.val)⁻¹
      have hx : 0 < 1-a*x.val := by nlinarith only [hb, mul_le_mul_of_nonneg_left x.property.2 ha.le]
      field_simp
    | succ n ih =>
      intro a ha hb
      have hmem := V.smul_mem a⁻¹ (V.sub_mem (ih a ha hb) (Flim n ih))
      convert hmem using 1
      ext x
      change x.val^(n+1) * F.curry a x = a⁻¹ * (x.val^n * F.curry a x - x.val^n)
      rw [Fval ha hb, pow_succ]
      have hx : 0 < 1-a*x.val := by nlinarith only [hb, mul_le_mul_of_nonneg_left x.property.2 ha.le]
      apply mul_left_cancel₀ ha.ne'
      rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul]
      linear_combination -(x.val^n) * (mul_inv_cancel₀ hx.ne')
  have hpoly (P : Polynomial ℝ) : P.toContinuousMapOn I ∈ V := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      change (Polynomial.toContinuousMapOnAlgHom I) (p+q) ∈ V
      rw [map_add]
      exact V.add_mem hp hq
    | monomial n a =>
      convert V.smul_mem a (Flim n (powers n)) using 1
      ext x
      change (Polynomial.monomial n a).eval x.val = a * x.val^n
      simp
  apply le_antisymm le_top
  intro f _
  apply (closure_minimal (t := (V : Set C(I, ℝ))) _ hclosed)
  · exact continuousMap_mem_polynomialFunctions_closure (-1) 1 f
  · intro g hg
    change g ∈ (polynomialFunctions I : Set C(I,ℝ)) at hg
    rw [polynomialFunctions_coe] at hg
    obtain ⟨P,rfl⟩ := hg
    exact hpoly P

private noncomputable def bulkTestIntegral (μ : FiniteMeasure I) : C(I, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ integral_add
        ((BoundedContinuousFunction.mkOfCompact f).integrable _) ((BoundedContinuousFunction.mkOfCompact g).integrable _)
      map_smul' := fun a f ↦ integral_const_mul a f }
    ((μ : Measure I).real univ)
    (fun f ↦ (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_mul_norm _)

/-- Equality of all real exterior resolvent integrals determines a finite measure on
the compact ridge-root interval, including atoms at its endpoints. -/
theorem bulkFiniteMeasure_ext_resolvent (μ ν : FiniteMeasure I)
    (h : ∀ t : ℝ, 1 < t → (∫ x, (t-(x:ℝ))⁻¹ ∂(μ : Measure I)) =
      ∫ x, (t-(x:ℝ))⁻¹ ∂(ν : Measure I)) : μ = ν := by
  let L := bulkTestIntegral μ - bulkTestIntegral ν
  have hker : Submodule.span ℝ (range bulkResolventKernel) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact sub_eq_zero.mpr (h t t.property)
  have hcl := Submodule.topologicalClosure_minimal _ hker L.isClosed_ker
  rw [bulkResolventKernel_closedSpan] at hcl
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  exact sub_eq_zero.mp (hcl (show f.toContinuousMap ∈ (⊤ : Submodule ℝ C(I,ℝ)) from trivial))

end Papers.arxiv_2612_50207
