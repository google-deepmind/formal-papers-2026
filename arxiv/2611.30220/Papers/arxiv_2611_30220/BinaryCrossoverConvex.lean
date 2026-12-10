/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.Subadditivity

public import Papers.arxiv_2611_30220.SmallOverlap
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Papers.arxiv_2611_30220.OverlapRemainders

/-! Strict convexity of the conditional subentropy in the squared overlap of two pure signals. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Papers.arxiv_2611_30220.BinaryCrossover
open Papers.arxiv_2611_30220.SmallOverlap
open Papers.arxiv_2611_30220.ClassicalCurve

/-- The difference of the uniform and overlap-dependent binary subentropy kernels. -/
@[expose] def integrand (u t : ℝ) := kernel (1/2) t - kernel ((1-Real.sqrt u)/2) t

private theorem gap_integrable {u : ℝ} (hu : u ∈ Icc 0 1) :
    IntegrableOn (integrand u) (Ioi 0) := by
  have h := Real.sqrt_le_sqrt hu.2
  rw [Real.sqrt_one] at h
  exact (kernel_integrable (u := 1/2) (by constructor <;> norm_num)).sub
    (kernel_integrable (u := (1-Real.sqrt u)/2) (by constructor <;> linarith [Real.sqrt_nonneg u]))

/-- Integrating the kernel difference gives conditional subentropy at the prescribed overlap. -/
theorem gap_integral {u : ℝ} (hu : u ∈ Icc 0 1) :
    (∫ t in Ioi (0 : ℝ), integrand u t) = conditionalCurve (Real.sqrt u) := by
  have h := Real.sqrt_le_sqrt hu.2
  rw [Real.sqrt_one] at h
  exact integral_sub (kernel_integrable (u := 1/2) (by constructor <;> norm_num))
    (kernel_integrable (u := (1-Real.sqrt u)/2) (by constructor <;> linarith [Real.sqrt_nonneg u]))

/-- The quadratic denominator of the binary kernel at squared overlap `u`. -/
@[expose] def denominator (t u : ℝ) := (t+1/2)^2-u/4

private theorem denominator_pos {t u : ℝ} (ht : 0 < t) (hu : u ≤ 1) : 0 < denominator t u := by
  unfold denominator
  nlinarith [sq_nonneg t]

/-- The difference of the binary kernels can be written as a difference of reciprocals. -/
theorem gap_formula {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    integrand u t = t ^ 2 * ((denominator t u)⁻¹ - ((t + 1 / 2) ^ 2)⁻¹) := by
  unfold integrand
  rw [kernel_formula _ ht, kernel_formula _ ht, div_mul_div_comm, div_mul_div_comm]
  have ha : (t+(1-(1-Real.sqrt u)/2)) * (t+(1-Real.sqrt u)/2) = denominator t u := by
    unfold denominator
    nlinarith [Real.sq_sqrt hu]
  rw [ha, show (t+(1-1/2)) * (t+1/2) = (t+1/2)^2 by ring]
  simp only [div_eq_mul_inv]
  ring

/-- Strict convexity on the closed interval, with t denoting squared overlap. -/
theorem conditional_squared_strictConvex :
    StrictConvexOn ℝ (Icc (0 : ℝ) 1) (fun u ↦ conditionalCurve (Real.sqrt u)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := (convex_Icc (0 : ℝ) 1) hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hz ⊢
  have hi := ((gap_integrable hx).const_mul a).add ((gap_integrable hy).const_mul b)
  have hlt := Representations.integral_strict_mono_Ioi (gap_integrable hz) hi (fun t ht ↦ by
    change integrand (a*x+b*y) t < a*integrand x t + b*integrand y t
    rw [gap_formula ht hz.1,gap_formula ht hx.1,gap_formula ht hy.1]
    have hd : denominator t x ≠ denominator t y := by
      intro hh
      apply hxy
      unfold denominator at hh
      linarith
    have hdm : denominator t (a*x+b*y) = a*denominator t x + b*denominator t y := by
      unfold denominator
      linear_combination -((t+1/2)^2)*hab
    have hh := (strictConvexOn_zpow (m := (-1 : ℤ)) (by decide) (by decide)).2
      (denominator_pos ht hx.2) (denominator_pos ht hy.2) hd ha hb hab
    simp only [smul_eq_mul, zpow_neg_one] at hh
    rw [hdm]
    have hp := mul_lt_mul_of_pos_left hh (sq_pos_of_pos ht)
    linear_combination hp + (t^2*((t+1/2)^2)⁻¹)*hab)
  simp only [Pi.add_apply] at hlt
  rw [integral_add ((gap_integrable hx).const_mul a) ((gap_integrable hy).const_mul b),
    integral_const_mul, integral_const_mul, gap_integral hz, gap_integral hx,
      gap_integral hy] at hlt
  exact hlt

/-- The scalar comparison at squared overlap t. -/
@[expose] def gap (t : ℝ) := conditionalCurve (Real.sqrt t) - phi 0 (t/4)

theorem gap_strictConvex : StrictConvexOn ℝ (Icc (0 : ℝ) 1) gap := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := conditional_squared_strictConvex.2 hx hy hxy ha hb hab
  have h' := (phi_concave 0).2 (show x/4 ∈ Icc (0:ℝ) 1 by constructor <;> linarith [hx.1,hx.2])
    (show y/4 ∈ Icc (0:ℝ) 1 by constructor <;> linarith [hy.1,hy.2]) ha.le hb.le hab
  simp only [smul_eq_mul] at h h' ⊢
  unfold gap
  rw [show (a*x+b*y)/4 = a*(x/4)+b*(y/4) by ring]
  linarith

end Papers.arxiv_2611_30220.BinaryCrossover
