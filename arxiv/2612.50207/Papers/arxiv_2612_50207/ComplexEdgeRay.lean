/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RealAnalyticComplexGerm
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-! # Continuation of a real exterior expansion to the complex edge ray -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Asymptotics Filter Set
open scoped Topology

private theorem edgeRay_eq_on_halfDisk {e a b : ℝ} {G F : ℂ → ℂ}
    (hG : ∀ z : ℂ, z.im ≠ 0 ∨ e < z.re → AnalyticAt ℂ G z)
    (hF : AnalyticAt ℂ F 0)
    (hreal : ∀ᶠ h : ℝ in 𝓝[>] 0, G ((e+h^2 : ℝ) : ℂ) = a + (h:ℂ)*b + (h:ℂ)^2*F h) :
    ∃ r > (0 : ℝ), ∀ z : ℂ, ‖z‖ < r → 0 < z.re →
      G (e+z^2) = a+z*b+z^2*F z := by
  obtain ⟨r,hr,hball⟩ := hF.exists_ball_analyticOnNhd
  obtain ⟨d,hd,heq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hreal
  let D := Metric.ball (0:ℂ) r ∩ {z : ℂ | 0 < z.re}
  have hc : IsPreconnected D := ((convex_ball (0:ℂ) r).inter (convex_halfSpace_re_gt 0)).isPreconnected
  let L (z : ℂ) := G (e+z^2)
  let H (z : ℂ) := a+z*b+z^2*F z
  have han : AnalyticOnNhd ℂ L D := by
    intro z hz
    have hz' : 0 < z.re := hz.2
    have good : ((e:ℂ)+z^2).im ≠ 0 ∨ e < ((e:ℂ)+z^2).re := by
      by_cases hi : z.im = 0
      · right
        simp [pow_two, Complex.mul_re, hi, mul_pos hz' hz']
      · left
        simp only [pow_two, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im]
        rw [mul_comm z.im, ← two_mul]
        exact mul_ne_zero (by norm_num) (mul_ne_zero hz'.ne' hi)
    exact (hG _ good).comp (f := fun w : ℂ ↦ (e:ℂ) + w^2)
      (analyticAt_const.add (analyticAt_id.pow 2))
  have hbn : AnalyticOnNhd ℂ H D := fun z hz ↦
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).add
      ((analyticAt_id.pow 2).mul (hball z hz.1))
  have hd' : 0 < d := hd
  let x := min r d / 2
  have hx : 0 < x := half_pos (lt_min hr hd')
  have hxr : x < r := (half_lt_self (lt_min hr hd')).trans_le (min_le_left ..)
  have hxd : x < d := (half_lt_self (lt_min hr hd')).trans_le (min_le_right ..)
  have hxD : (x:ℂ) ∈ D := ⟨by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hx] using hxr,hx⟩
  have inc : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[>] x) (𝓝[≠] (x:ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun t (ht : x < t) ↦ by simpa using ht.ne')
  have freq : ∃ᶠ z in 𝓝[≠] (x:ℂ), L z = H z := by
    apply inc.frequently
    apply Filter.Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT hxd] with t ht
    have eqt := heq (show t ∈ Ioo 0 d from ⟨hx.trans ht.1, ht.2⟩)
    simpa only [mem_ofPred_eq,L,H,Complex.ofReal_add,Complex.ofReal_pow] using eqt
  have eqD := han.eqOn_of_preconnected_of_frequently_eq hbn hc hxD freq
  exact ⟨r,hr,fun z hz hrz ↦ eqD ⟨by simpa [Metric.mem_ball] using hz,hrz⟩⟩

/-- At the upper imaginary ray, a signed square-root expansion with a holomorphic
remainder has real linear coefficient scaled by the real part of the square root. -/
theorem fixedBandwidth_edgeRay_of_complex_remainder {e a b : ℝ} {G F : ℂ → ℂ}
    (hG : ∀ z : ℂ, z.im ≠ 0 ∨ e < z.re → AnalyticAt ℂ G z)
    (hF : AnalyticAt ℂ F 0)
    (hreal : ∀ᶠ h : ℝ in 𝓝[>] 0, G ((e+h^2 : ℝ) : ℂ) = a + (h:ℂ)*b + (h:ℂ)^2*F h) :
    (fun η : ℝ ↦ (G ((e:ℂ)+η*Complex.I)).re - (a+Real.sqrt (η/2)*b))
      =O[𝓝[>] 0] (fun η : ℝ ↦ η) := by
  obtain ⟨r,hr,eqD⟩ := edgeRay_eq_on_halfDisk hG hF hreal
  let h := fun η : ℝ ↦ Real.sqrt (η/2)
  let z := fun η : ℝ ↦ (h η : ℂ) + (h η : ℂ)*Complex.I
  have ht : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    simpa [h, Function.comp_def] using ((Real.continuous_sqrt.tendsto 0).comp
      (show Tendsto (fun η : ℝ ↦ η/2) (𝓝[>] 0) (𝓝 0) by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Ioi (0:ℝ)) ((continuous_id.div_const 2).tendsto 0))))
  have hrc := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have zt : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    simpa [z, Function.comp_def] using hrc.add (hrc.mul_const Complex.I)
  have small := (hF.continuousAt.tendsto.comp zt).norm.eventually_lt_const
    (show ‖F 0‖ < ‖F 0‖+1 by linarith)
  apply IsBigO.of_bound (‖F 0‖+1)
  filter_upwards [self_mem_nhdsWithin, zt (Metric.ball_mem_nhds (0:ℂ) hr), small]
    with η (hη : 0 < η) hball hnorm
  have hpos : 0 < h η := Real.sqrt_pos.mpr (half_pos hη)
  have hsq : (h η)^2 = η/2 := Real.sq_sqrt (half_pos hη).le
  have zre : (z η).re = h η := by simp [z]
  have square : (z η)^2 = (η:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [z, pow_two, Complex.mul_re, Complex.mul_im]
    nlinarith
  have eqn := eqD (z η) (by simpa [Metric.mem_ball] using hball)
    (zre.symm ▸ hpos)
  rw [square] at eqn
  have realEq : (G ((e:ℂ)+η*Complex.I)).re - (a+h η*b) =
      ((η:ℂ)*Complex.I*F (z η)).re := by
    rw [eqn]
    have hlin : (z η * (b : ℂ)).re = h η*b := by simp [Complex.mul_re,zre]
    simp only [Complex.add_re, Complex.ofReal_re, hlin]
    ring
  change ‖(G ((e:ℂ)+η*Complex.I)).re - (a+h η*b)‖ ≤ _
  rw [realEq]
  exact (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simpa only [Function.comp_apply, Real.norm_eq_abs, mul_comm (‖F 0‖+1)] using
      mul_le_mul_of_nonneg_left hnorm.le (abs_nonneg η))

/-- A real analytic remainder in the exterior signed coordinate gives the same
first-order coefficient on the imaginary ray, multiplied by the real part of
the signed coordinate there. -/
theorem fixedBandwidth_edgeRay_of_real_remainder {e a b : ℝ} {G : ℂ → ℂ} {R : ℝ → ℝ}
    (hG : ∀ z : ℂ, z.im ≠ 0 ∨ e < z.re → AnalyticAt ℂ G z)
    (hR : AnalyticAt ℝ R 0)
    (hreal : ∀ᶠ h : ℝ in 𝓝[>] 0, G ((e+h^2 : ℝ) : ℂ) = ↑(a+h*b+h^2*R h)) :
    (fun η : ℝ ↦ (G ((e:ℂ)+η*Complex.I)).re - (a+Real.sqrt (η/2)*b))
      =O[𝓝[>] 0] (fun η : ℝ ↦ η) := by
  obtain ⟨F,hF,hext⟩ := exists_complex_germ_of_real_analytic hR
  apply fixedBandwidth_edgeRay_of_complex_remainder hG hF
  filter_upwards [hreal, eventually_nhdsWithin_of_eventually_nhds hext] with h he hr
  rw [he,hr]
  push_cast
  rfl

end Papers.arxiv_2612_50207.SphericalDesign
