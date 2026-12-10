/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.OverlapCurves

import Papers.arxiv_2611_30220.UniformErrorEndpoint

/-! Quartic remainder estimates from the binary determinant kernel and
the defining quadratic identity of the Helstrom error. -/
public section
noncomputable section
open Matrix MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Papers.arxiv_2611_30220.SmallOverlap
open Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.Representations

/-- The subentropy kernel of a binary spectrum with weights `1 - u` and `u`. -/
@[expose] def kernel (u t : ℝ) :=
  subentropyKernel (diagonal (fun i => (extremalVector 0 u i : ℂ))) t

/-- The binary subentropy kernel has an explicit rational form. -/
theorem kernel_formula (u : ℝ) {t : ℝ} (ht : 0 < t) :
    kernel u t = t / (1 + t) - (t / (t + (1 - u))) * (t / (t + u)) := by
  rw [kernel, kernel_diagonal _ t ht.ne', Fintype.prod_option, Fin.prod_univ_one]
  simp [extremalVector]

/-- The binary subentropy kernel is integrable for every admissible weight. -/
theorem kernel_integrable {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (kernel u) (Ioi 0) := by
  have h := diagonal_density (extremal_probability 0 hu)
  exact integrable_subentropy_kernel h.1 h.2

private def weight (t : ℝ) := (ratio (1/2) t)^2/(t+1/2)^2

private theorem kernel_bounds {s t : ℝ} (hs : s ∈ Icc 0 (1 / 2)) (ht : 0 < t) :
    (s ^ 2 / 4) * weight t ≤ kernel (1 / 2) t - kernel ((1 - s) / 2) t ∧
    kernel (1 / 2) t - kernel ((1 - s) / 2) t ≤ ((s ^ 2 / 4) * (1 + 2 * s ^ 2)) * weight t := by
  let r := t+1/2
  let x := s^2/(4*r^2)
  have hr : 0 < r := by dsimp [r]; linarith
  have hd : 1 ≤ 4*r^2 := by dsimp [r]; nlinarith [sq_nonneg t]
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxs : x ≤ s^2 := div_le_self (sq_nonneg s) hd
  have hs2 : s^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 1/2+s by linarith [hs.1])]
  have hx1 : 0 < 1-x := by linarith
  have hinv : 1 ≤ 1/(1-x) := (le_div_iff₀ hx1).mpr (by linarith)
  have hinv' : 1/(1-x) ≤ 1+2*s^2 := by
    apply le_trans _ (show 1+2*x ≤ 1+2*s^2 by linarith)
    apply (div_le_iff₀ hx1).mpr
    nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]
  have hgap : kernel (1/2) t - kernel ((1-s)/2) t =
      ((s^2/4)*weight t)*(1/(1-x)) := by
    rw [kernel_formula _ ht,kernel_formula _ ht]
    have hsum : t+(1-(1-s)/2) = r+s/2 := by dsimp [r]; ring
    have hsub : t+(1-s)/2 = r-s/2 := by dsimp [r]; ring
    rw [hsum,hsub,show t+(1-1/2)=r by dsimp [r]; ring]
    change _ = (s^2/4*((t/r)^2/r^2))*(1/(1-x))
    change (t/(1+t)-t/r*(t/r))-(t/(1+t)-t/(r+s/2)*(t/(r-s/2))) = _
    rw [mul_one_div]
    apply (eq_div_iff hx1.ne').mpr
    dsimp only [x]
    have hp : 0 < r+s/2 := by linarith [hs.1]
    have hm : 0 < r-s/2 := by dsimp [r]; linarith [hs.2]
    field_simp [hr.ne',hp.ne',hm.ne']
    ring_nf
    field_simp [show r^2*4-s^2 ≠ 0 by linarith]
    ring
  have hw : 0 ≤ (s^2/4)*weight t := by unfold weight; positivity
  rw [hgap]
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv hw
  · calc _ ≤ ((s^2/4)*weight t)*(1+2*s^2) := mul_le_mul_of_nonneg_left hinv' hw
         _ = _ := by ring

/-- On [0,1/2] the subentropy remainder is nonnegative and bounded by s^4/3. -/
theorem conditional_remainder {s : ℝ} (hs : s ∈ Icc 0 (1 / 2)) :
    0 ≤ conditionalCurve s - s ^ 2 / 6 ∧ conditionalCurve s - s ^ 2 / 6 ≤ s ^ 4 / 3 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hw := integral_ratio_power (1/2 : ℝ) (by norm_num) 2
  have hi : Integrable weight μ := hw.1
  have hv : (∫ t, weight t ∂μ) = 2/3 := by
    change (∫ t in Ioi (0:ℝ), (ratio (1/2) t)^2/(t+1/2)^2) = 2/3
    rw [hw.2]; norm_num
  let gap := fun t => kernel (1/2) t - kernel ((1-s)/2) t
  have h₀ := kernel_integrable (u := 1/2) (by constructor <;> norm_num)
  have h₁ := kernel_integrable (u := (1-s)/2) (by constructor <;> linarith [hs.1,hs.2])
  have hg : Integrable gap μ := h₀.sub h₁
  have hq : (∫ t, gap t ∂μ) = conditionalCurve s := integral_sub h₀ h₁
  have ha : ∀ᵐ t ∂μ, (s^2/4)*weight t ≤ gap t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (kernel_bounds hs ht).1
  have hb : ∀ᵐ t ∂μ, gap t ≤ ((s^2/4)*(1+2*s^2))*weight t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (kernel_bounds hs ht).2
  have hlow := integral_mono_ae (hi.const_mul _) hg ha
  have hupp := integral_mono_ae hg (hi.const_mul _) hb
  rw [hq,integral_const_mul,hv] at hlow hupp
  constructor <;> nlinarith

/-- The error remainder equals e(s)^2, with e(s) at most s^2/2. -/
theorem error_remainder {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 ≤ errorCurve s - s ^ 2 / 4 ∧ errorCurve s - s ^ 2 / 4 ≤ s ^ 4 / 4 := by
  have hr := Real.sq_sqrt (show 0 ≤ 1-s^2 by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 1+s by linarith [hs.1])])
  have hroot := Real.sqrt_nonneg (1-s^2)
  have hroot1 : Real.sqrt (1-s^2) ≤ 1 := by nlinarith [sq_nonneg s]
  have he : 0 ≤ errorCurve s := by dsimp [errorCurve]; linarith
  have he' : errorCurve s ≤ s^2/2 := by
    dsimp [errorCurve]; nlinarith [mul_nonneg hroot (sub_nonneg.mpr hroot1)]
  have hid : errorCurve s-s^2/4 = (errorCurve s)^2 := by dsimp [errorCurve]; nlinarith
  rw [hid]
  have hmul := mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ s^2/2+errorCurve s by positivity)
  exact ⟨sq_nonneg _,by nlinarith⟩

end Papers.arxiv_2611_30220.SmallOverlap
