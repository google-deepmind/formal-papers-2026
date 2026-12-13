/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   A sharp free-time criterion for Euler ejections (v1, December 2026).
   Ryan Duff, research direction. AI-assisted research, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/euler-ejections-v1
   Source text licensed where applicable under CC BY 4.0, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: AI-generated Lean formalization and package adaptation.
   Adapted from flyryan/three-body-lean, aec71ef. See README.md for provenance.
   No endorsement implied.
-/

public import Papers.EulerEjections.Orbit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A sharp compact test

The zero extension of the half-wave is absolutely continuous. The velocity has
jumps at two times, a null set. No smoothing or density theorem is needed.
-/
public section
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace Papers.EulerEjections

/-- Logarithmic sine test with square-root envelope. -/
@[expose] def wave (a k t : ℝ) := √t * sin (k*log (t/a))
/-- Derivative of the test wave at positive times. -/
@[expose] def waveD (a k t : ℝ) :=
  (sin (k*log (t/a))/2 + k*cos (k*log (t/a))) / √t
/-- Inverse-square coefficient in the wave equation. -/
@[expose] def mu (k : ℝ) := 1/4 + k^2

lemma wave_phase {a t : ℝ} (k : ℝ) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun x => k*log (x/a)) (k/t) t := by
  convert! ((((hasDerivAt_id' t).div_const a).log (div_pos ht ha).ne').const_mul k) using 1
  field_simp

lemma wave_deriv {a t : ℝ} (k : ℝ) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (wave a k) (waveD a k t) t := by
  have hr := sqrt_pos.mpr ht
  convert! (hasDerivAt_sqrt ht.ne').mul (wave_phase k ha ht).sin using 1
  unfold waveD
  field_simp
  nlinarith only [congrArg (fun x => x * k * cos (k * log (t / a))) (sq_sqrt ht.le)]

lemma wave_second {a t : ℝ} (k : ℝ) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (waveD a k) (-mu k / t^2 * wave a k t) t := by
  have hr := sqrt_pos.mpr ht
  have hp := wave_phase k ha ht
  have hd := ((hp.sin.div_const 2).add (hp.cos.const_mul k)).div
    (hasDerivAt_sqrt ht.ne') hr.ne'
  convert! hd using 1
  unfold mu wave
  simp only [Pi.add_apply]
  field_simp
  ring_nf
  simp only [sq_sqrt ht.le, show √t ^ 4 = t ^ 2 by rw [show (4:ℕ) = 2*2 by rfl,
      pow_mul, sq_sqrt ht.le]]
  ring

/-- A real Dirichlet eigenfunction for the inverse-square weight. -/
structure Test (a b m : ℝ) where
  left : 0 < a
  span : a < b
  /-- Dirichlet test function on the chosen interval. -/
  f : ℝ → ℝ
  /-- Derivative of the test function on the interval. -/
  g : ℝ → ℝ
  smooth : ContDiffOn ℝ 1 f (Icc a b)
  first : ∀ t ∈ Icc a b, HasDerivAt f (g t) t
  second : ∀ t ∈ Icc a b, HasDerivAt g (-m/t^2 * f t) t
  fa : f a = 0
  fb : f b = 0
  positive : ∀ t ∈ Ioo a b, 0 < f t

theorem test_exists {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    ∃ a, Nonempty (Test a b (mu k)) := by
  let a := b / exp (π/k)
  have ha : 0 < a := div_pos hb (exp_pos _)
  have hab : a < b := div_lt_self hb (Real.one_lt_exp_iff.mpr (div_pos pi_pos hk))
  have htop : k * log (b/a) = π := by
    unfold a
    rw [div_div_cancel₀ hb.ne', log_exp]
    field_simp
  refine ⟨a, ⟨⟨ha,hab,wave a k,waveD a k,?_,fun t ht => wave_deriv k ha (ha.trans_le ht.1),
    fun t ht => wave_second k ha (ha.trans_le ht.1),?_,?_,?_⟩⟩⟩
  · have hi : ContDiffOn ℝ 1 (fun t : ℝ => t) (Icc a b) := contDiffOn_id
    exact (hi.sqrt (fun t ht => (ha.trans_le ht.1).ne')).mul
      (contDiffOn_const.mul ((hi.div_const a).log (fun t ht =>
        (div_pos (ha.trans_le ht.1) ha).ne'))).sin
  · simp [wave, div_self ha.ne']
  · simp [wave, htop]
  · intro t ht
    have hp := ha.trans ht.1
    apply mul_pos (sqrt_pos.mpr hp)
    apply sin_pos_of_pos_of_lt_pi (mul_pos hk (log_pos ((one_lt_div ha).mpr ht.1)))
    exact (mul_lt_mul_of_pos_left
      (log_lt_log (div_pos hp ha) ((div_lt_div_iff_of_pos_right ha).mpr ht.2)) hk).trans_eq htop

namespace Test

variable {a b m : ℝ} (W : Test a b m)

/-- Test function extended by zero outside the interval. -/
@[expose] def F := (Ioc a b).indicator W.f
/-- Derivative representative for the zero extension. -/
@[expose] def G := (Ioc a b).indicator W.g

lemma fcont : ContinuousOn W.f (Icc a b) := W.smooth.continuousOn

lemma gcont : ContinuousOn W.g (Icc a b) :=
  fun t ht => (W.second t ht).continuousAt.continuousWithinAt

lemma ac (T : ℝ) : AbsolutelyContinuousOnInterval W.F 0 T := by
  let p (t : ℝ) := min (max t a) b
  have hl : LipschitzWith 1 p := (LipschitzWith.id.max_const a).min_const b
  have hp : MapsTo p (uIcc 0 T) (Icc a b) :=
    fun t _ => ⟨le_min (le_max_right _ _) W.span.le, min_le_right _ _⟩
  apply (ac_compact W.smooth hl.lipschitzOnWith.absolutelyContinuousOnInterval hp).congr
  intro t _
  by_cases ha : t ≤ a
  · rw [F, indicator_of_notMem (show t ∉ Ioc a b from fun h => ha.not_gt h.1)]
    simp [p, max_eq_right ha, min_eq_left W.span.le, W.fa]
  by_cases hb : b < t
  · rw [F, indicator_of_notMem (show t ∉ Ioc a b from fun h => hb.not_ge h.2)]
    simp [p, max_eq_left (le_of_not_ge ha), min_eq_right hb.le, W.fb]
  rw [F, indicator_of_mem (show t ∈ Ioc a b from ⟨lt_of_not_ge ha, le_of_not_gt hb⟩)]
  simp [p, max_eq_left (le_of_not_ge ha), min_eq_left (le_of_not_gt hb)]

lemma ae_deriv : ∀ᵐ t ∂volume, HasDerivAt W.F (W.G t) t := by
  have nh (x : ℝ) : ∀ᵐ t ∂volume, t ≠ x := by simp [ae_iff]
  filter_upwards [nh a, nh b] with t hta htb
  rcases lt_or_gt_of_ne hta with h|h
  · have h0 : W.F =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with s hs
      exact indicator_of_notMem (show s ∉ Ioc a b from fun h' => (not_lt_of_ge hs.le) h'.1) W.f
    rw [G, indicator_of_notMem (show t ∉ Ioc a b from fun h' => (not_lt_of_ge h.le) h'.1)]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq h0
  rcases lt_or_gt_of_ne htb with h'|h'
  · have h1 : W.F =ᶠ[𝓝 t] W.f := by
      filter_upwards [Ioo_mem_nhds h h'] with s hs
      exact indicator_of_mem (show s ∈ Ioc a b from ⟨hs.1,hs.2.le⟩) W.f
    rw [G, indicator_of_mem (show t ∈ Ioc a b from ⟨h,h'.le⟩)]
    exact (W.first t ⟨h.le,h'.le⟩).congr_of_eventuallyEq h1
  · have h0 : W.F =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h'] with s hs
      exact indicator_of_notMem (show s ∉ Ioc a b from fun h'' => hs.not_ge h''.2) W.f
    rw [G, indicator_of_notMem (show t ∉ Ioc a b from fun h'' => h'.not_ge h''.2)]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq h0

/-- The strict negative integral used for a nonlinear perturbation. -/
lemma negative {q : ℝ → ℝ} (hc : ContinuousOn q (Icc a b))
    (hq : ∀ t ∈ Icc a b, m / t ^ 2 < q t) :
    (∫ t in a..b, (W.g t^2 - q t * W.f t^2)) < 0 := by
  let R (t : ℝ) := W.g t^2 - m/t^2 * W.f t^2
  have hq' : ContinuousOn (fun t => m/t^2) (Icc a b) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
    exact fun t ht => pow_ne_zero _ (W.left.trans_le ht.1).ne'
  have hr : ContinuousOn R (Icc a b) :=
    (W.gcont.pow 2).sub (hq'.mul (W.fcont.pow 2))
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (W.f * W.g) (R t) t := by
    convert! (W.first t ht).mul (W.second t ht) using 1
    unfold R
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le W.span.le
    (W.fcont.mul W.gcont) (fun t ht => hd t (Ioo_subset_Icc_self ht))
    (hr.intervalIntegrable_of_Icc W.span.le (μ := volume))
  simp only [Pi.mul_apply, W.fa, W.fb, zero_mul, sub_zero] at hi
  refine lt_of_lt_of_eq ?_ hi
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt W.span
    ((W.gcont.pow 2).sub (hc.mul (W.fcont.pow 2))) hr
  · intro t ht
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hq t ⟨ht.1.le,ht.2⟩).le
      (sq_nonneg _)) _
  · obtain ⟨t,ht,hb⟩ := exists_between W.span
    have htc : t ∈ Icc a b := ⟨ht.le,hb.le⟩
    exact ⟨t,htc, sub_lt_sub_left (mul_lt_mul_of_pos_right (hq t htc)
      (sq_pos_of_pos (W.positive t ⟨ht,hb⟩))) _⟩

end Test
end Papers.EulerEjections
