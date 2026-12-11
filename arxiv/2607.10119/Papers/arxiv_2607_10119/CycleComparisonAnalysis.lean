module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic estimates for pinned-cycle comparison

The dilution estimate for the entropy integrand in Claim 4.9, and the
monotonicity of the comparison weight used in Claim 4.10.
-/

namespace Papers.arxiv_2607_10119

public section

open InformationTheory Set
open scoped BigOperators

private theorem klFun_one_sub_lt_sq {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    klFun (1 - t) < t ^ 2 := by
  have h : 0 < 1 - t := sub_pos.mpr ht'
  have hl := Real.log_lt_sub_one_of_pos h (by linarith)
  have hm := mul_lt_mul_of_pos_left hl h
  rw [klFun_apply]
  nlinarith

private theorem klFun_one_sub_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < klFun (1 - t) := by
  have h : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
  exact lt_of_le_of_ne (klFun_nonneg h) (fun he ↦ by
    have := (klFun_eq_zero_iff h).mp he.symm
    linarith)

/-- Claim 4.9. The entropy integrand under dilution from its mean-one value. -/
theorem klFun_dilution {t x : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hx : 0 ≤ x) :
    klFun (1 + t * (x - 1)) ≥ klFun (1 - t) * klFun x := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · simp [klFun_one]
  rcases ht₁.eq_or_lt with rfl | ht₁
  · simp only [one_mul, sub_self, klFun_zero]
    rw [show 1 + (x - 1) = x by ring]
  let a := klFun (1 - t)
  let u := fun y : ℝ ↦ 1 - t + t * y
  let g := fun y : ℝ ↦ klFun (u y) - a * klFun y
  let g' := fun y : ℝ ↦ t * Real.log (u y) - a * Real.log y
  let g'' := fun y : ℝ ↦ t ^ 2 / u y - a / y
  have ha : 0 < a := klFun_one_sub_pos ht₀ ht₁
  have ha' : a < t ^ 2 := klFun_one_sub_lt_sq ht₀ ht₁
  have hta : 0 < t * (t - a) := by
    have htSq : t ^ 2 < t := by nlinarith
    exact mul_pos ht₀ (sub_pos.mpr (ha'.trans htSq))
  let z := a * (1 - t) / (t * (t - a))
  have hz₀ : 0 < z := div_pos (mul_pos ha (sub_pos.mpr ht₁)) hta
  have hz₁ : z < 1 := (div_lt_iff₀ hta).mpr (by nlinarith)
  have hz : t * (t - a) * z = a * (1 - t) := by
    dsimp [z]
    exact mul_div_cancel₀ _ hta.ne'
  have hu (y : ℝ) (hy : 0 < y) : 0 < u y := by
    dsimp [u]
    exact add_pos (sub_pos.mpr ht₁) (mul_pos ht₀ hy)
  have hdu (y : ℝ) : HasDerivAt u t y := by
    have h := (hasDerivAt_const y (1 - t)).add ((hasDerivAt_id y).const_mul t)
    change HasDerivAt u (0 + t * 1) y at h
    simpa only [zero_add, mul_one] using h
  have hdg (y : ℝ) (hy : 0 < y) : HasDerivAt g (g' y) y := by
    have h := ((hasDerivAt_klFun (hu y hy).ne').comp y (hdu y)).sub
      ((hasDerivAt_klFun hy.ne').const_mul a)
    change HasDerivAt g (Real.log (u y) * t - a * Real.log y) y at h
    simpa only [g', mul_comm (Real.log (u y))] using h
  have hdg' (y : ℝ) (hy : 0 < y) : HasDerivAt g' (g'' y) y := by
    have h := (((Real.hasDerivAt_log (hu y hy).ne').comp y (hdu y)).const_mul t).sub
      ((Real.hasDerivAt_log hy.ne').const_mul a)
    change HasDerivAt g' (t * ((u y)⁻¹ * t) - a * y⁻¹) y at h
    convert h using 1
    simp only [g'', div_eq_mul_inv, pow_two]
    ring
  have hg₂ (y : ℝ) (hy : 0 < y) :
      g'' y = (t * (t - a) * y - a * (1 - t)) / (y * u y) := by
    dsimp [g'']
    field_simp [hy.ne', (hu y hy).ne']
    simp only [u]
    ring
  have hg₀ : g 0 = 0 := by simp [g, u, a, klFun_zero]
  have hg₁ : g 1 = 0 := by
    simp [g, u, sub_add_cancel, klFun_one]
  have hdg₁ : HasDerivAt g 0 1 := by
    simpa [g', u, sub_add_cancel] using hdg 1 zero_lt_one
  have hcont : Continuous g := by dsimp [g, u]; fun_prop
  have hv : ConvexOn ℝ (Ici z) g :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici z) hcont.continuousOn
      (fun y hy ↦ (hdg y (hz₀.trans (by simpa using hy))).hasDerivWithinAt)
      (fun y hy ↦ (hdg' y (hz₀.trans (by simpa using hy))).hasDerivWithinAt)
      (fun y hy ↦ by
        have hzy : z ≤ y := le_of_lt (by simpa using hy)
        have hy' : 0 < y := hz₀.trans_le hzy
        rw [hg₂ y hy', ← hz]
        exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hzy hta.le))
          (mul_nonneg hy'.le (hu y hy').le))
  have hmin : IsMinOn g (Ici z) 1 :=
    hv.isMinOn_of_rightDeriv_eq_zero (by simpa using hz₁)
      (hdg₁.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1))
  have htarget : 0 ≤ g x := by
    by_cases hxz : z ≤ x
    · simpa only [hg₁] using (show g 1 ≤ g x from hmin hxz)
    · have hc : ConcaveOn ℝ (Icc 0 z) g :=
        concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 z) hcont.continuousOn
          (fun y hy ↦ (hdg y (show y ∈ Ioo 0 z by simpa using hy).1).hasDerivWithinAt)
          (fun y hy ↦ (hdg' y (show y ∈ Ioo 0 z by simpa using hy).1).hasDerivWithinAt)
          (fun y hy ↦ by
            have hy' : y ∈ Ioo 0 z := by simpa using hy
            rw [hg₂ y hy'.1, ← hz]
            exact div_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hy'.2.le hta.le))
              (mul_nonneg hy'.1.le (hu y hy'.1).le))
      have hxz' : x ≤ z := (lt_of_not_ge hxz).le
      have hratio : 0 ≤ x / z := div_nonneg hx hz₀.le
      have hratio' : x / z ≤ 1 := (div_le_iff₀ hz₀).mpr (by simpa using hxz')
      have hline := hc.2 (show 0 ∈ Icc 0 z from ⟨le_rfl, hz₀.le⟩)
        (show z ∈ Icc 0 z from ⟨hz₀.le, le_rfl⟩) (sub_nonneg.mpr hratio') hratio
        (sub_add_cancel 1 (x / z))
      have hgz : 0 ≤ g z := by simpa only [hg₁] using (show g 1 ≤ g z from hmin le_rfl)
      have hcombo : (1 - x / z) • (0 : ℝ) + (x / z) • z = x := by
        simp [div_mul_cancel₀ _ hz₀.ne']
      rw [hcombo, hg₀, smul_zero, zero_add, smul_eq_mul] at hline
      exact (mul_nonneg hratio hgz).trans hline
  have hu_eq : u x = 1 + t * (x - 1) := by dsimp [u]; ring
  exact sub_nonneg.mp (by simpa only [g, a, hu_eq] using htarget)

/-- The comparison weight in equation (20), with the value zero at zero. -/
@[expose] noncomputable def cycleComparisonWeight (t : ℝ) : ℝ :=
  if t = 0 then 0 else klFun (1 - t) / t

theorem mul_cycleComparisonWeight (t : ℝ) :
    t * cycleComparisonWeight t = klFun (1 - t) := by
  by_cases ht : t = 0
  · simp [cycleComparisonWeight, ht, klFun_one]
  · rw [cycleComparisonWeight, ite_eq_right ht]
    field_simp

theorem cycleComparisonWeight_one : cycleComparisonWeight 1 = 1 := by
  norm_num [cycleComparisonWeight, klFun_zero]

theorem cycleComparisonWeight_half : cycleComparisonWeight (1 / 2) = 1 - Real.log 2 := by
  rw [cycleComparisonWeight, ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  norm_num only [klFun_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div,
    one_ne_zero, show (2 : ℝ) ≠ 0 by norm_num, Real.log_one]
  ring

/-- The weight is monotone on the unit interval by convexity of the entropy integrand. -/
theorem monotoneOn_cycleComparisonWeight : MonotoneOn cycleComparisonWeight (Icc 0 1) := by
  intro s hs t ht hst
  rcases hs.1.eq_or_lt with rfl | hs₀
  · rw [cycleComparisonWeight, ite_eq_left rfl]
    by_cases h : t = 0
    · simp [cycleComparisonWeight, h]
    · rw [cycleComparisonWeight, ite_eq_right h]
      exact div_nonneg (klFun_nonneg (sub_nonneg.mpr ht.2)) ht.1
  have ht₀ := hs₀.trans_le hst
  have ha : 0 ≤ s / t := div_nonneg hs₀.le ht₀.le
  have hb : s / t ≤ 1 := (div_le_iff₀ ht₀).mpr (by simpa using hst)
  have hcv := convexOn_klFun.2 (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
    (show 1 - t ∈ Ici 0 from sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb) ha
    (sub_add_cancel 1 (s / t))
  have hline : (1 - s / t) • (1 : ℝ) + (s / t) • (1 - t) = 1 - s := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hline, klFun_one, smul_zero, zero_add, smul_eq_mul] at hcv
  rw [cycleComparisonWeight, ite_eq_right hs₀.ne', cycleComparisonWeight,
    ite_eq_right ht₀.ne', div_le_iff₀ hs₀]
  convert hcv using 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The residual comparison weight is bounded by log 2 times the fraction of
deleted edges without a revealed endpoint, as used in Claim 4.10. -/
theorem cycleComparisonWeight_average_bound {E : Type*} [Fintype E] [Nonempty E]
    (incident : Finset E) (w : E → ℝ)
    (hincident : ∀ e ∈ incident, w e = 1)
    (hlower : ∀ e, 1 / 2 ≤ w e) (hupper : ∀ e, w e ≤ 1) :
    1 - (∑ e, cycleComparisonWeight (w e)) / (Fintype.card E : ℝ) ≤
      (1 - incident.card / (Fintype.card E : ℝ)) * Real.log 2 := by
  classical
  have hpoint (e : E) : 1 - cycleComparisonWeight (w e) ≤
      Real.log 2 - (if e ∈ incident then Real.log 2 else 0) := by
    by_cases he : e ∈ incident
    · rw [hincident e he, cycleComparisonWeight_one, ite_eq_left he, sub_self, sub_self]
    · have h := monotoneOn_cycleComparisonWeight
        (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
        (show w e ∈ Icc 0 1 from ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hlower e), hupper e⟩)
        (hlower e)
      rw [cycleComparisonWeight_half] at h
      rw [ite_eq_right he, sub_zero]
      linarith
  have hcardSum : (∑ e : E, if e ∈ incident then Real.log 2 else 0) =
      incident.card * Real.log 2 := by
    rw [← Finset.sum_filter]
    simp
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset E)) fun e _ ↦ hpoint e
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hcardSum] at hs
  have hn : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs' := div_le_div_of_nonneg_right hs hn.le
  convert hs' using 1 <;> field_simp [hn.ne']

end

end Papers.arxiv_2607_10119
