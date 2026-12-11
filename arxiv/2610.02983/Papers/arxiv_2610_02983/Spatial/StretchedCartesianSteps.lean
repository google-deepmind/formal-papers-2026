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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Adjacent widths on the stretched tensor grids of Remark 6.1. -/
public noncomputable section

open Set

namespace Papers.arxiv_2610_02983.StretchedCartesian

/-- Two neighboring intervals of equal parameter length inside a C² chart.
The derivative hypotheses are required only on the interior of the two-step interval. -/
private theorem adjacent {F D DD : ℝ → ℝ} {a s M c h : ℝ} (hs : 0 < s) (hc : 0 < c) (hM : 0 ≤ M)
    (hF : ContinuousOn F (Icc a (a + s + s)))
    (hD : ∀ x ∈ Ioo a (a + s + s), HasDerivAt F (D x) x)
    (hDD : ∀ x ∈ Ioo a (a + s + s), HasDerivAt D (DD x) x)
    (hbound : ∀ x ∈ Ioo a (a + s + s), |DD x| ≤ M)
    (hlow : ∀ x ∈ Ioo a (a + s + s), c ≤ D x)
    (hmax : F (a + s) - F a ≤ h) :
    |(F (a + s + s) - F (a + s)) - (F (a + s) - F a)| ≤ (2 * M / c ^ 2) * h ^ 2 := by
  have h01 : a < a + s := by linarith
  have h12 : a + s < a + s + s := by linarith
  obtain ⟨x, hx, hFx⟩ := exists_hasDerivAt_eq_slope F D h01
    (hF.mono (Icc_subset_Icc_right h12.le))
    (fun y hy ↦ hD y ⟨hy.1, hy.2.trans h12⟩)
  obtain ⟨y, hy, hFy⟩ := exists_hasDerivAt_eq_slope F D h12
    (hF.mono (Icc_subset_Icc_left h01.le))
    (fun z hz ↦ hD z ⟨h01.trans hz.1, hz.2⟩)
  have hxy : x < y := hx.2.trans hy.1
  have hsub : Icc x y ⊆ Ioo a (a + s + s) := fun z hz ↦
    ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  obtain ⟨z, hz, hDz⟩ := exists_hasDerivAt_eq_slope D DD hxy
    (fun z hz ↦ (hDD z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hDD z (hsub ⟨hz.1.le, hz.2.le⟩))
  have hfirst : F (a + s) - F a = D x * s := by
    rw [show a + s - a = s by ring] at hFx
    exact ((eq_div_iff hs.ne').mp hFx).symm
  have hsecond : F (a + s + s) - F (a + s) = D y * s := by
    rw [show a + s + s - (a+s) = s by ring] at hFy
    exact ((eq_div_iff hs.ne').mp hFy).symm
  have hder : D y - D x = DD z * (y-x) := ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hDz).symm
  have hxs : c * s ≤ h := (mul_le_mul_of_nonneg_right
    (hlow x ⟨hx.1, hx.2.trans h12⟩) hs.le).trans (hfirst ▸ hmax)
  have hsquare := mul_self_le_mul_self (mul_nonneg hc.le hs.le) hxs
  have hdist : y - x ≤ 2 * s := by linarith [hx.1, hy.2]
  have hDDz := hbound z (hsub ⟨hz.1.le, hz.2.le⟩)
  calc
    _ = |DD z| * (y-x) * s := by
      rw [hfirst, hsecond, ← sub_mul, hder, abs_mul, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hxy.le), abs_of_nonneg hs.le]
    _ ≤ M * (2*s) * s := mul_le_mul_of_nonneg_right
      (mul_le_mul hDDz hdist (sub_nonneg.mpr hxy.le) hM) hs.le
    _ ≤ (2 * M / c ^ 2) * h ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
      nlinarith only [mul_le_mul_of_nonneg_left hsquare hM]

/-- Direct application to a chart on the closed unit interval, including the first
and last pairs of intervals. The derivative inequalities only use interior points. -/
private theorem chart_adjacent {F : ℝ → ℝ} {a s M c h : ℝ}
    (hC : ContDiffOn ℝ 2 F (Icc 0 1)) (hs : 0 < s) (hc : 0 < c) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hb : a + s + s ≤ 1)
    (hbound : ∀ x ∈ Ioo 0 1, |deriv (deriv F) x| ≤ M)
    (hlow : ∀ x ∈ Ioo 0 1, c ≤ deriv F x) (hmax : F (a + s) - F a ≤ h) :
    |(F (a+s+s)-F (a+s))-(F (a+s)-F a)| ≤ (2*M/c^2)*h^2 := by
  have hsub : Ioo a (a+s+s) ⊆ Ioo 0 1 := fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  apply adjacent (D := deriv F) (DD := deriv (deriv F)) hs hc hM
    (hC.continuousOn.mono (Icc_subset_Icc ha hb)) _ _
    (fun x hx ↦ hbound x (hsub hx)) (fun x hx ↦ hlow x (hsub hx)) hmax
  · intro x hx
    exact ((hC.contDiffAt (Icc_mem_nhds (hsub hx).1 (hsub hx).2)).differentiableAt
      (by decide)).hasDerivAt
  · intro x hx
    have h1 : ContDiffAt ℝ 1 (deriv F) x :=
      (hC.contDiffAt (Icc_mem_nhds (hsub hx).1 (hsub hx).2)).derivWithin (by norm_num)
    exact h1.differentiableAt_one.hasDerivAt

/-- The width of the j-th cell on the axis with nodes F(j/N). -/
@[expose] def step (F : ℝ → ℝ) (N j : ℕ) : ℝ := F ((j+1:ℕ)/(N:ℝ)) - F ((j:ℝ)/N)

/-- A fixed C² chart supplies a single quadratic adjacent-width bound at every refinement.
It includes pairs of cells meeting either endpoint of the parameter interval. -/
theorem adjacent_step_bound {F : ℝ → ℝ} {c : ℝ} (hC : ContDiffOn ℝ 2 F (Icc 0 1))
    (hc : 0 < c) (hlow : ∀ x ∈ Ioo 0 1, c ≤ deriv F x) :
    ∃ K ≥ (0:ℝ), ∀ N j : ℕ, j+2 ≤ N →
      |step F N (j+1)-step F N j| ≤ K*(step F N j)^2 := by
  have hu := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)
  have hcont := (hC.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hu).abs
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont
  let M := |iteratedDerivWithin 2 F (Icc 0 1) z|
  have hM : 0 ≤ M := abs_nonneg _
  have hb (x : ℝ) (hx : x ∈ Ioo 0 1) : |deriv (deriv F) x| ≤ M := by
    have hcx := hC.contDiffAt (Icc_mem_nhds hx.1 hx.2)
    have h := hz (show x ∈ Icc 0 1 from ⟨hx.1.le, hx.2.le⟩)
    change |iteratedDerivWithin 2 F (Icc 0 1) x| ≤ M at h
    simpa only [iteratedDerivWithin_eq_iteratedDeriv hu hcx ⟨hx.1.le, hx.2.le⟩,
      iteratedDeriv_succ, iteratedDeriv_zero] using h
  refine ⟨2*M/c^2, by positivity, ?_⟩
  intro N j hj
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : (j:ℝ)/N + 1/N = (j+1:ℕ)/(N:ℝ) := by push_cast; ring
  have h2 : (j:ℝ)/N + 1/N + 1/N = (j+1+1:ℕ)/(N:ℝ) := by push_cast; ring
  have hend : (j:ℝ)/N + 1/N + 1/N ≤ 1 := by
    rw [h2, div_le_one hN]
    exact_mod_cast hj
  have h := chart_adjacent (a := (j:ℝ)/N) (s := 1/N) hC (by positivity) hc hM
    (by positivity) hend hb hlow (le_refl _)
  rw [h2, h1] at h
  exact h

/-- The lower derivative bound controls every physical cell width. -/
theorem step_lower {F : ℝ → ℝ} {c : ℝ} (hC : ContDiffOn ℝ 2 F (Icc 0 1))
    (hlow : ∀ x ∈ Ioo 0 1, c ≤ deriv F x) {N j : ℕ} (hj : j < N) :
    c / N ≤ step F N j := by
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) ≤ (j:ℝ)/N := by positivity
  have hb : ((j+1:ℕ):ℝ)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hj)
  have hab : (j:ℝ)/N < ((j+1:ℕ):ℝ)/N := by gcongr; exact_mod_cast Nat.lt_succ_self j
  have hin {x : ℝ} (hx : x ∈ Ioo ((j:ℝ)/N) (((j+1:ℕ):ℝ)/N)) : x ∈ Ioo 0 1 :=
    ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope F (deriv F) hab
    (hC.continuousOn.mono (Icc_subset_Icc ha hb))
    (fun x hx ↦ ((hC.contDiffAt (Icc_mem_nhds (hin hx).1 (hin hx).2)).differentiableAt
      (by decide)).hasDerivAt)
  have hwidth : ((j+1:ℕ):ℝ)/N - (j:ℝ)/N = 1/N := by push_cast; ring
  rw [hwidth] at he
  have hstep := (eq_div_iff (one_div_ne_zero hN.ne')).mp he
  calc
    c/N = c*(1/N) := by ring
    _ ≤ deriv F x*(1/N) := mul_le_mul_of_nonneg_right (hlow x (hin hx)) (by positivity)
    _ = _ := hstep

/-- The adjacent-step contrast, normalized by the sum of both widths, is uniformly O(h). -/
theorem adjacent_step_relative {F : ℝ → ℝ} {c : ℝ} (hC : ContDiffOn ℝ 2 F (Icc 0 1))
    (hc : 0 < c) (hlow : ∀ x ∈ Ioo 0 1, c ≤ deriv F x) :
    ∃ K ≥ (0:ℝ), ∀ N j : ℕ, j+2 ≤ N → ∀ h : ℝ, step F N j ≤ h →
      |step F N (j+1)-step F N j| / (step F N (j+1)+step F N j) ≤ K*h := by
  obtain ⟨K, hK, hbound⟩ := adjacent_step_bound hC hc hlow
  refine ⟨K, hK, ?_⟩
  intro N j hj h hmax
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpos (i : ℕ) (hi : i < N) : 0 < step F N i :=
    (div_pos hc hN).trans_le (step_lower hC hlow hi)
  have hleft := hpos j (by omega)
  have hright := hpos (j+1) (by omega)
  apply (div_le_iff₀ (add_pos hright hleft)).2
  calc
    _ ≤ K*(step F N j)^2 := hbound N j hj
    _ = (K*step F N j)*step F N j := by ring
    _ ≤ (K*h)*(step F N (j+1)+step F N j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmax hK) (le_add_of_nonneg_left hright.le)
        hleft.le (mul_nonneg hK (hleft.le.trans hmax))

end Papers.arxiv_2610_02983.StretchedCartesian
