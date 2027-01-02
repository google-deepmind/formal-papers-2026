/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalDysonScalar
import Mathlib.Tactic

/-! # Two trial coordinates for the squared spectral parameter -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open SphericalPath

private theorem marginal_sum_pos {γ l w : ℝ} (hγ : 0 < γ) (hl : 0 < l) (hw : 0 ≤ w) :
    0 < w + z γ l w := by
  obtain ⟨_, hroot, hprod⟩ := scalar_root_spec hγ hl hw
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hroot
  exact pos_of_mul_pos_right (hprod.symm ▸ mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)) hl.le

private theorem root_nonpos_of_ratio {γ l w : ℝ} (h : γ ≤ l*w) : z γ l w ≤ 0 := by
  have hs : 1+γ+l ≤ Real.sqrt ((1+γ+l)^2 - 4*γ + 4*l*w) :=
    Real.le_sqrt_of_sq_le (by linarith only [h])
  change (1+γ+l - Real.sqrt ((1+γ+l)^2 - 4*γ + 4*l*w))/2 ≤ 0
  linarith only [hs]

/-- At the larger aspect ratio divided by the smaller penalty, both smaller quadratic
roots are nonpositive, so the squared spectral level is at most w/(1+w). -/
theorem scalarSpectralSq_ratio_trial_le {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) :
    scalarSpectralSq g k x y (max g k / min x y) ≤ max g k / (max g k + min x y) := by
  let G := max g k
  let l := min x y
  let w := G/l
  have hG : 0 < G := hg.trans_le (le_max_left ..)
  have hl : 0 < l := lt_min hx hy
  have hw : 0 < w := div_pos hG hl
  have hlw : l*w = G := by dsimp only [w]; field_simp
  have hsum {γ a : ℝ} (hγ : γ ≤ G) (ha : l ≤ a) : w + z γ a w ≤ w := by
    have h : γ ≤ a*w := hγ.trans (hlw ▸ mul_le_mul_of_nonneg_right ha hw.le)
    linarith only [root_nonpos_of_ratio h]
  change (w+z g x w)*(w+z k y w)/(w*(1+w)) ≤ G/(G+l)
  calc
    _ ≤ w*w / (w*(1+w)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (hsum (le_max_left ..) (min_le_left ..))
        (hsum (le_max_right ..) (min_le_right ..)) (marginal_sum_pos hk hy hw.le).le hw.le
    _ = w/(1+w) := by field_simp
    _ = G/(G+l) := by dsimp only [w]; field_simp; ring

/-- At w=1, the marginal equation bounds each numerator factor by
twice the corresponding aspect ratio plus two, divided by its penalty. -/
theorem scalarSpectralSq_one_trial_le {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) :
    scalarSpectralSq g k x y 1 ≤ (2*(max g k+1)/min x y)^2 := by
  let G := max g k
  let l := min x y
  let U := 2*(G+1)/l
  have hG : 0 < G := hg.trans_le (le_max_left ..)
  have hl : 0 < l := lt_min hx hy
  have hU : 0 < U := by dsimp [U]; positivity
  have hsum {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hle : γ ≤ G) (hal : l ≤ a) :
      1 + z γ a 1 ≤ U := by
    obtain ⟨_, hr, heq⟩ := scalar_root_spec hγ ha (show (0 : ℝ) ≤ 1 by norm_num)
    have hpos := marginal_sum_pos hγ ha (show (0 : ℝ) ≤ 1 by norm_num)
    have hz₁ : z γ a 1 < 1 := (lt_min_iff.mp hr).1
    have hprod : (γ - z γ a 1)*(1-z γ a 1) ≤ (G+1)*2 :=
      mul_le_mul (by linarith only [hle,hpos]) (by linarith only [hpos])
        (sub_nonneg.mpr hz₁.le) (by positivity)
    apply (le_div_iff₀ hl).mpr
    calc
      (1+z γ a 1)*l ≤ (1+z γ a 1)*a := mul_le_mul_of_nonneg_left hal hpos.le
      _ = (γ - z γ a 1)*(1 - z γ a 1) := (mul_comm ..).trans heq
      _ ≤ 2*(G+1) := hprod.trans_eq (mul_comm _ _)
  have hboth := mul_le_mul (hsum hg hx (le_max_left ..) (min_le_left ..))
    (hsum hk hy (le_max_right ..) (min_le_right ..))
    (marginal_sum_pos hk hy (show (0 : ℝ) ≤ 1 by norm_num)).le hU.le
  change (1+z g x 1)*(1+z k y 1)/(1*(1+1)) ≤ U^2
  nlinarith only [hboth,sq_nonneg U]

end Papers.arxiv_2612_50207.SphericalDesign
