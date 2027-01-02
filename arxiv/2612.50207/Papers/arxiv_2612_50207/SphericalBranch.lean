/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPathCertificate
import Mathlib.Tactic

/-! # Stability from zero to the spherical comparison point

The smaller quadratic root decreases in w. A comparison of two rational
functions then propagates positive definiteness back from the certified point.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalPath
open Matrix Set

theorem z_antitone {γ l : ℝ} (hl : 0 ≤ l) : Antitone (z γ l) := by
  intro u v huv
  unfold z
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sub_le_sub_left (Real.sqrt_le_sqrt _) _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left huv (by positivity))

theorem z_lt_gamma {γ l w : ℝ} (hg : 0 < γ) (hl : 0 < l) (hw : 0 ≤ w) :
    z γ l w < γ := by
  apply (z_antitone hl.le hw).trans_lt
  unfold z
  have h : (1-γ+l)^2 < (1+γ+l)^2-4*γ+4*l*0 := by nlinarith [mul_pos hg hl]
  linarith only [Real.lt_sqrt_of_sq_lt h]

theorem diag_pos {γ x y : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hx : x ≤ y)
    (hy : y < γ) (hd : 0 < γ-x^2) : 0 < γ-y^2 := by
  by_cases h : y ≤ 0
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ -x-y by linarith)]
  · nlinarith [mul_pos (sub_pos.mpr hy) (show 0 < γ+y by linarith),
      mul_pos hg (sub_pos.mpr hg')]

/-- Contribution from one view to the stability ratio. -/
noncomputable def factor (γ x : ℝ) := (1-x)^2/(γ-x^2)

theorem factor_le {γ x y : ℝ} (hxy : x ≤ y) (hy : y < γ) (hg : γ < 1)
    (hx₀ : 0 < γ-x^2) (hy₀ : 0 < γ-y^2) : factor γ y ≤ factor γ x := by
  apply (div_le_div_iff₀ hy₀ hx₀).mpr
  have h : 0 ≤ (γ-x)*(1-y)+(γ-y)*(1-x) := by
    apply add_nonneg <;> apply mul_nonneg <;> linarith
  have hh := mul_nonneg (sub_nonneg.mpr hxy) h
  linarith only [hh, show (1-x)^2*(γ-y^2)-(1-y)^2*(γ-x^2) =
    (y-x)*((γ-x)*(1-y)+(γ-y)*(1-x)) by ring]

/-- Ratio used to check stability along the spherical penalty path. -/
noncomputable def ratio (w x y : ℝ) := (w/(1+w))^2 * factor (1/5) x * factor (3/5) y

theorem ratio_lt_iff {w x y : ℝ} (hx : 0 < 1/5-x^2) (hy : 0 < 3/5-y^2) :
    ratio w x y < 1 ↔ 0 < (1/5-x^2)*(3/5-y^2) - (w/(1+w)*(1-x)*(1-y))^2 := by
  unfold ratio factor
  rw [show (w/(1+w))^2*((1-x)^2/(1/5-x^2))*((1-y)^2/(3/5-y^2)) =
      (w/(1+w)*(1-x)*(1-y))^2/((1/5-x^2)*(3/5-y^2)) by simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring,
    div_lt_iff₀ (mul_pos hx hy), one_mul]
  exact sub_pos.symm

/-- Stability persists on the entire segment from zero to the witness. In particular
a positive edge parameter where the stability determinant vanishes is beyond it. -/
theorem det_pos_before_witness {t w : ℝ} (ht : t ∈ Icc (1/10 : ℝ) 3)
    (hw : 0 ≤ w) (hle : w ≤ witness t) : 0 < (stabilityAt t w).det := by
  let u := witness t
  let x := z (1/5) (penalty t).1
  let y := z (3/5) (penalty t).2
  have ht₀ : 0 < t := by linarith [ht.1]
  have hp : 0 < (penalty t).1 ∧ 0 < (penalty t).2 := by unfold penalty; dsimp; constructor <;> positivity
  obtain ⟨h₁,h₂,h₃,_⟩ := path_bounds ht
  have hxu : 0 < 1/5-(x u)^2 := lt_trans (by norm_num : (0:ℝ) < 1696/10000) h₁
  have hyu : 0 < 3/5-(y u)^2 := lt_trans (by norm_num : (0:ℝ) < 3957/10000) h₂
  have hx : x u ≤ x w := z_antitone hp.1.le hle
  have hy : y u ≤ y w := z_antitone hp.2.le hle
  have hx' : x w < 1/5 := z_lt_gamma (by norm_num) hp.1 hw
  have hy' : y w < 3/5 := z_lt_gamma (by norm_num) hp.2 hw
  have hxd := diag_pos (by norm_num) (by norm_num) hx hx' hxu
  have hyd := diag_pos (by norm_num) (by norm_num) hy hy' hyu
  have hf₁ := factor_le hx hx' (by norm_num) hxu hxd
  have hf₂ := factor_le hy hy' (by norm_num) hyu hyd
  have hwu : 0 ≤ u := hw.trans hle
  have hfrac : w/(1+w) ≤ u/(1+u) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith only [hle, show w*(1+u)-u*(1+w) = w-u by ring]
  have hf : ratio w (x w) (y w) ≤ ratio u (x u) (y u) := by
    unfold ratio
    have hx₀ : 0 ≤ factor (1/5) (x w) := div_nonneg (sq_nonneg _) hxd.le
    have hy₀ : 0 ≤ factor (3/5) (y w) := div_nonneg (sq_nonneg _) hyd.le
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hfrac 2) hf₁ hx₀ (sq_nonneg _))
      hf₂ hy₀ (mul_nonneg (sq_nonneg _) (hx₀.trans hf₁))
  have identity (v : ℝ) : (stabilityAt t v).det =
      (1/5-(x v)^2)*(3/5-(y v)^2) - (v/(1+v)*(1-x v)*(1-y v))^2 := by
    simp [stabilityAt, Matrix.det_fin_two, x, y, sq]
  have hend : 0 < (stabilityAt t u).det := lt_trans (by norm_num : (0:ℝ) < 72/10000) h₃
  rw [identity] at hend ⊢
  exact (ratio_lt_iff hxd hyd).mp (hf.trans_lt ((ratio_lt_iff hxu hyu).mpr hend))

/-- If the positive physical edge is a zero of the stability determinant, it
lies strictly beyond the comparison point. -/
theorem witness_lt_edge {t e : ℝ} (ht : t ∈ Icc (1/10 : ℝ) 3) (he : 0 < e)
    (hzero : (stabilityAt t e).det = 0) : witness t < e :=
  lt_of_not_ge fun h ↦ (det_pos_before_witness ht he.le h).ne' hzero

/-- The critical squared signal is strictly decreasing for positive w. -/
theorem criticalAt_strictAnti {t : ℝ} (ht : t ∈ Icc (1/10 : ℝ) 3) :
    StrictAntiOn (criticalAt t) (Ioi 0) := by
  intro u hu v hv huv
  change 0 < u at hu
  change 0 < v at hv
  have ht₀ : 0 < t := by linarith [ht.1]
  have hp : 0 < (penalty t).1 ∧ 0 < (penalty t).2 := by unfold penalty; dsimp; constructor <;> positivity
  let x := z (1/5) (penalty t).1
  let y := z (3/5) (penalty t).2
  let d (w : ℝ) := (1-x w)*(1-y w)
  have hx (w) (hw : 0 < w) : 0 < 1-x w := by
    have h : x w < 1/5 := z_lt_gamma (by norm_num) hp.1 hw.le
    linarith
  have hy (w) (hw : 0 < w) : 0 < 1-y w := by
    have h : y w < 3/5 := z_lt_gamma (by norm_num) hp.2 hw.le
    linarith
  have hd (w) (hw : 0 < w) : 0 < d w := mul_pos (hx w hw) (hy w hw)
  have hmono : d u ≤ d v := mul_le_mul
    (sub_le_sub_left (z_antitone hp.1.le huv.le) _) (sub_le_sub_left (z_antitone hp.2.le huv.le) _)
    (hy u hu).le (hx v hv).le
  have eqn (w) (hw : 0 < w) : criticalAt t w = (3/25)*(1+1/w)/d w := by
    change (3/25)*(1+w)/(w*(1-x w)*(1-y w)) = (3/25)*(1+1/w)/((1-x w)*(1-y w))
    field_simp [hw.ne', (hx w hw).ne', (hy w hw).ne']
    ring
  rw [eqn u hu, eqn v hv]
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_left (by positivity) (hd u hu) hmono)
  apply div_lt_div_of_pos_right _ (hd v hv)
  have h := one_div_lt_one_div_of_lt hu huv
  linarith only [h]

/-- Spectral parameter on the branch, equal to the square root of q in Appendix A. -/
noncomputable def spectralValue (t w : ℝ) : ℝ :=
  Real.sqrt ((w+z (1/5) (penalty t).1 w)*(w+z (3/5) (penalty t).2 w)/(w*(1+w)))

/-- On the physical branch, the signal root lies before the witness and its
spectral value strictly exceeds the edge. Only the edge characterization, the
signal equation and the ordering of spectral parameters on that branch enter. -/
theorem informative_of_edge {t e s : ℝ} (ht : t ∈ Icc (1/10 : ℝ) 3) (he : 0 < e)
    (hzero : (stabilityAt t e).det = 0) (hbranch : StrictAntiOn (spectralValue t) (Ioc 0 e))
    (hsignal : criticalAt t e < (4/5:ℝ)^2 → 0 < s ∧ criticalAt t s = (4/5:ℝ)^2) :
    s < witness t ∧ witness t < e ∧ spectralValue t e < spectralValue t s := by
  have hw := witness_regular.2 t ht
  have hwe := witness_lt_edge ht he hzero
  have hcrit := criticalAt_strictAnti ht
  have h := (path_witness_condition ht).2
  obtain ⟨hs,heq⟩ := hsignal ((hcrit hw he hwe).trans h)
  have hsw : s < witness t := by
    by_contra! hle
    have h' := hcrit.antitoneOn hw hs hle
    change criticalAt t s ≤ critical t at h'
    linarith only [heq,h',h]
  exact ⟨hsw,hwe,hbranch ⟨hs,(hsw.trans hwe).le⟩ ⟨he,le_rfl⟩ (hsw.trans hwe)⟩

end Papers.arxiv_2612_50207.SphericalPath
