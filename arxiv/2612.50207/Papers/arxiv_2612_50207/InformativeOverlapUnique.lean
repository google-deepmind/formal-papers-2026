/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Uniqueness of interior solutions to the oracle overlap equations -/

@[expose] public section
namespace Papers.arxiv_2612_50207

private structure ScaledOverlap (a b q x y s : ℝ) : Prop where
  pos : 0 < s
  ratio : x/y = (1+b*s)/(1+a*s)
  right : (1+b*s)*y = 1-a*b*s^2
  total : a*(x/y) + b*y + q/s = 1

private theorem scaledOverlap_of_equations {a b r x y : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hr₁ : r < 1)
    (hx₁ : x < 1) (hy : 0 < y) (hy₁ : y < 1)
    (he : a*x/(1-x) = r*y/(1-r*x*y) ∧ b*y/(1-y) = r*x/(1-r*x*y)) :
    ScaledOverlap a b (1/r-1) x y (1/r-x*y) := by
  let s := 1/r-x*y
  have hi : 1 < 1/r := (lt_div_iff₀ hr).mpr (by simpa using hr₁)
  have hxy : x*y < 1 := (mul_lt_of_lt_one_left hy hx₁).trans hy₁
  have hs : 0 < s := sub_pos.mpr (hxy.trans hi)
  have hd : 0 < 1-r*x*y := by nlinarith only [mul_lt_mul_of_pos_left hxy hr, hr₁]
  have hsr : r*s = 1-r*x*y := by dsimp [s]; field_simp
  have h₁ : a*x*s = y*(1-x) := by
    apply mul_left_cancel₀ hr.ne'
    calc
      r*(a*x*s) = a*x*(r*s) := by ring
      _ = r*(y*(1-x)) := by rw [hsr, (div_eq_div_iff (sub_pos.mpr hx₁).ne' hd.ne').mp he.1]; ring
  have h₂ : b*y*s = x*(1-y) := by
    apply mul_left_cancel₀ hr.ne'
    calc
      r*(b*y*s) = b*y*(r*s) := by ring
      _ = r*(x*(1-y)) := by rw [hsr, (div_eq_div_iff (sub_pos.mpr hy₁).ne' hd.ne').mp he.2]; ring
  have hrat : (1+a*s)*x = (1+b*s)*y := by linarith only [h₁,h₂]
  have hbase : b*s*(1+a*s) = (1+b*s)*(1-y) := by
    apply mul_left_cancel₀ hy.ne'
    calc
      y*(b*s*(1+a*s)) = (b*y*s)*(1+a*s) := by ring
      _ = ((1+a*s)*x)*(1-y) := by rw [h₂]; ring
      _ = y*((1+b*s)*(1-y)) := by rw [hrat]; ring
  refine ⟨hs,(div_eq_div_iff hy.ne' (by positivity : 1+a*s ≠ 0)).mpr (by
    linarith only [hrat]), by linarith only [hbase], ?_⟩
  have hsum : (a*(x/y)+b*y)*s = 1-x*y := calc
    _ = (a*x*s)/y + b*y*s := by ring
    _ = 1-x*y := by rw [h₁,h₂]; field_simp; ring
  change a*(x/y)+b*y+(1/r-1)/s = 1
  apply mul_right_cancel₀ hs.ne'
  rw [add_mul, hsum, div_mul_cancel₀ _ hs.ne', one_mul]
  dsimp only [s]
  ring

private theorem scaledOverlap_not_lt {a b q x y x' y' s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hq : 0 < q) (hy' : 0 < y')
    (hs : ScaledOverlap a b q x y s) (ht : ScaledOverlap a b q x' y' t) :
    ¬s < t := by
  intro hst
  have hs₀ := hs.pos
  have ht₀ := ht.pos
  have hrat : x'/y' ≤ x/y := by
    rw [ht.ratio,hs.ratio]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hst.le)]
  have hlow : (1+b*s)*y' < (1+b*s)*y := calc
    _ < (1+b*t)*y' := by nlinarith only [mul_pos (mul_pos hb (sub_pos.mpr hst)) hy']
    _ = 1-a*b*t^2 := ht.right
    _ < 1-a*b*s^2 := by
      nlinarith only [mul_pos (mul_pos ha hb) (mul_pos (sub_pos.mpr hst) (add_pos ht₀ hs₀))]
    _ = (1+b*s)*y := hs.right.symm
  have hylt := lt_of_mul_lt_mul_left hlow (by positivity)
  have hqst : q/t ≤ q/s := div_le_div_of_nonneg_left hq.le hs₀ hst.le
  linarith only [hs.total, ht.total, hqst, mul_le_mul_of_nonneg_left hrat ha.le,
    mul_lt_mul_of_pos_left hylt hb]

private theorem ordered_overlaps_unique {a b r x y x' y' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hr : 0 < r) (hr₁ : r < 1)
    (hx₁ : x < 1) (hy : 0 < y) (hy₁ : y < 1)
    (hx₁' : x' < 1) (hy' : 0 < y') (hy₁' : y' < 1)
    (he : a*x/(1-x) = r*y/(1-r*x*y) ∧ b*y/(1-y) = r*x/(1-r*x*y))
    (he' : a*x'/(1-x') = r*y'/(1-r*x'*y') ∧ b*y'/(1-y') = r*x'/(1-r*x'*y')) :
    x = x' ∧ y = y' := by
  let s := 1/r-x*y
  let t := 1/r-x'*y'
  have hs : ScaledOverlap a b (1/r-1) x y s :=
    scaledOverlap_of_equations ha hr hr₁ hx₁ hy hy₁ he
  have ht : ScaledOverlap a b (1/r-1) x' y' t :=
    scaledOverlap_of_equations ha hr hr₁ hx₁' hy' hy₁' he'
  have hq := sub_pos.mpr ((lt_div_iff₀ hr).mpr (by simpa using hr₁) : 1 < 1/r)
  have hst : s = t := le_antisymm
    (le_of_not_gt (scaledOverlap_not_lt ha hb hba hq hy ht hs))
    (le_of_not_gt (scaledOverlap_not_lt ha hb hba hq hy' hs ht))
  have hs₀ := hs.pos
  rw [← hst] at ht
  have hyy : y = y' := mul_left_cancel₀ (by positivity : 1+b*s ≠ 0) (hs.right.trans ht.right.symm)
  refine ⟨?_, hyy⟩
  have hratio := hs.ratio.trans ht.ratio.symm
  rw [← hyy] at hratio
  exact (div_left_inj₀ hy.ne').mp hratio

/-- Two interior positive solutions of the same oracle overlap equations coincide. -/
theorem informative_overlaps_unique (γx γy r x y x' y' : ℝ)
    (ha : 0 < γx) (hb : 0 < γy) (hr : 0 < r) (hr₁ : r < 1)
    (hx : 0 < x) (hx₁ : x < 1) (hy : 0 < y) (hy₁ : y < 1)
    (hx' : 0 < x') (hx₁' : x' < 1) (hy' : 0 < y') (hy₁' : y' < 1)
    (he : γx*x/(1-x) = r*y/(1-r*x*y) ∧ γy*y/(1-y) = r*x/(1-r*x*y))
    (he' : γx*x'/(1-x') = r*y'/(1-r*x'*y') ∧ γy*y'/(1-y') = r*x'/(1-r*x'*y')) :
    x = x' ∧ y = y' := by
  rcases le_total γy γx with h | h
  · exact ordered_overlaps_unique ha hb h hr hr₁ hx₁ hy hy₁ hx₁' hy' hy₁' he he'
  · exact (ordered_overlaps_unique hb ha h hr hr₁ hy₁ hx hx₁ hy₁' hx' hx₁'
      (by simpa only [mul_right_comm r y x] using he.symm)
      (by simpa only [mul_right_comm r y' x'] using he'.symm)).symm

end Papers.arxiv_2612_50207
