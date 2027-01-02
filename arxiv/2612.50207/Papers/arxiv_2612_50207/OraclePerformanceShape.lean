/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleOnset
public import Papers.arxiv_2612_50207.InformativeSchurLimit
import Mathlib.Tactic

/-! # The oracle performance as a function of signal and aspect ratios -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set

/-- The zero and informative branches of the oracle fresh-score limit in Theorem 4.1. -/
def IsOracleFreshScore (g k r Q : ℝ) : Prop :=
  if g*k < r^2 then ∃ x ∈ Ioo (0:ℝ) 1, ∃ y ∈ Ioo (0:ℝ) 1,
    oracleOverlapEquations g k r x y ∧ Q = r*x*y else Q = 0

theorem oracleFreshScore_of_overlap_choice {g k r x y : ℝ}
    (h : if g*k < r^2 then x ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo (0:ℝ) 1 ∧
      oracleOverlapEquations g k r x y else x = 0 ∧ y = 0) :
    IsOracleFreshScore g k r (r*x*y) := by
  unfold IsOracleFreshScore
  by_cases hthr : g*k < r^2
  · rw [ite_eq_left hthr] at h ⊢
    exact ⟨x, h.1, y, h.2.1, h.2.2, rfl⟩
  · rw [ite_eq_right hthr] at h ⊢
    simp [h.1]

/-- At equal aspect ratios the unique informative overlaps are equal and have the
closed form in equation (balanced). -/
theorem oracle_balanced_overlap {g r x y : ℝ} (hg : 0 < g) (hr : 0 < r) (hr₁ : r < 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (he : oracleOverlapEquations g g r x y) :
    x = y ∧ x = (1 - Real.sqrt (1 - 4*g + 4*g^2/r))/(2*g) := by
  have es : oracleOverlapEquations g g r y x := by
    simpa only [oracleOverlapEquations, mul_right_comm r y x] using he.symm
  obtain ⟨hxy,_⟩ := informative_overlaps_unique g g r x y y x hg hg hr hr₁ hx.1 hx.2 hy.1 hy.2
    hy.1 hy.2 hx.1 hx.2 he es
  subst y
  refine ⟨rfl, ?_⟩
  have hxx := mul_lt_of_lt_one_right (mul_pos hr hx.1) hx.2
  have hd : 0 < 1-r*x*x := by linarith [mul_lt_of_lt_one_right hr hx.2]
  have eq₀ := (div_eq_div_iff (sub_pos.mpr hx.2).ne' hd.ne').mp he.1
  have eq₁ : g*(1-r*x*x) = r*(1-x) := by
    apply mul_left_cancel₀ hx.1.ne'
    linarith only [eq₀]
  have eq₂ : g*x^2 - x + 1 - g/r = 0 := by
    field_simp
    nlinarith only [eq₁]
  have h₁ : g < g/r := (lt_div_iff₀ hr).mpr (by nlinarith only [mul_pos hg (sub_pos.mpr hr₁)])
  have hp : (1-x)*(g*(1+x)-1) < 0 := by nlinarith only [eq₂,h₁]
  have hsign : 0 ≤ 1-2*g*x := by
    nlinarith only [neg_of_mul_neg_right hp (sub_pos.mpr hx.2).le,
      mul_pos hg (sub_pos.mpr hx.2)]
  have hs : (1-2*g*x)^2 = 1-4*g+4*g^2/r := by
    linear_combination (4*g)*eq₂
  rw [← hs, Real.sqrt_sq hsign]
  field_simp
  ring

theorem oracleFreshScore_nonneg_lt_signal {g k r Q : ℝ} (hr : 0 < r)
    (hQ : IsOracleFreshScore g k r Q) : 0 ≤ Q ∧ Q < r := by
  unfold IsOracleFreshScore at hQ
  split at hQ
  · obtain ⟨x,hx,y,hy,_,rfl⟩ := hQ
    exact ⟨(mul_pos (mul_pos hr hx.1) hy.1).le,
      (mul_lt_of_lt_one_right (mul_pos hr hx.1) hy.2).trans (mul_lt_of_lt_one_right hr hx.2)⟩
  · simpa [hQ] using hr

private theorem scaleRoot_properties {g z : ℝ} (hg : 0 < g) (hz : 0 ≤ z) :
    z < oracleScaleRoot g z ∧ oracleScaleRoot g z * (oracleScaleRoot g z-z) = g := by
  have hrad : 0 ≤ z^2+4*g := by positivity
  have hs := Real.sq_sqrt hrad
  have h := Real.sqrt_nonneg (z^2+4*g)
  unfold oracleScaleRoot
  constructor
  · nlinarith only [hg, hz, h, hs,
      (sq_lt_sq₀ hz h).mp (show z^2 < (Real.sqrt (z^2+4*g))^2 by linarith)]
  · nlinarith only [hs]

/-- Every positive scalar solution gives interior overlaps and their oracle score. -/
private theorem overlaps_of_scalar {g k z r : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hz : 0 < z) (he : oracleScalarSignal g k z = r) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∃ y ∈ Ioo (0:ℝ) 1,
      oracleOverlapEquations g k r x y ∧ r*x*y = z^2/(1+z^2) := by
  let A := oracleScaleRoot g z
  let B := oracleScaleRoot k z
  obtain ⟨hA, hAg⟩ := scaleRoot_properties hg hz.le
  obtain ⟨hB, hBk⟩ := scaleRoot_properties hk hz.le
  change z < A at hA
  change z < B at hB
  change A*(A-z) = g at hAg
  change B*(B-z) = k at hBk
  have ha := hz.trans hA
  have hb := hz.trans hB
  have hx := (div_lt_one ha).mpr hA
  have hy := (div_lt_one hb).mpr hB
  change A*B/(1+z^2) = r at he
  have hden : 0 < 1+z^2 := by positivity
  have hq : r*(z/A)*(z/B) = z^2/(1+z^2) := by rw [← he]; field_simp
  refine ⟨z/A, ⟨div_pos hz ha, hx⟩, z/B, ⟨div_pos hz hb, hy⟩, ?_, hq⟩
  have hd : 1-r*(z/A)*(z/B) = 1/(1+z^2) := by rw [hq]; field_simp; ring
  unfold oracleOverlapEquations
  rw [hd, ← he, ← hAg, ← hBk]
  constructor
  · field_simp [ha.ne', hb.ne', hden.ne', (sub_pos.mpr hA).ne']
  · field_simp [ha.ne', hb.ne', hden.ne', (sub_pos.mpr hB).ne']

private theorem scalar_score_strictMono : StrictMonoOn (fun z : ℝ ↦ z^2/(1+z^2)) (Ici 0) := by
  intro a ha b hb h
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [(sq_lt_sq₀ ha hb).mpr h]

private theorem scalarSignal_continuous (g k : ℝ) : Continuous (oracleScalarSignal g k) := by
  unfold oracleScalarSignal oracleScaleRoot
  exact Continuous.div (by fun_prop) (by fun_prop) (fun z ↦ by positivity)

/-- Compare two informative oracle fits by locating the first level crossing of the scalar
signal. Increasing signal or decreasing either aspect ratio moves this crossing to the right. -/
private theorem informative_score_lt {g k r G K R x y X Y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hG : 0 < G) (hK : 0 < K)
    (hgg : G ≤ g) (hkk : K ≤ k) (hr : 0 < r) (hrR : r ≤ R) (hR : R < 1)
    (hchange : G < g ∨ K < k ∨ r < R)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (he : oracleOverlapEquations g k r x y)
    (hX : X ∈ Ioo (0:ℝ) 1) (hY : Y ∈ Ioo (0:ℝ) 1) (hE : oracleOverlapEquations G K R X Y) :
    r*x*y < R*X*Y := by
  let z := oracleScoreParameter R X Y
  obtain ⟨hz,_,_,hRz,hQ⟩ := oracleScalarSignal_of_overlaps hG hK (hr.trans_le hrR) hR hX hY hE
  change 0 < z at hz
  change oracleScalarSignal G K z = R at hRz
  have hthr := (interior_overlaps_iff_above_threshold hg hk hr (hrR.trans_lt hR)).1
    ⟨x,hx,y,hy,he⟩
  have hleft : oracleScalarSignal g k 0 < r := by
    rw [oracleScalarSignal_zero hg hk]
    exact (Real.sqrt_lt' hr).2 hthr
  have hmono (a b : ℝ) (hab : a ≤ b) : oracleScaleRoot a z ≤ oracleScaleRoot b z := by
    unfold oracleScaleRoot
    linarith [Real.sqrt_le_sqrt (show z^2+4*a ≤ z^2+4*b by linarith)]
  have hstrict (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      oracleScaleRoot a z < oracleScaleRoot b z := by
    unfold oracleScaleRoot
    linarith [Real.sqrt_lt_sqrt (by positivity : 0 ≤ z^2+4*a) (show z^2+4*a < z^2+4*b by linarith)]
  have hp (a : ℝ) (ha : 0 < a) : 0 < oracleScaleRoot a z := hz.trans (scaleRoot_properties ha hz.le).1
  have hright : r < oracleScalarSignal g k z := by
    rcases hchange with h | h | h
    · apply lt_of_le_of_lt hrR
      rw [← hRz, oracleScalarSignal, oracleScalarSignal]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hstrict _ _ hG h) (hmono _ _ hkk)
          (hp _ hG).le (hp _ hk)) (by positivity)
    · apply lt_of_le_of_lt hrR
      rw [← hRz, oracleScalarSignal, oracleScalarSignal]
      exact div_lt_div_of_pos_right
        ((mul_lt_mul_of_pos_left (hstrict _ _ hK h) (hp _ hG)).trans_le
          (mul_le_mul_of_nonneg_right (hmono _ _ hgg) (hp _ hk).le)) (by positivity)
    · apply lt_of_lt_of_le h
      rw [← hRz, oracleScalarSignal, oracleScalarSignal]
      exact div_le_div_of_nonneg_right (mul_le_mul (hmono _ _ hgg) (hmono _ _ hkk)
        (hp _ hK).le (hp _ hg).le) (by positivity)
  obtain ⟨u,hu,heu⟩ := intermediate_value_Ioo hz.le
    (scalarSignal_continuous g k).continuousOn (show r ∈ Ioo _ _ from ⟨hleft,hright⟩)
  obtain ⟨a,ha,b,hb,hab,huQ⟩ := overlaps_of_scalar hg hk hu.1 heu
  obtain ⟨rfl,rfl⟩ := informative_overlaps_unique g k r a b x y hg hk hr (hrR.trans_lt hR)
    ha.1 ha.2 hb.1 hb.2 hx.1 hx.2 hy.1 hy.2 hab he
  rw [huQ,hQ]
  exact scalar_score_strictMono hu.1.le hz.le hu.2

/-- The oracle value increases weakly with the signal and decreases weakly with each aspect
ratio. A strict improvement in any parameter is strict for the score whenever the improved
parameters give positive performance. Both null and critical regimes are included. -/
theorem oracleFreshScore_monotonicity {g k r G K R Q T : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hgg : G ≤ g) (hkk : K ≤ k) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hR : R < 1) (hQ : IsOracleFreshScore g k r Q)
    (hT : IsOracleFreshScore G K R T) :
    Q ≤ T ∧ ((G < g ∨ K < k ∨ r < R) → 0 < T → Q < T) := by
  have hg := hG.trans_le hgg
  have hk := hK.trans_le hkk
  unfold IsOracleFreshScore at hQ hT
  split at hQ
  · rename_i hthr
    have hthr' : G*K < R^2 :=
      ((mul_le_mul hgg hkk hK.le hg.le).trans_lt hthr).trans_le
        ((sq_le_sq₀ hr (hr.trans hrR)).mpr hrR)
    have hr' : 0 < r := by
      rcases hr.eq_or_lt with heq | hlt
      · rw [← heq] at hthr
        nlinarith only [hthr,mul_pos hg hk]
      · exact hlt
    rw [ite_eq_left hthr'] at hT
    obtain ⟨x,hx,y,hy,he,rfl⟩ := hQ
    obtain ⟨X,hX,Y,hY,hE,rfl⟩ := hT
    by_cases hc : G < g ∨ K < k ∨ r < R
    · have h := informative_score_lt hg hk hG hK hgg hkk hr' hrR hR hc hx hy he hX hY hE
      exact ⟨h.le, fun _ _ ↦ h⟩
    · push Not at hc
      obtain rfl := le_antisymm hgg hc.1
      obtain rfl := le_antisymm hkk hc.2.1
      obtain rfl := le_antisymm hrR hc.2.2
      obtain ⟨rfl,rfl⟩ := informative_overlaps_unique G K r x y X Y hG hK hr' hR
        hx.1 hx.2 hy.1 hy.2 hX.1 hX.2 hY.1 hY.2 he hE
      simp
  · subst Q
    split at hT
    · obtain ⟨x,hx,y,hy,_,rfl⟩ := hT
      exact ⟨mul_nonneg (mul_nonneg (hr.trans hrR) hx.1.le) hy.1.le, fun _ h ↦ h⟩
    · simp [hT]

end Papers.arxiv_2612_50207
