/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleCriticalOverlap
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Quadratic onset of the oracle score at the recovery threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set Filter
open scoped Topology

/-- Positive root of the marginal quadratic in the coordinate `z = √(Q/(1−Q))`. -/
noncomputable def oracleScaleRoot (g z : ℝ) := (z + Real.sqrt (z^2 + 4*g))/2

/-- Squared population signal as a function of the square root of the appendix parameter. -/
noncomputable def oracleScalarSignal (g k z : ℝ) :=
  oracleScaleRoot g z * oracleScaleRoot k z / (1+z^2)

/-- Square root of the ratio of the oracle squared correlation to its complement. -/
noncomputable def oracleScoreParameter (r x y : ℝ) :=
  Real.sqrt ((r*x*y)/(1-r*x*y))

theorem oracleScaleRoot_zero {g : ℝ} (_hg : 0 < g) : oracleScaleRoot g 0 = Real.sqrt g := by
  simp only [oracleScaleRoot, zero_pow (by decide : 2 ≠ 0), zero_add]
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]
  norm_num

theorem oracleScalarSignal_zero {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    oracleScalarSignal g k 0 = Real.sqrt (g*k) := by
  simp [oracleScalarSignal, oracleScaleRoot_zero hg, oracleScaleRoot_zero hk, Real.sqrt_mul hg.le]

private theorem scaleRoot_mul_overlap {g z x : ℝ} (hg : 0 < g) (hz : 0 < z)
    (hx : x ∈ Ioo (0:ℝ) 1) (hquad : g*x^2 = z^2*(1-x)) :
    oracleScaleRoot g z * x = z := by
  have hrad : 0 ≤ z^2+4*g := by positivity
  have hs : Real.sqrt (z^2+4*g) * x = 2*z-z*x := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hx.1.le)
      (by nlinarith only [mul_lt_mul_of_pos_left hx.2 hz, hz])).mp
    rw [mul_pow, Real.sq_sqrt hrad]
    nlinarith only [hquad]
  unfold oracleScaleRoot
  nlinarith only [hs]

/-- Both overlap equations in the scalar coordinate, including the resulting oracle score. -/
theorem oracleScalarSignal_of_overlaps {g k r x y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hr : 0 < r) (hr₁ : r < 1) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (he : oracleOverlapEquations g k r x y) :
    let z := oracleScoreParameter r x y
    0 < z ∧ oracleScaleRoot g z * x = z ∧ oracleScaleRoot k z * y = z ∧
      oracleScalarSignal g k z = r ∧ r*x*y = z^2/(1+z^2) := by
  intro z
  have hq : 0 < r*x*y := mul_pos (mul_pos hr hx.1) hy.1
  have hq₁ : r*x*y < 1 :=
    (mul_lt_of_lt_one_right (mul_pos hr hx.1) hy.2).trans
      ((mul_lt_of_lt_one_right hr hx.2).trans hr₁)
  have hd := sub_pos.mpr hq₁
  have hz : 0 < z := Real.sqrt_pos.2 (div_pos hq hd)
  have hzq : z^2*(1-r*x*y) = r*x*y := by
    rw [show z^2 = (r*x*y)/(1-r*x*y) from Real.sq_sqrt (div_pos hq hd).le, div_mul_cancel₀ _ hd.ne']
  have ex := (div_eq_div_iff (sub_pos.mpr hx.2).ne' hd.ne').mp he.1
  have ey := (div_eq_div_iff (sub_pos.mpr hy.2).ne' hd.ne').mp he.2
  have hqx : g*x^2 = z^2*(1-x) := by
    apply mul_right_cancel₀ hd.ne'
    nlinarith only [congrArg (· * x) ex, congrArg (· * (1-x)) hzq]
  have hqy : k*y^2 = z^2*(1-y) := by
    apply mul_right_cancel₀ hd.ne'
    nlinarith only [congrArg (· * y) ey, congrArg (· * (1-y)) hzq]
  have hpx := scaleRoot_mul_overlap hg hz hx hqx
  have hpy := scaleRoot_mul_overlap hk hz hy hqy
  refine ⟨hz, hpx, hpy, ?_, ?_⟩
  · unfold oracleScalarSignal
    apply (div_eq_iff (by positivity : 1+z^2 ≠ 0)).mpr
    apply mul_right_cancel₀ (mul_ne_zero hx.1.ne' hy.1.ne')
    calc
      _ = (oracleScaleRoot g z*x)*(oracleScaleRoot k z*y) := by ring
      _ = _ := by rw [hpx, hpy]; nlinarith only [hzq]
  · apply (eq_div_iff (by positivity : 1+z^2 ≠ 0)).mpr
    nlinarith only [hzq]

private theorem scaleRoot_deriv_zero {g : ℝ} (hg : 0 < g) :
    HasDerivAt (oracleScaleRoot g) (1/2) 0 := by
  have h := ((hasDerivAt_pow 2 (0:ℝ)).add_const (4*g)).sqrt (by norm_num; positivity)
  convert (((hasDerivAt_id (0:ℝ)).add h).div_const 2) using 1 <;> first | rfl | norm_num

theorem oracleScalarSignal_deriv_zero {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    HasDerivAt (oracleScalarSignal g k) ((Real.sqrt g + Real.sqrt k)/2) 0 := by
  have h := ((scaleRoot_deriv_zero hg).mul (scaleRoot_deriv_zero hk)).div
    ((hasDerivAt_pow 2 (0:ℝ)).const_add 1) (by norm_num)
  convert h using 1 <;> first | rfl | (norm_num [oracleScaleRoot_zero hg, oracleScaleRoot_zero hk]; ring)

/-- Equation (onset): the squared oracle correlation divided by the squared distance of the
squared signal from its threshold has a positive, explicit right-hand limit. The functions
`X` and `Y` may be any representatives of the informative overlap solution near criticality. -/
theorem oracle_score_quadratic_onset {g k : ℝ} (hg : 0 < g) (hk : 0 < k) (hgk : g*k < 1)
    (X Y : ℝ → ℝ)
    (he : ∀ᶠ r in 𝓝[>] (Real.sqrt (g*k)), X r ∈ Ioo (0:ℝ) 1 ∧ Y r ∈ Ioo (0:ℝ) 1 ∧
      oracleOverlapEquations g k r (X r) (Y r)) :
    Tendsto (fun r ↦ r * X r * Y r / (r - Real.sqrt (g*k))^2) (𝓝[>] Real.sqrt (g*k))
      (𝓝 (4 / (Real.sqrt g + Real.sqrt k)^2)) := by
  let d := Real.sqrt (g*k)
  let D := (Real.sqrt g + Real.sqrt k)/2
  let Q := fun r ↦ r * X r * Y r
  let z := fun r ↦ oracleScoreParameter r (X r) (Y r)
  have hd : 0 < d := Real.sqrt_pos.2 (mul_pos hg hk)
  have hcrit : g*k = d^2 := (Real.sq_sqrt (mul_pos hg hk).le).symm
  have hd₁ : d < 1 := by nlinarith only [hd, hcrit, hgk, sq_nonneg (d-1)]
  have hD : 0 < D := by dsimp [D]; positivity
  have hright : ∀ᶠ r in 𝓝[>] d, d < r := self_mem_nhdsWithin
  have hrange : ∀ᶠ r in 𝓝[>] d, d < r ∧ r < 1 :=
    hright.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd₁))
  have hQ : Tendsto Q (𝓝[>] d) (𝓝 0) := by
    apply squeeze_zero' (g := fun r ↦ (r-d)/(1-d))
    · filter_upwards [he, hrange] with r h hr
      exact (mul_pos (mul_pos (hd.trans hr.1) h.1.1) h.2.1.1).le
    · filter_upwards [he, hrange] with r h hr
      have hr₀ := hd.trans hr.1
      have hbd := oracleOverlapProduct_le_critical hd hd₁ hr₀ hr.2 hcrit h.1 h.2.1 h.2.2
      have hb := (le_div_iff₀ (mul_pos hr₀ (sub_pos.mpr hd₁))).mp hbd
      apply (le_div_iff₀ (sub_pos.mpr hd₁)).mpr
      dsimp [Q]
      nlinarith only [hb]
    · have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] d) (𝓝 d) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hid.sub_const d).div_const (1-d)
  have hz0 : Tendsto z (𝓝[>] d) (𝓝 0) := by
    have ha := hQ.div (tendsto_const_nhds.sub hQ) (by norm_num : (1:ℝ)-0 ≠ 0)
    simpa [z, Q, oracleScoreParameter, Function.comp_def] using Real.continuous_sqrt.tendsto _ |>.comp ha
  have hp : ∀ᶠ r in 𝓝[>] d, 0 < z r ∧ oracleScalarSignal g k (z r) = r ∧
      Q r = (z r)^2/(1+(z r)^2) := by
    filter_upwards [he, hrange] with r h hr
    obtain ⟨hz, _, _, hR, hq⟩ := oracleScalarSignal_of_overlaps hg hk (hd.trans hr.1) hr.2
      h.1 h.2.1 h.2.2
    exact ⟨hz, hR, hq⟩
  have hz' : Tendsto z (𝓝[>] d) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz0, hp.mono fun _ h ↦ h.1.ne'⟩
  have hlin : Tendsto (fun r ↦ (r-d)/z r) (𝓝[>] d) (𝓝 D) := by
    apply ((oracleScalarSignal_deriv_zero hg hk).tendsto_slope.comp hz').congr'
    filter_upwards [hp] with r h
    simp [slope_def_field, h.2.1, oracleScalarSignal_zero hg hk, d]
  have hone : Tendsto (fun _ : ℝ ↦ (1:ℝ)) (𝓝[>] d) (𝓝 1) := tendsto_const_nhds
  have hlim := (hone.div (hone.add (hz0.pow 2))
    (by norm_num : (1:ℝ)+0^2 ≠ 0)).div (hlin.pow 2) (pow_ne_zero 2 hD.ne')
  have hcoef : (1/(1+(0:ℝ)^2))/D^2 = 4/(Real.sqrt g + Real.sqrt k)^2 := by
    dsimp [D]
    have hsum : Real.sqrt g + Real.sqrt k ≠ 0 := by positivity
    field_simp
    ring
  rw [hcoef] at hlim
  apply hlim.congr'
  filter_upwards [hp, hrange] with r h hr
  change (1 / (1 + (z r)^2)) / (((r-d)/z r)^2) = Q r / (r-d)^2
  rw [h.2.2]
  field_simp [h.1.ne', (sub_pos.mpr hr.1).ne']

end Papers.arxiv_2612_50207
