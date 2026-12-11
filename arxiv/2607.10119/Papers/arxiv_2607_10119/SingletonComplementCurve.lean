module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-variable inequality for singleton complements

The entropy comparison in Lemma 4.4, evaluated on a probability vector
with one exceptional coordinate and all remaining coordinates equal.
-/

namespace Papers.arxiv_2607_10119

public section

open Filter Set
open scoped Topology

/-- The summand for the entropy comparison in Lemma 4.4. -/
@[expose] noncomputable def singletonComplementIntegrand (α x : ℝ) : ℝ :=
  -(1 - x) * Real.log (1 - x) + α * x * Real.log x

/-- The integrand is continuous, including at zero and one. -/
theorem continuous_singletonComplementIntegrand (α : ℝ) :
    Continuous (singletonComplementIntegrand α) := by
  unfold singletonComplementIntegrand
  simp only [neg_mul, mul_assoc]
  exact ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg).add
    (Real.continuous_mul_log.const_mul α)

/-- First derivative of the integrand on the open unit interval. -/
theorem hasDerivAt_singletonComplementIntegrand (α : ℝ) {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (singletonComplementIntegrand α)
      (Real.log (1 - x) + 1 + α * (Real.log x + 1)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    change HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x at h
    simpa only [zero_sub] using h
  have h := (((Real.hasDerivAt_mul_log (sub_pos.mpr hx₁).ne').comp x hd).neg).add
    ((Real.hasDerivAt_mul_log hx₀.ne').const_mul α)
  change HasDerivAt
    (fun y : ℝ ↦ -((1 - y) * Real.log (1 - y)) + α * (y * Real.log y))
    (-((Real.log (1 - x) + 1) * (-1)) + α * (Real.log x + 1)) x at h
  convert h using 1
  · funext y
    rw [singletonComplementIntegrand, neg_mul, mul_assoc]
  · simp only [mul_neg, mul_one, neg_neg]

private theorem hasDerivAt_deriv_singletonComplementIntegrand (α : ℝ) {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (deriv (singletonComplementIntegrand α))
      ((α - (1 + α) * x) / (x * (1 - x))) x := by
  let d (y : ℝ) := Real.log (1 - y) + 1 + α * (Real.log y + 1)
  have hx : 0 < 1 - x := sub_pos.mpr hx₁
  have hs : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    change HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x at h
    simpa only [zero_sub] using h
  have h := (((Real.hasDerivAt_log hx.ne').comp x hs).add (hasDerivAt_const x (1 : ℝ))).add
    (((Real.hasDerivAt_log hx₀.ne').add (hasDerivAt_const x (1 : ℝ))).const_mul α)
  change HasDerivAt d ((1 - x)⁻¹ * (-1) + 0 + α * (x⁻¹ + 0)) x at h
  have hd : HasDerivAt d ((α - (1 + α) * x) / (x * (1 - x))) x := by
    convert h using 1
    field_simp [hx₀.ne', hx.ne']
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo 0 1 from ⟨hx₀, hx₁⟩)] with y hy
  exact (hasDerivAt_singletonComplementIntegrand α hy.1 hy.2).deriv

/-- The derivative is strictly increasing through the point where the curvature vanishes. -/
theorem strictMonoOn_deriv_singletonComplementIntegrand {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (deriv (singletonComplementIntegrand α)) (Ioc 0 (α / (1 + α))) := by
  have hpos : 0 < 1 + α := by linarith
  have hratio : α / (1 + α) < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    have h := hasDerivAt_deriv_singletonComplementIntegrand α hx.1 (hx.2.trans_lt hratio)
    exact h.continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Ioo 0 (α / (1 + α)) := by simpa using hx
    have hx₁ := hx'.2.trans hratio
    rw [(hasDerivAt_deriv_singletonComplementIntegrand α hx'.1 hx₁).deriv]
    refine div_pos ?_ (mul_pos hx'.1 (sub_pos.mpr hx₁))
    have h := (lt_div_iff₀ hpos).mp hx'.2
    linarith only [h, mul_comm (1 + α) x]

/-- On the interval after the curvature changes sign, the integrand is strictly concave. -/
theorem strictConcaveOn_singletonComplementIntegrand {α : ℝ} (hα : 0 < α) :
    StrictConcaveOn ℝ (Ioo (α / (1 + α)) 1) (singletonComplementIntegrand α) := by
  have hpos : 0 < 1 + α := by linarith
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _)
    (continuous_singletonComplementIntegrand α).continuousOn
  intro x hx
  have hx₀ := (div_pos hα hpos).trans hx.1
  change deriv (deriv (singletonComplementIntegrand α)) x < 0
  rw [(hasDerivAt_deriv_singletonComplementIntegrand α hx₀ hx.2).deriv]
  refine div_neg_of_neg_of_pos ?_ (mul_pos hx₀ (sub_pos.mpr hx.2))
  have h := (div_lt_iff₀ hpos).mp hx.1
  linarith only [h, mul_comm (1 + α) x]

private noncomputable def complementCurve (q α t : ℝ) : ℝ :=
  singletonComplementIntegrand α t + (q - 1) *
    singletonComplementIntegrand α ((1 - t) / (q - 1))

private theorem continuous_complementCurve (q α : ℝ) : Continuous (complementCurve q α) := by
  have h := continuous_singletonComplementIntegrand α
  unfold complementCurve
  exact h.add ((h.comp ((continuous_const.sub continuous_id).div_const _)).const_mul _)

private noncomputable def complementSlope (q α y : ℝ) : ℝ :=
  α * y - Real.log ((Real.exp y + (q - 2)) / (q - 1))

private theorem concave_complementSlope (α : ℝ) {q : ℝ} (hq : 2 < q) :
    ConcaveOn ℝ univ (complementSlope q α) := by
  let g := fun y : ℝ ↦ Real.exp y + (q - 2)
  have hq₁ : 0 < q - 1 := by linarith
  have hg (y : ℝ) : 0 < g y := add_pos (Real.exp_pos y) (sub_pos.mpr hq)
  have hdg (y : ℝ) : HasDerivAt g (Real.exp y) y := by
    have h := (Real.hasDerivAt_exp y).add (hasDerivAt_const y (q - 2))
    change HasDerivAt g (Real.exp y + 0) y at h
    simpa only [add_zero] using h
  have hcont : Continuous (complementSlope q α) := by
    unfold complementSlope
    refine (continuous_id.const_mul α).sub (Continuous.log ?_ ?_)
    · fun_prop
    · exact fun y ↦ (div_pos (hg y) hq₁).ne'
  have hd (y : ℝ) :
      HasDerivAt (complementSlope q α) (α - Real.exp y / g y) y := by
    have h := ((hasDerivAt_id y).const_mul α).sub
      ((Real.hasDerivAt_log (div_pos (hg y) hq₁).ne').comp y ((hdg y).div_const (q - 1)))
    change HasDerivAt (complementSlope q α)
      (α * 1 - (g y / (q - 1))⁻¹ * (Real.exp y / (q - 1))) y at h
    convert h using 1
    field_simp [hq₁.ne', (hg y).ne']
  have hd' (y : ℝ) :
      HasDerivAt (fun v ↦ α - Real.exp v / g v)
        (-(Real.exp y * (q - 2)) / g y ^ 2) y := by
    have h := (hasDerivAt_const y α).sub ((Real.hasDerivAt_exp y).div (hdg y) (hg y).ne')
    change HasDerivAt (fun v ↦ α - Real.exp v / g v)
      (0 - (Real.exp y * g y - Real.exp y * Real.exp y) / g y ^ 2) y at h
    convert h using 1
    rw [zero_sub, ← neg_div]
    congr 1
    dsimp [g]
    ring
  exact concaveOn_of_hasDerivWithinAt2_nonpos convex_univ hcont.continuousOn
    (fun y _ ↦ (hd y).hasDerivWithinAt) (fun y _ ↦ (hd' y).hasDerivWithinAt) (fun y _ ↦
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos (Real.exp_pos y)
        (sub_pos.mpr hq)).le) (sq_nonneg _))

private theorem complementSlope_zero (α q : ℝ) (hq : q ≠ 1) :
    complementSlope q α 0 = 0 := by
  simp [complementSlope, show 1 + (q - 2) = q - 1 by ring, sub_ne_zero.mpr hq]

private theorem complementSlope_nonpos_of_neg {q α y z : ℝ} (hq : 2 < q) (hy : 0 < y)
    (hyz : y ≤ z) (hneg : complementSlope q α y < 0) :
    complementSlope q α z ≤ 0 := by
  have hz := hy.trans_le hyz
  have hpos := div_pos hy hz
  have hle : y / z ≤ 1 := (div_le_iff₀ hz).mpr (by simpa using hyz)
  have h := (concave_complementSlope α hq).2 (mem_univ (0 : ℝ)) (mem_univ z)
    (sub_nonneg.mpr hle) hpos.le (sub_add_cancel 1 (y / z))
  rw [show (1 - y / z) • (0 : ℝ) + (y / z) • z = y by simp [div_mul_cancel₀ _ hz.ne'],
    complementSlope_zero α q (by linarith), smul_zero, zero_add, smul_eq_mul] at h
  exact le_of_not_gt fun h' ↦ (mul_pos hpos h').not_ge (h.trans hneg.le)

private theorem log_odds_pos {q t : ℝ} (hq : 2 < q) (ht₀ : 1 / q < t) (ht₁ : t < 1) :
    0 < Real.log ((q - 1) * t / (1 - t)) := by
  have hq₀ : 0 < q := by linarith
  have h := (div_lt_iff₀ hq₀).mp ht₀
  apply Real.log_pos
  apply (lt_div_iff₀ (sub_pos.mpr ht₁)).mpr
  linarith only [h, show (q - 1) * t = t * q - t by ring]

private theorem log_odds_mono {q t u : ℝ} (hq : 2 < q) (ht₀ : 1 / q < t)
    (htu : t ≤ u) (hu₁ : u < 1) :
    Real.log ((q - 1) * t / (1 - t)) ≤ Real.log ((q - 1) * u / (1 - u)) := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q - 1 := by linarith
  have htpos : 0 < t := (div_pos zero_lt_one hq₀).trans ht₀
  have ht₁ := htu.trans_lt hu₁
  refine Real.log_le_log (div_pos (mul_pos hq₁ htpos) (sub_pos.mpr ht₁)) ?_
  apply (div_le_div_iff₀ (sub_pos.mpr ht₁) (sub_pos.mpr hu₁)).mpr
  apply sub_nonneg.mp
  rw [show (q - 1) * u * (1 - t) - (q - 1) * t * (1 - u) = (q - 1) * (u - t) by ring]
  exact mul_nonneg hq₁.le (sub_nonneg.mpr htu)

private theorem hasDerivAt_complementCurve (α : ℝ) {q t : ℝ}
    (hq : 2 < q) (ht₀ : 1 / q < t) (ht₁ : t < 1) :
    HasDerivAt (complementCurve q α)
      (complementSlope q α (Real.log ((q - 1) * t / (1 - t)))) t := by
  let s := fun x : ℝ ↦ (1 - x) / (q - 1)
  let z := (q - 1) * t / (1 - t)
  let d := fun x : ℝ ↦ Real.log (1 - x) + 1 + α * (Real.log x + 1)
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q - 1 := by linarith
  have htpos : 0 < t := (div_pos zero_lt_one hq₀).trans ht₀
  have hs₀ : 0 < s t := div_pos (sub_pos.mpr ht₁) hq₁
  have hs₁ : s t < 1 := (div_lt_iff₀ hq₁).mpr (by rw [one_mul]; linarith)
  have hz : 0 < z := div_pos (mul_pos hq₁ htpos) (sub_pos.mpr ht₁)
  have hds : HasDerivAt s (-1 / (q - 1)) t := by
    have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const (q - 1)
    change HasDerivAt s ((0 - 1) / (q - 1)) t at h
    simpa only [zero_sub] using h
  have hd := (hasDerivAt_singletonComplementIntegrand α htpos ht₁).add
    (((hasDerivAt_singletonComplementIntegrand α hs₀ hs₁).comp t hds).const_mul (q - 1))
  change HasDerivAt (complementCurve q α) (d t + (q - 1) * (d (s t) * (-1 / (q - 1)))) t at hd
  have hl : t / s t = z := by
    dsimp [s, z]
    field_simp [hq₁.ne', (sub_pos.mpr ht₁).ne']
  have hr : (Real.exp (Real.log z) + (q - 2)) / (q - 1) = (1 - s t) / (1 - t) := by
    rw [Real.exp_log hz]
    dsimp [s, z]
    field_simp [hq₁.ne', (sub_pos.mpr ht₁).ne']
    ring
  convert hd using 1
  change complementSlope q α (Real.log z) = d t + (q - 1) * (d (s t) * (-1 / (q - 1)))
  rw [complementSlope, hr, Real.log_div (sub_pos.mpr hs₁).ne' (sub_pos.mpr ht₁).ne',
    ← hl, Real.log_div htpos.ne' hs₀.ne']
  dsimp [d]
  field_simp [hq₁.ne']
  ring

private theorem complementCurve_one (q α : ℝ) : complementCurve q α 1 = 0 := by
  simp [complementCurve, singletonComplementIntegrand]

private theorem complementCurve_start {q : ℝ} (hq : 2 < q) :
    complementCurve q ((q - 1) * (Real.log q - Real.log (q - 1)) / Real.log q) (1 / q) = 0 := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q - 1 := by linarith
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  have hs : (1 - 1 / q) / (q - 1) = 1 / q := by
    field_simp [hq₀.ne', hq₁.ne']
  have hr : 1 - 1 / q = (q - 1) / q := by
    field_simp [hq₀.ne']
  rw [complementCurve, hs, singletonComplementIntegrand]
  rw [hr, Real.log_div hq₁.ne' hq₀.ne', Real.log_div one_ne_zero hq₀.ne', Real.log_one]
  field_simp [hq₀.ne', hlog.ne']
  ring

/-- The entropy comparison for a probability vector with one exceptional coordinate. -/
theorem singletonComplementCurve_nonneg {q t : ℝ} (hq : 3 ≤ q) (ht₀ : 1 / q ≤ t) (ht₁ : t ≤ 1) :
    let α := (q - 1) * (Real.log q - Real.log (q - 1)) / Real.log q
    0 ≤ singletonComplementIntegrand α t +
      (q - 1) * singletonComplementIntegrand α ((1 - t) / (q - 1)) := by
  let α := (q - 1) * (Real.log q - Real.log (q - 1)) / Real.log q
  change 0 ≤ complementCurve q α t
  have hq' : 2 < q := by linarith
  have hcont := continuous_complementCurve q α
  by_cases hneg : ∃ x ∈ Ioo (1 / q) t, deriv (complementCurve q α) x < 0
  · have hd (u : ℝ) (hu : u ∈ interior (Icc t 1)) :=
      let hu' : u ∈ Ioo t 1 := by simpa using hu
      hasDerivAt_complementCurve α hq' (ht₀.trans_lt hu'.1) hu'.2
    obtain ⟨x, hx, hn⟩ := hneg
    have hx₁ := hx.2.trans_le ht₁
    rw [(hasDerivAt_complementCurve α hq' hx.1 hx₁).deriv] at hn
    have hanti : AntitoneOn (complementCurve q α) (Icc t 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t 1) hcont.continuousOn
        (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ by
          have hu' : u ∈ Ioo t 1 := by simpa using hu
          rw [(hd u hu).deriv]
          exact complementSlope_nonpos_of_neg hq' (log_odds_pos hq' hx.1 hx₁)
            (log_odds_mono hq' hx.1 (hx.2.trans hu'.1).le hu'.2) hn)
    simpa only [complementCurve_one] using hanti
      (show t ∈ Icc t 1 from ⟨le_rfl, ht₁⟩) (show 1 ∈ Icc t 1 from ⟨ht₁, le_rfl⟩) ht₁
  · have hmono : MonotoneOn (complementCurve q α) (Icc (1 / q) t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (1 / q) t) hcont.continuousOn
        (fun u hu ↦ by
          have hu' : u ∈ Ioo (1 / q) t := by simpa using hu
          exact (hasDerivAt_complementCurve α hq' hu'.1 (hu'.2.trans_le ht₁)).differentiableAt
            |>.differentiableWithinAt)
        (fun x hx ↦ le_of_not_gt fun hnx ↦ hneg ⟨x, by simpa using hx, hnx⟩)
    simpa only [α, complementCurve_start hq'] using hmono
      (show 1 / q ∈ Icc (1 / q) t from ⟨le_rfl, ht₀⟩)
      (show t ∈ Icc (1 / q) t from ⟨ht₀, le_rfl⟩) ht₀

end

end Papers.arxiv_2607_10119
