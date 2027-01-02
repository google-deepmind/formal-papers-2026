/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleOverlapDyson
public import Papers.arxiv_2612_50207.AnalyticStationaryPoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # The informative preimage of the oracle spectral level -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set

private theorem stationary_between_equal_levels {g k : ℝ} {p : ℝ × ℝ} {a b : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (ha : 0 < a) (hab : a < b)
    (heq : scalarSpectralSq g k p.1 p.2 b = scalarSpectralSq g k p.1 p.2 a) :
    a < stationaryPoint g k p ∧ stationaryPoint g k p < b := by
  let q := scalarSpectralSq g k p.1 p.2
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope q hab
    (fun w hw ↦ (scalarSpectralSq_analyticAt hg hk hx hy (ha.trans_le hw.1)).continuousAt.continuousWithinAt)
    (fun w hw ↦ (scalarSpectralSq_analyticAt hg hk hx hy (ha.trans hw.1)).differentiableAt.differentiableWithinAt)
  have hstat : deriv q c = 0 := by simpa only [q, heq, sub_self, zero_div] using hd
  have huniq := existsUnique_positive_stationary hg hk hx hy
  have hc' : c = stationaryPoint g k p := huniq.unique ⟨ha.trans hc.1,hstat⟩
    (stationaryPoint_spec hg hk hx hy)
  exact hc' ▸ hc

private theorem informative_parameter_lt_zero {ρ X Y : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hx : X ∈ Ioo (0 : ℝ) 1) (hy : Y ∈ Ioo (0 : ℝ) 1) :
    oracleOverlapParameter ρ X Y < oracleOverlapParameter ρ 0 0 := by
  let r := ρ^2
  have hr : 0 < r := sq_pos_of_pos hρ
  have hr₁ : r < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
  have hprod : r*Y < 1 := ((mul_lt_mul_of_pos_left hy.2 hr).trans_eq (mul_one _)).trans hr₁
  have hY : (1-X)*(1-Y) < 1-X := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (show 1-Y < 1 by linarith [hy.1])
      (sub_pos.mpr hx.2)
  have hΔ : 1-X < 1-r*X*Y := by
    nlinarith only [mul_lt_mul_of_pos_left hprod hx.1]
  have hD := (sub_pos.mpr hx.2).trans hΔ
  have hsm := mul_lt_mul_of_pos_left (hY.trans hΔ) hr
  change r*(1-X)*(1-Y)/((1-r)*(1-r*X*Y)) < r*(1-0)*(1-0)/((1-r)*(1-r*0*0))
  simp only [mul_zero, sub_zero, mul_one]
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr hr₁) hD) (sub_pos.mpr hr₁)]
  nlinarith only [mul_lt_mul_of_pos_right hsm (sub_pos.mpr hr₁)]

/-- The zero overlaps and the informative overlaps give the same spectral level.
The informative parameter is smaller, so Rolle's theorem places the unique
stationary point strictly between these two preimages. -/
theorem oracle_informative_before_stationary {g k ρ X Y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hx : X ∈ Ioo (0 : ℝ) 1) (hy : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) :
    let p := (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ)
    oracleOverlapParameter ρ X Y < stationaryPoint g k p ∧
      stationaryPoint g k p < oracleOverlapParameter ρ 0 0 := by
  intro p
  have hr : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have hp {s : ℝ} (hs : 0 < s) : 0 < oracleRidgePenalty s ρ :=
    div_pos (mul_pos hs hr) (sq_pos_of_pos hρ)
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  have e0 : oracleOverlapEquations g k (ρ^2) 0 0 := by simp [oracleOverlapEquations]
  obtain ⟨hw, hq, _⟩ := oracle_overlap_scalar_solution hg hk hρ hρ₁
    (show X ∈ Ico 0 1 from ⟨hx.1.le,hx.2⟩) (show Y ∈ Ico 0 1 from ⟨hy.1.le,hy.2⟩) he
  obtain ⟨_, hq₀, _⟩ := oracle_overlap_scalar_solution hg hk hρ hρ₁ h0 h0 e0
  exact stationary_between_equal_levels (p := p) hg hk (hp hg) (hp hk) hw
    (informative_parameter_lt_zero hρ hρ₁ hx hy) (hq₀.symm.trans hq)

end Papers.arxiv_2612_50207.SphericalDesign
