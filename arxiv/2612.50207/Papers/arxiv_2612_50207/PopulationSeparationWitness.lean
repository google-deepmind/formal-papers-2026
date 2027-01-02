/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeakGapLimitContinuity
public import Papers.arxiv_2612_50207.StationaryCurvature
import Mathlib.Tactic

/-! # A population sufficient condition for separation in Lemma B.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Matrix
open scoped Topology

/-- The scalar derivative is negative wherever the witness determinant is positive.
Its sign follows from the same marginal factors used in the curvature calculation. -/
theorem scalarSpectralSq_deriv_neg_of_stability_det_pos {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (hdet : 0 < (scalarStability g k x y w).det) : deriv (scalarSpectralSq g k x y) w < 0 := by
  let s := scale w
  let a := diagRatio g x w
  let b := diagRatio k y w
  let zx := SphericalPath.z g x w
  let zy := SphericalPath.z k y w
  have px : 0 < 1-zx := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.le).2.1).1
  have py : 0 < 1-zy := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.le).2.1).1
  have det := hdet
  rw [Matrix.det_fin_two] at det
  change 0 < (g-zx^2)*(k-zy^2) - (-(s*(1-zx)*(1-zy)))*(-(s*(1-zx)*(1-zy))) at det
  have hab : s^2 < a*b := by
    change s^2 < ((g-zx^2)/(1-zx)^2)*((k-zy^2)/(1-zy)^2)
    rw [div_mul_div_comm, lt_div_iff₀ (mul_pos (pow_pos px 2) (pow_pos py 2))]
    nlinarith only [det]
  have da : 0 < s+a := (marginal hg hx hw).2.1
  have db : 0 < s+b := (marginal hk hy hw).2.1
  have hweight : weight g x w + weight k y w - 1 < 0 := by
    change s/(s+a) + s/(s+b) - 1 < 0
    have eq : s/(s+a) + s/(s+b) - 1 = (s^2-a*b)/((s+a)*(s+b)) := by
      field_simp [da.ne',db.ne']
      ring
    rw [eq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hab) (mul_pos da db)
  rw [(q_derivative hg hk hx hy hw).deriv]
  have hq := Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1
  exact mul_neg_of_pos_of_neg (div_pos hq (by positivity)) hweight

/-- A positive witness satisfying the two inequalities of Lemma B.2 lies between
the informative signal coordinate and the edge coordinate. -/
theorem informative_of_population_witness {g k ρ w : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w)
    (hH : (scalarStability g k p.1 p.2 w).PosDef)
    (hr : scalarCriticalSquaredCorrelation g k p.1 p.2 w < ρ^2) :
    performanceCoordinate g k ρ p ∈ Ioo 0 w ∧ w < stationaryPoint g k p ∧
      scalarCriticalSquaredCorrelation g k p.1 p.2 (performanceCoordinate g k ρ p) = ρ^2 ∧
      (candidateEdgeValues g k p).1 < fullRootLimit g k ρ p := by
  have hd := scalarSpectralSq_deriv_neg_of_stability_det_pos hg hk hx hy hw hH.det_pos
  obtain ⟨e,he,_,hafter⟩ := exists_stationary_deriv_sign hg hk hx hy
  have hbefore : w < stationaryPoint g k p := by
    rw [show stationaryPoint g k p = e from he.csInf_eq]
    rcases lt_trichotomy w e with h | rfl | h
    · exact h
    · exact (hd.ne he.1.2).elim
    · exact (hd.asymm (hafter w h)).elim
  have anti := scalarCriticalSquaredCorrelation_strictAntiOn hg hk hx hy
  have hsup := (anti hw (hw.trans hbefore) hbefore).trans hr
  obtain ⟨hstar,heq⟩ := performanceCoordinate_outlier_spec hg hk hx hy hsup
  refine ⟨⟨hstar.1,?_⟩,hbefore,heq,(candidateEdge_lt_fullRootLimit_iff hg hk hx hy).mpr hsup⟩
  exact lt_of_not_ge fun h ↦ hr.not_ge (heq ▸ anti.antitoneOn hw hstar.1 h)

/-- The minimum of the limiting root gap is attained and positive. Only the existence
of a witness at each penalty is needed, so a continuous witness on K suffices. -/
theorem population_witness_minimum_gap {g k ρ : ℝ} {K : Set (ℝ × ℝ)}
    (hg : 0 < g) (hk : 0 < k) (hK : IsCompact K) (hne : K.Nonempty)
    (hp : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2)
    (hw : ∀ p ∈ K, ∃ w > 0, (scalarStability g k p.1 p.2 w).PosDef ∧
      scalarCriticalSquaredCorrelation g k p.1 p.2 w < ρ^2) :
    let gap := fun p ↦ fullRootLimit g k ρ p - (candidateEdgeValues g k p).1
    ∃ p ∈ K, IsMinOn gap K p ∧ 0 < gap p := by
  intro gap
  have cont : ContinuousOn gap K := by
    intro p hpk
    obtain ⟨hx,hy⟩ := hp p hpk
    exact ((fullRootLimit_continuousAt hg hk hx hy).sub
      ((candidateEdgeValues_analyticOnNhd hg hk p ⟨hx,hy⟩).continuousAt.fst)).continuousWithinAt
  obtain ⟨p,hpk,hmin⟩ := hK.exists_isMinOn hne cont
  obtain ⟨w,hw',hH,hr⟩ := hw p hpk
  exact ⟨p,hpk,hmin,sub_pos.mpr
    (informative_of_population_witness hg hk (hp p hpk).1 (hp p hpk).2 hw' hH hr).2.2.2⟩

end Papers.arxiv_2612_50207.SphericalDesign
