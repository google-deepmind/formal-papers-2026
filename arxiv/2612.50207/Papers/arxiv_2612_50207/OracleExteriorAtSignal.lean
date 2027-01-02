/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleOverlapSlope
public import Papers.arxiv_2612_50207.OracleZeroSlope
public import Papers.arxiv_2612_50207.SphericalPathExteriorWitness
public import Papers.arxiv_2612_50207.InformativeOverlapExistence
import Mathlib.Tactic

/-! # The exterior Dyson solution at the limiting oracle ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set

private theorem oracle_penalty_pos {g ρ : ℝ} (hg : 0 < g) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    0 < oracleRidgePenalty g ρ := by
  exact div_pos (mul_pos hg (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2
    (by rwa [abs_of_pos hρ])))) (sq_pos_of_pos hρ)

private theorem scalar_before_of_deriv_neg {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hd : deriv (scalarSpectralSq g k x y) w < 0) : w < stationaryPoint g k (x,y) := by
  obtain ⟨e,he,_,hright⟩ := exists_stationary_deriv_sign hg hk hx hy
  rw [show stationaryPoint g k (x,y) = e from he.csInf_eq]
  rcases lt_trichotomy w e with h | rfl | h
  · exact h
  · exact (hd.ne he.1.2).elim
  · exact ((hright w h).not_gt hd).elim

private theorem oracle_exterior_before {g k ρ X Y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hX : X ∈ Ico (0 : ℝ) 1) (hY : Y ∈ Ico (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y)
    (hb : oracleOverlapParameter ρ X Y <
      stationaryPoint g k (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ)) :
    let x := oracleRidgePenalty g ρ
    let y := oracleRidgePenalty k ρ
    let a := ρ/(1-ρ^2)
    (candidateEdgeValues g k (x,y)).1 < ρ ∧
      exteriorTracePair g k x y ρ = (a*(1-X),a*(1-Y)) := by
  intro x y a
  let w := oracleOverlapParameter ρ X Y
  obtain ⟨hw,hq,hu,hv⟩ := oracle_overlap_scalar_solution hg hk hρ hρ₁ hX hY he
  have hl : scalarSpectral g k x y w = ρ := by
    change Real.sqrt (scalarSpectralSq g k x y w) = ρ
    rw [← hq, Real.sqrt_sq hρ.le]
  obtain ⟨hlevel,hinv⟩ := exteriorScalarInverse_at_scalarSpectral (p := (x,y)) hg hk
    (oracle_penalty_pos hg hρ hρ₁) (oracle_penalty_pos hk hρ hρ₁) ⟨hw,hb⟩
  change (candidateEdgeValues g k (x,y)).1 < scalarSpectral g k x y w at hlevel
  change exteriorScalarInverse g k (x,y) (scalarSpectral g k x y w) = w at hinv
  rw [hl] at hlevel hinv
  refine ⟨hlevel, ?_⟩
  unfold exteriorTracePair
  rw [hinv]
  exact Prod.ext ((div_eq_iff hρ.ne').2 (hu.symm.trans (mul_comm ..)))
    ((div_eq_iff hρ.ne').2 (hv.symm.trans (mul_comm ..)))

/-- Below the detection threshold the zero overlaps give the exterior solution. -/
theorem oracle_subcritical_exterior {g k ρ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hsub : (ρ^2)^2 < g*k) :
    let x := oracleRidgePenalty g ρ
    let y := oracleRidgePenalty k ρ
    let a := ρ/(1-ρ^2)
    (candidateEdgeValues g k (x,y)).1 < ρ ∧ exteriorTracePair g k x y ρ = (a,a) := by
  have hzero : oracleOverlapEquations g k (ρ^2) 0 0 := by simp [oracleOverlapEquations]
  have hz : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have hr := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]) : ρ^2 < 1)
  have hs := oracle_zero_slope hg hk hρ hρ₁
  have hd : deriv (scalarSpectralSq g k (oracleRidgePenalty g ρ) (oracleRidgePenalty k ρ))
      (ρ^2/(1-ρ^2)) < 0 := by
    rw [hs]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hr) (sub_neg.mpr hsub))
      (mul_pos (add_pos hg (sq_pos_of_pos hρ)) (add_pos hk (sq_pos_of_pos hρ)))
  have hb := scalar_before_of_deriv_neg hg hk
    (oracle_penalty_pos hg hρ hρ₁) (oracle_penalty_pos hk hρ hρ₁) hd
  have hw : oracleOverlapParameter ρ 0 0 = ρ^2/(1-ρ^2) := by simp [oracleOverlapParameter]
  simpa only [sub_zero, mul_one] using
    oracle_exterior_before hg hk hρ hρ₁ hz hz hzero (by simpa only [hw] using hb)

/-- Above the detection threshold the unique interior overlap pair gives the exterior
solution. The zero pair gives a second scalar solution on the increasing branch. -/
theorem oracle_informative_exterior {g k ρ X Y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) :
    let x := oracleRidgePenalty g ρ
    let y := oracleRidgePenalty k ρ
    let a := ρ/(1-ρ^2)
    (candidateEdgeValues g k (x,y)).1 < ρ ∧
      exteriorTracePair g k x y ρ = (a*(1-X),a*(1-Y)) :=
  oracle_exterior_before hg hk hρ hρ₁ ⟨hX.1.le,hX.2⟩ ⟨hY.1.le,hY.2⟩ he
    (oracle_informative_before_stationary hg hk hρ hρ₁ hX hY he).1

/-- At the detection threshold the zero-overlap coordinate is precisely the
stationary point, so its spectral level is the edge. -/
theorem oracle_critical_edge {g k ρ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hcrit : (ρ^2)^2 = g*k) :
    (candidateEdgeValues g k (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ)).1 = ρ := by
  let x := oracleRidgePenalty g ρ
  let y := oracleRidgePenalty k ρ
  let w := oracleOverlapParameter ρ 0 0
  have hzero : oracleOverlapEquations g k (ρ^2) 0 0 := by simp [oracleOverlapEquations]
  have hz : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  obtain ⟨hw,hq,_,_⟩ := oracle_overlap_scalar_solution hg hk hρ hρ₁ hz hz hzero
  have hder : deriv (scalarSpectralSq g k x y) w = 0 := by
    change deriv (scalarSpectralSq g k (oracleRidgePenalty g ρ) (oracleRidgePenalty k ρ))
      (oracleOverlapParameter ρ 0 0) = 0
    simp only [oracleOverlapParameter, mul_zero, sub_zero, mul_one, oracle_zero_slope hg hk hρ hρ₁,
      hcrit, sub_self, zero_div]
  have hx := oracle_penalty_pos hg hρ hρ₁
  have hy := oracle_penalty_pos hk hρ hρ₁
  have hw' : stationaryPoint g k (x,y) = w := (existsUnique_positive_stationary hg hk hx hy).unique
    (stationaryPoint_spec (p := (x,y)) hg hk hx hy) ⟨hw,hder⟩
  change Real.sqrt (scalarSpectralSq g k x y (stationaryPoint g k (x,y))) = ρ
  rw [hw', ← hq, Real.sqrt_sq hρ.le]

/-- At the limiting oracle penalties the signal is strictly above the bulk edge
if and only if it is away from the detection threshold. -/
theorem oracle_edge_lt_signal_iff {g k ρ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    (candidateEdgeValues g k (oracleRidgePenalty g ρ,oracleRidgePenalty k ρ)).1 < ρ ↔
      (ρ^2)^2 ≠ g*k := by
  refine ⟨fun h heq ↦ h.ne (oracle_critical_edge hg hk hρ hρ₁ heq), ?_⟩
  intro hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (oracle_subcritical_exterior hg hk hρ hρ₁ h).1
  · have hr : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
    obtain ⟨X,Y,hX,hX₁,hY,hY₁,he⟩ := exists_informative_overlaps g k (ρ^2) hg hk
      (sq_pos_of_pos hρ) hr h
    exact (oracle_informative_exterior hg hk hρ hρ₁ ⟨hX,hX₁⟩ ⟨hY,hY₁⟩ he).1

end Papers.arxiv_2612_50207.SphericalDesign
