/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorDysonTraceUnits
public import Papers.arxiv_2612_50207.SphericalDysonScalar
import Mathlib.Tactic

/-! # The two Dyson equations at the limiting oracle penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

/-- The scalar coordinate of the solution associated with the prescribed overlaps. -/
noncomputable def oracleOverlapParameter (ρ X Y : ℝ) : ℝ :=
  ρ^2*(1-X)*(1-Y)/((1-ρ^2)*(1-ρ^2*X*Y))

/-- At the oracle penalties either overlap solution gives the two marginal Dyson
equations and an explicit positive scalar parameter. -/
theorem oracle_overlap_bulk_dyson {g k ρ X Y : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hX : X ∈ Set.Ico 0 1) (hY : Y ∈ Set.Ico 0 1) (he : oracleOverlapEquations g k (ρ^2) X Y) :
    let a := ρ/(1-ρ^2)
    let u := a*(1-X)
    let v := a*(1-Y)
    let w := oracleOverlapParameter ρ X Y
    0 < w ∧ BulkDysonEquations g k (oracleRidgePenalty g ρ) (oracleRidgePenalty k ρ) ρ u v ∧
      dysonParameter ρ u v = w := by
  intro a u v w
  have hr : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
  have hd := sub_pos.mpr hr
  have hΔ : 0 < 1-ρ^2*X*Y := by
    apply sub_pos.mpr
    calc
      ρ^2*X*Y ≤ ρ^2*X := mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hX.1) hY.2.le
      _ ≤ ρ^2 := mul_le_of_le_one_right (sq_nonneg _) hX.2.le
      _ < 1 := hr
  have ha : 0 < a := div_pos hρ hd
  have scaled := oracle_scaled_dysonTraceMatrix ρ X Y hρ.ne' hd.ne' hΔ.ne'
  rw [oraclePosteriorTraceMatrix_entries _ _ _ hρ.ne' hΔ.ne'] at scaled
  have row (g s other F : ℝ) (hs : s < 1)
      (hsF : a*F = ρ^2*other/(1-ρ^2*X*Y))
      (ho : g*s/(1-s) = ρ^2*other/(1-ρ^2*X*Y)) :
      g/(a*(1-s)) = ρ*oracleRidgePenalty g ρ + F := by
    apply mul_left_cancel₀ ha.ne'
    rw [mul_add, hsF, ← ho]
    have hp : a*(ρ*oracleRidgePenalty g ρ) = g := by
      dsimp [a,oracleRidgePenalty]
      field_simp [hρ.ne',hd.ne']
    rw [hp]
    field_simp [ha.ne', (sub_pos.mpr hs).ne']
    ring
  refine ⟨div_pos (mul_pos (mul_pos (sq_pos_of_pos hρ) (sub_pos.mpr hX.2))
    (sub_pos.mpr hY.2)) (mul_pos hd hΔ), ⟨?_, ?_⟩, ?_⟩
  · exact row g X Y _ hX.2 (congrFun (congrFun scaled 0) 0) he.1
  · exact row k Y X _ hY.2 (congrFun (congrFun scaled 1) 1) he.2
  · have hD : dysonDenom ρ u v = (1-ρ^2*X*Y)/(1-ρ^2) := by
      dsimp [dysonDenom, u, v, a]
      field_simp [hd.ne']
      ring
    rw [dysonParameter, hD]
    dsimp [w,oracleOverlapParameter,u,v,a]
    field_simp [hd.ne', hΔ.ne']

/-- In scalar coordinates the level is exactly the squared population correlation,
and the two marginal coordinates are the proposed overlap traces in ridge units. -/
theorem oracle_overlap_scalar_solution {g k ρ X Y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hX : X ∈ Set.Ico 0 1) (hY : Y ∈ Set.Ico 0 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) :
    let a := ρ/(1-ρ^2)
    let x := oracleRidgePenalty g ρ
    let y := oracleRidgePenalty k ρ
    let w := oracleOverlapParameter ρ X Y
    0 < w ∧ ρ^2 = scalarSpectralSq g k x y w ∧
      ρ*(a*(1-X)) = scalarXi g x w ∧ ρ*(a*(1-Y)) = scalarXi k y w := by
  intro a x y w
  have hd : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have ha : 0 < a := div_pos hρ hd
  have hx : 0 < x := div_pos (mul_pos hg hd) (sq_pos_of_pos hρ)
  have hy : 0 < y := div_pos (mul_pos hk hd) (sq_pos_of_pos hρ)
  obtain ⟨hw, hsol, hpar⟩ := oracle_overlap_bulk_dyson hρ hρ₁ hX hY he
  exact ⟨hw, (bulkDyson_iff_scalar hg hk hx hy hρ (mul_pos ha (sub_pos.mpr hX.2))
    (mul_pos ha (sub_pos.mpr hY.2)) hw).mp ⟨hsol,hpar⟩⟩

end Papers.arxiv_2612_50207.SphericalDesign
