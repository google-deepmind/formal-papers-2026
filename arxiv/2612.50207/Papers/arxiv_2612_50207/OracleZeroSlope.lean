/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalDysonScalar
public import Papers.arxiv_2612_50207.PosteriorRidgeIdentity
import Mathlib.Tactic

/-! # The scalar spectral derivative at zero overlaps -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open SphericalPath

/-- At zero overlaps the smaller marginal quadratic root is zero. Its
derivative has a rational expression at the oracle penalty. -/
private theorem oracle_zero_marginal {g r : ℝ} (hg : 0 < g) (hr : 0 < r) (hr₁ : r < 1) :
    let l := g*(1-r)/r
    let w := r/(1-r)
    z g l w = 0 ∧ HasDerivAt (z g l) (-g*(1-r)/(g+r)) w := by
  intro l w
  have hs := sub_pos.mpr hr₁
  have hl : 0 < l := div_pos (mul_pos hg hs) hr
  have hw : 0 < w := div_pos hr hs
  have hlw : l*w = g := by dsimp [l,w]; field_simp
  have hroot : Real.sqrt ((1+g+l)^2-4*g+4*l*w) = 1+g+l := by
    rw [show (1+g+l)^2-4*g+4*l*w = (1+g+l)^2 by linarith only [hlw]]
    exact Real.sqrt_sq (by positivity)
  refine ⟨by simp [z, hroot], ?_⟩
  have hd := ((scalarXi_hasDerivAt hg hl hw.le).const_mul l).const_sub g
  rw [hroot] at hd
  apply (hd.congr_of_eventuallyEq ?_).congr_deriv
  · change -(l * (1/(1+g+l))) = _
    have he : (1+g+l)*r = g+r := by dsimp [l]; field_simp; ring
    have hgr : g+r ≠ 0 := (add_pos hg hr).ne'
    field_simp [hgr, (by positivity : 1+g+l ≠ 0)]
    have hprod : l*r = g*(1-r) := by dsimp [l]; field_simp
    linear_combination l*he - (1+g+l)*hprod
  · filter_upwards with s
    dsimp [scalarXi]
    field_simp
    ring

/-- Write r=ρ². At the zero-overlap solution the sign of the derivative of the
squared spectral parameter is the sign of r²−γₓγᵧ, including equality. -/
theorem oracle_zero_slope {g k ρ : ℝ} (hg : 0 < g) (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    let r := ρ^2
    deriv (scalarSpectralSq g k (oracleRidgePenalty g ρ) (oracleRidgePenalty k ρ))
      (r/(1-r)) = (1-r)^2*(r^2-g*k)/((g+r)*(k+r)) := by
  intro r
  have hr : 0 < r := sq_pos_of_pos hρ
  have hr₁ : r < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
  let w := r/(1-r)
  let x := oracleRidgePenalty g ρ
  let y := oracleRidgePenalty k ρ
  have hs := sub_pos.mpr hr₁
  have hw : 0 < w := div_pos hr hs
  have hsum : 0 < 1+w := by positivity
  have hx : z g x w = 0 ∧ HasDerivAt (z g x) (-g*(1-r)/(g+r)) w :=
    oracle_zero_marginal hg hr hr₁
  have hy : z k y w = 0 ∧ HasDerivAt (z k y) (-k*(1-r)/(k+r)) w :=
    oracle_zero_marginal hk hr hr₁
  have h := (((hasDerivAt_id w).fun_add hx.2).fun_mul
    ((hasDerivAt_id w).fun_add hy.2)).fun_div
      ((hasDerivAt_id w).fun_mul ((hasDerivAt_id w).const_add 1)) (mul_pos hw hsum).ne'
  apply h.deriv.trans
  dsimp
  rw [hx.1, hy.1, add_zero]
  have he : 1+w = 1/(1-r) := by dsimp [w]; field_simp; ring
  rw [he]
  dsimp [w]
  field_simp [hs.ne', hr.ne', (add_pos hg hr).ne', (add_pos hk hr).ne']
  ring

end Papers.arxiv_2612_50207.SphericalDesign
