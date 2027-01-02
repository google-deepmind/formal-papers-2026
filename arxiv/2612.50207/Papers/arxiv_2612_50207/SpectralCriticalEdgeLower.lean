/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CandidateEdgeMinimum
public import Papers.arxiv_2612_50207.OracleExteriorAtSignal
import Mathlib.Tactic

/-! # The bulk edge below the limiting spectral level in Corollary C.5 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open SphericalPath

private theorem marginal_factor_pos {g x w : ℝ} (hg : 0 < g) (hx : 0 < x) (hw : 0 ≤ w) :
    0 < w + z g x w := by
  obtain ⟨_,hz,heq⟩ := scalar_root_spec hg hx hw
  obtain ⟨hone,hg'⟩ := lt_min_iff.mp hz
  exact pos_of_mul_pos_right (heq.symm ▸ mul_pos (sub_pos.mpr hg') (sub_pos.mpr hone)) hx.le

private theorem marginal_factor_lt_of_penalty_lt {g x X w : ℝ}
    (hg : 0 < g) (hx : 0 < x) (hlt : x < X) (hw : 0 ≤ w) :
    w + z g X w < w + z g x w := by
  let u := z g x w
  let v := z g X w
  have hX := hx.trans hlt
  obtain ⟨_,hu,h₁⟩ := scalar_root_spec hg hx hw
  obtain ⟨_,hv,h₂⟩ := scalar_root_spec hg hX hw
  change x*(w+u) = (g-u)*(1-u) at h₁
  change X*(w+v) = (g-v)*(1-v) at h₂
  have hpos : 0 < w+u := marginal_factor_pos hg hx hw
  by_contra! h
  have huv : u ≤ v := by exact (le_of_add_le_add_left h)
  have hprod : (g-v)*(1-v) ≤ (g-u)*(1-u) := mul_le_mul
    (sub_le_sub_left huv _) (sub_le_sub_left huv _)
    (sub_pos.mpr (lt_min_iff.mp hv).1).le (sub_pos.mpr (lt_min_iff.mp hu).2).le
  exact ((mul_lt_mul_of_pos_right hlt hpos).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add_right huv w) hX.le)).not_ge
    (h₂.trans_le (hprod.trans_eq h₁.symm))

/-- Increasing both positive penalties strictly decreases the candidate bulk edge.
Evaluate the squared level at the minimizing coordinate of the smaller penalties. -/
theorem candidateEdge_lt_of_penalties_lt {g k x y X Y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hxX : x < X) (hyY : y < Y) :
    (candidateEdgeValues g k (X,Y)).1 < (candidateEdgeValues g k (x,y)).1 := by
  let w := stationaryPoint g k (x,y)
  have hw : 0 < w := (stationaryPoint_spec (p := (x,y)) hg hk hx hy).1
  have hX := hx.trans hxX
  have hY := hy.trans hyY
  have hnum : (w+z g X w)*(w+z k Y w) < (w+z g x w)*(w+z k y w) :=
    (mul_lt_mul_of_pos_right (marginal_factor_lt_of_penalty_lt hg hx hxX hw.le)
      (marginal_factor_pos hk hY hw.le)).trans
      (mul_lt_mul_of_pos_left (marginal_factor_lt_of_penalty_lt hk hy hyY hw.le)
        (marginal_factor_pos hg hx hw.le))
  have htrial : scalarSpectralSq g k X Y w < scalarSpectralSq g k x y w :=
    div_lt_div_of_pos_right hnum (by positivity)
  apply (Real.le_sqrt_of_sq_le (candidateEdge_sq_le_scalarSpectralSq hg hk hX hY hw)).trans_lt
  exact Real.sqrt_lt_sqrt (Real.sqrt_pos.mp (scalar_dyson_solution hg hk hX hY hw).1).le htrial

/-- At critical auxiliary correlation κ, every fixed level strictly between zero and
(1−κ²)/κ gives trial penalties whose bulk edge lies strictly above κ. -/
theorem critical_lt_edge_of_level_lt {g k κ c : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hcrit : (κ^2)^2 = g*k)
    (hc : 0 < c) (hcL : c < (1-κ^2)/κ) :
    κ < (candidateEdgeValues g k (g*c/κ,k*c/κ)).1 := by
  have hpen {a : ℝ} (ha : 0 < a) : a*c/κ < oracleRidgePenalty a κ := by
    calc
      a*c/κ < a*((1-κ^2)/κ)/κ :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcL ha) hκ
      _ = _ := by unfold oracleRidgePenalty; ring
  exact (oracle_critical_edge hg hk hκ hκ₁ hcrit).symm.trans_lt
    (candidateEdge_lt_of_penalties_lt hg hk (div_pos (mul_pos hg hc) hκ)
      (div_pos (mul_pos hk hc) hκ) (hpen hg) (hpen hk))

end Papers.arxiv_2612_50207.SphericalDesign
