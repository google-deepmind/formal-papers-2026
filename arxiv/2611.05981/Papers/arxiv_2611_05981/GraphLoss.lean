module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.GraphCavity

/-!
# The graph and pinning limits in the one-step estimate
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {d K t N M : ℕ} {L u α b : ℝ}

theorem pinCost_zero (l : ℕ) :
    Tendsto (fun M : ℕ ↦ pinCost l M) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := l * ((l : ℝ) - 1) * log 2)).div_atTop
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).sqrt
  rw [sqrt_zero] at h
  exact h

theorem rare_zero (M : ℕ) (hL : 0 < L) : Tendsto (fun n ↦ rare n M L) atTop (𝓝 0) := by
  have h := tendsto_natCast_atTop_atTop.atTop_div_const (mul_pos (by norm_num) hL :
    0 < 4 * L)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul ((2 : ℝ) ^ M)
  rw [mul_zero] at he
  exact he

/-- Part of the error surviving the graph size limit at fixed M. -/
@[expose] def fixedLoss (d N M : ℕ) (a : ℝ) := 8 / a ^ N * pinCost (N * d) M

theorem fixedLoss_zero (d N : ℕ) (a : ℝ) :
    Tendsto (fun M ↦ fixedLoss d N M a) atTop (𝓝 0) := by
  have h := (pinCost_zero (N * d)).const_mul (8 / a ^ N)
  rw [mul_zero] at h
  exact h

theorem loss_limit (d N M : ℕ) (a : ℝ) (hL : 0 < L) :
    Tendsto (fun n ↦ localLoss n d N M a L) atTop (𝓝 (fixedLoss d N M a)) := by
  have hr := (rare_zero M hL).const_mul (16 / a ^ N)
  have hm := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (b := (1 : ℝ))
      zero_le_one) tendsto_natCast_atTop_atTop)).const_mul (M : ℝ)
  rw [mul_zero] at hr hm
  have he := ((tendsto_const_nhds (x := fixedLoss d N M a)).add hr).add hm
  rw [add_zero, add_zero] at he
  exact he

theorem slice_cavity (hd : 2 ≤ d) (hM : 0 < M) (hNK : N < K)
    (hW : Window d ((d + 1) * α)) (hL : 0 < L) (he : Enough d α L)
    (hu : u ∈ Set.Icc (0 : ℝ) (1 / 6)) (hU : u ≤ 1 / (64 * L ^ 2))
    (hb : UpperLimit (density α) (pinnedGraph d K t hM) b) :
    UpperLimit (density α) (fun i ↦ slice d i N
      (pinnedSite (positive d (more 1 i).1) hM K (t + 1)))
      (8 * coeff d u N * b + fixedLoss d N M (floorAt K t)) := by
  have h₁ : 0 < d := by omega
  have hp := (hb.comp (density_fewer α 0 N)).scale
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
      (coeff_nonneg d N (hu.2.trans (by norm_num : (1 : ℝ) / 6 ≤ 1 / 2))))
  have hl := (loss_limit d N M (floorAt K t) hL).comp (size_limit d α)
  have hr := (ratio_limit d N).comp (size_limit d α)
  have hx := (exceptional_zero h₁ hW.rate K t he).comp (density_fewer α 0 N)
  have hh := ((hp.add (UpperLimit.of_tendsto hl)).mul hr
    (fun _ ↦ ratio_nonneg _ _ _)).add (UpperLimit.of_tendsto hx)
  rw [one_mul, add_zero] at hh
  refine hh.of_le (Eventually.of_forall fun i ↦ ?_)
  let μ := formulaLaw (fits d i.1) (i.2 - N)
  simp only [slice, sample, pinnedGraph, random, Function.comp_apply, fewer, Nat.sub_zero]
  refine E_le fun v _ ↦ ?_
  have h := E_mono (p := μ) fun y _ ↦ cavity_bound hd (positive d i.1)
    (Nat.le_of_succ_le (fits d i.1)) hM v y hNK t _ (hW.free_envelope h₁ K t) hL hu hU
  simp only [E_add, E_mul, E_const] at h
  exact h

end

end

end Papers.arxiv_2611_05981.GraphLaw
