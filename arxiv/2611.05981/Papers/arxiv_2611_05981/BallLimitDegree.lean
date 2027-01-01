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

public import Papers.arxiv_2611_05981.BallLimitTree

/-!
# Uniform total variation convergence of the incident degree
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {d : ℕ} {α C : ℝ}

/-- Average degree of the limiting ordinary graph. -/
@[expose] def rate (d : ℕ) (α : ℝ) := ((d : ℝ) + 1) * α

theorem rate_nonneg (d : ℕ) (hα : 0 ≤ α) : 0 ≤ rate d α := mul_nonneg (by positivity) hα

theorem degree_sum (d : ℕ) (i : Index) (f : ℕ → ℝ) :
    HasSum (fun j ↦ degree d i j * f j) (combine d i f) := by
  unfold combine
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  have he : i.2 < j := by simp only [mem_range] at hj; omega
  simp [degree, bin, Nat.choose_eq_zero_of_lt he]

theorem degree_one (d : ℕ) (i : Index) : HasSum (degree d i) 1 := by
  simpa only [combine, mul_one, degree_total] using degree_sum d i (fun _ ↦ 1)

/-- Twice the total variation distance of the incident degree distributions. -/
@[expose] def degreeGap (d : ℕ) (α : ℝ) (i : Index) :=
  ∑' j, |degree d i j - pois (rate d α) j|

theorem gap_nonneg (d : ℕ) (α : ℝ) (i : Index) : 0 ≤ degreeGap d α i :=
  tsum_nonneg fun _ ↦ abs_nonneg _

theorem gap_bound (hα : 0 ≤ α) (d : ℕ) (i : Index) (K : ℕ) :
    degreeGap d α i ≤ 2 - 2 * ∑ j ∈ range K, min (degree d i j) (pois (rate d α) j) := by
  let z := fun j ↦ min (degree d i j) (pois (rate d α) j)
  have hz (j) : 0 ≤ z j := le_min (degree_pos d i _) (pois_nonneg (rate_nonneg d hα) _)
  have hs : Summable z :=
    Summable.of_nonneg_of_le hz (fun _ ↦ min_le_left _ _) (degree_one d i).summable
  have he := ((degree_one d i).add (pois_total (rate d α))).sub (hs.hasSum.mul_left 2)
  have hp (a b : ℝ) : a + b - 2 * min a b = |a - b| := by
    rcases le_total a b with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  have hh : degreeGap d α i = 1 + 1 - 2 * ∑' j, z j := by
    unfold degreeGap
    simp only [← hp]
    exact he.tsum_eq
  rw [hh, one_add_one_eq_two]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (range K) fun j _ ↦ hz _) (by norm_num)) _

theorem gap_limit (d : ℕ) (hα : 0 ≤ α) : Tendsto (degreeGap d α) (density α) (𝓝 0) := by
  refine UpperLimit.zero ?_ (gap_nonneg _ _)
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).sub
    ((pois_total (rate d α)).tendsto_sum_nat.const_mul 2)
  rw [mul_one, sub_self] at ht
  refine UpperLimit.close ht (Eventually.of_forall fun K ↦ ?_)
  have he (j : ℕ) : Tendsto (fun i ↦ min (degree d i j) (pois (rate d α) j))
      (density α) (𝓝 (pois (rate d α) j)) := by
    have hi : Tendsto (fun i ↦ degree d i j) (density α) (𝓝 (pois (rate d α) j)) :=
      incident_limit d j α
    simpa only [min_self] using hi.min (tendsto_const_nhds (x := pois (rate d α) j))
  exact UpperLimit.of_le_of_tendsto (tendsto_const_nhds.sub
    ((tendsto_finsetSum (range K) (fun j _ ↦ he j)).const_mul 2))
      (fun i ↦ gap_bound hα _ i _)

theorem combine_gap (hα : 0 ≤ α) (d : ℕ) (i : Index) {g : ℕ → ℝ} (hg : Bdd C g) :
    |combine d i g - mixDegree (rate d α) g| ≤ degreeGap d α i * C := by
  have ht := (degree_sum d i g).sub (mix_summable (rate_nonneg d hα) hg).hasSum
  have hs := ((degree_one d i).sub (pois_total (rate d α))).summable.abs
  rw [← Real.norm_eq_abs, mixDegree, ← ht.tsum_eq, degreeGap, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans
    (ht.summable.norm.tsum_le_tsum ?_ (hs.mul_right C))
  intro j
  simp only [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)

end

end

end Papers.arxiv_2611_05981.BallLimit
