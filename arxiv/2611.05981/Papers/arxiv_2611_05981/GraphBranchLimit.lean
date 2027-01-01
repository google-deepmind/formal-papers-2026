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

public import Papers.arxiv_2611_05981.GraphBranchCost
public import Papers.arxiv_2611_05981.GraphDiscrepancy

/-!
# The fraction of roots without a tree decomposition vanishes
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Augmentation
open scoped Topology

variable {d N K r : ℕ} {α b D : ℝ}

/-- Probability a random site fails the cutoff tree test. -/
@[expose] def failure (d K r : ℕ) (i : Index) := rooted d i (failed K r)

/-- Iterated union bound for overflow on the limiting Poisson tree. -/
@[expose] def overflow (d : ℕ) (D : ℝ) (K : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => tail D K + D * d * overflow d D K r

theorem overflow_pos (d K r : ℕ) (hD : 0 ≤ D) : 0 ≤ overflow d D K r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [overflow]
    exact add_nonneg (tail_nonneg hD _) (mul_nonneg (mul_nonneg hD (by positivity)) ih)

theorem overflow_zero (d r : ℕ) (D : ℝ) :
    Tendsto (fun K ↦ overflow d D K r) atTop (𝓝 0) := by
  induction r with
  | zero => exact tendsto_const_nhds
  | succ r ih =>
    have h := (tail_zero D).add (ih.const_mul (D * d))
    rw [mul_zero, add_zero] at h
    exact h

theorem slice_failed (hNK : N < K) (h : UpperLimit (density α) (failure d K r) b) :
    UpperLimit (density α) (fun i ↦ slice d i N (failed K (r + 1))) (↑(N * d) * b) := by
  have ht := density_fewer α 0 N
  have hc := ((closeMean_zero d (r + r) α).comp ht).const_mul (↑(N * d) : ℝ)
  have hh := ((h.comp ht).scale (Nat.cast_nonneg (N * d))).add
    (UpperLimit.of_tendsto (hc.const_mul (↑(N * d) : ℝ)))
  have hl := hh.mul ((ratio_limit d N).comp (size_limit d α)) (fun _ ↦ ratio_nonneg _ _ _)
  rw [mul_zero, mul_zero, add_zero, one_mul] at hl
  refine hl.of_le (Eventually.of_forall fun i ↦ ?_)
  let μ := formulaLaw (fits d i.1) (i.2 - N)
  simp only [slice, sample]
  refine E_le fun v _ ↦ ?_
  have he := E_mono (p := μ) fun y _ ↦ failed_ordered (positive d i.1)
    (Nat.le_of_succ_le (fits d i.1)) hNK v y r
  simp only [E_mul, E_add] at he
  exact he

theorem charge_sum (d K : ℕ) (hD : 0 ≤ D) (hb : 0 ≤ b) :
    ∑ j ∈ range K, pois D j * (↑(j * d) * b) ≤ D * d * b := by
  have hs : HasSum (fun j : ℕ ↦ pois D j * (↑(j * d) * b)) (D * d * b) :=
    (((pois_mean D).mul_right (d : ℝ)).mul_right b).congr_fun fun j ↦ by
      rw [Nat.cast_mul]
      ring
  exact (hs.summable.sum_le_tsum (range K) (fun i _ ↦ mul_nonneg (pois_nonneg hD i)
    (mul_nonneg (by positivity) hb))).trans_eq hs.tsum_eq

theorem failure_upper (d K r : ℕ) (hα : 0 ≤ α) :
    UpperLimit (density α) (failure d K r) (overflow d ((d + 1) * α) K r) := by
  induction r with
  | zero =>
    have h : failure d K 0 = fun _ ↦ 0 := by
      funext i
      unfold failure rooted random
      have he (F : Graph d i) : failed K 0 F = fun _ ↦ 0 := by
        funext v
        simp [failed, Branch]
      simp only [he, E_const]
    rw [h]
    exact UpperLimit.const _ _
  | succ r ih =>
    have hD : 0 ≤ (d + 1) * α := mul_nonneg (by positivity) hα
    have hf (i : Index) (F : Graph d i) (v) : |failed K (r + 1) F v| ≤ 1 := by
      have hh := failed_mem K (r + 1) F v
      exact (abs_of_nonneg hh.1).le.trans hh.2
    have he := rooted_upper K (u := fun _ ↦ failed K (r + 1)) (g := fun j ↦
      ↑(j * d) * overflow d ((d + 1) * α) K r) hf fun _ hj ↦ slice_failed (mem_range.mp hj) ih
    rw [mul_one] at he
    rw [overflow]
    exact he.mono (add_le_add le_rfl (charge_sum d K hD (overflow_pos d K r hD)))

end

end

end Papers.arxiv_2611_05981.GraphLaw
