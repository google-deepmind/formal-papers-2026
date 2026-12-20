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

public import Papers.arxiv_2611_05981.GraphPortion

/-!
# Two independent sites are far apart at any fixed distance
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Augmentation
open scoped Topology

variable {d r : ℕ} {α : ℝ}

/-- Probability of a close pair sampled with replacement. -/
@[expose] def closeMean (d r : ℕ) (i : Index) := rooted d i (portion r)

theorem slice_portion (r N : ℕ) (i : Index) :
    slice d i N (portion (r + 1)) ≤
      1 / (size d i.1 + 1 : ℝ) + ratio (size d i.1) d N *
        (↑(N * d) * closeMean d r (fewer 0 N i)) := by
  let μ := formulaLaw (fits d i.1) (i.2 - N)
  unfold slice sample
  refine E_le fun v _ ↦ ?_
  have h := E_mono (p := μ) fun y _ ↦ portion_ordered (positive d i.1)
    (Nat.le_of_succ_le (fits d i.1)) v y r N
  simp only [E_add, E_const, E_mul] at h
  exact h

theorem slice_portion_zero (h : Tendsto (closeMean d r) (density α) (𝓝 0)) (N : ℕ) :
    Tendsto (fun i ↦ slice d i N (portion (r + 1))) (density α) (𝓝 0) := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (size_limit d α)
  have he := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_mono (fun i ↦ le_add_of_nonneg_right (b := (1 : ℝ)) zero_le_one) hn)
  have hh := he.add (((ratio_limit d N).comp (size_limit d α)).mul
    ((h.comp (density_fewer α 0 N)).const_mul (↑(N * d) : ℝ)))
  rw [mul_zero, mul_zero, add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ ↦ ?_) (slice_portion r N)
  simp only [slice, sample]
  exact E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ (portion_mem _ _ _).1

theorem closeMean_zero (d r : ℕ) (α : ℝ) : Tendsto (closeMean d r) (density α) (𝓝 0) := by
  induction r with
  | zero =>
    have he : closeMean d 0 = fun i : Index ↦ 1 / (size d i.1 : ℝ) := by
      funext i
      simp only [closeMean, rooted, random, E, portion, variableBall, card_singleton,
        Nat.cast_one, ← sum_mul, CoreLaw.Dist.total, one_mul]
    rw [he]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (size_limit d α))
  | succ r ih =>
    refine rooted_limit (f := fun _ ↦ portion (r + 1)) (g := fun _ ↦ 0) (b := 1)
      (fun _ F i ↦ ?_) (slice_portion_zero ih) ?_
    · have h := portion_mem (r + 1) F i
      exact (abs_of_nonneg h.1).le.trans h.2
    simp only [mul_zero, sum_const_zero]
    exact tendsto_const_nhds

end

end

end Papers.arxiv_2611_05981.GraphLaw
