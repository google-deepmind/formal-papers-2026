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

public import Papers.arxiv_2611_05981.UpdateApproximation

/-!
# Exponential accuracy of the planted comparison
-/

namespace Papers.arxiv_2611_05981.Comparison

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {d : ℕ} {L c : ℝ} {φ : ℝ → ℝ}

/-- Error rate for the ordinary to planted comparison. -/
@[expose] def eta (d : ℕ) := (9 / 10 : ℝ) ^ d

theorem eta_pos (d : ℕ) : 0 < eta d := by unfold eta; positivity

/-- Width condition independent of the density and the prior law. -/
@[expose] def Tight (d : ℕ) := 2 * ((d : ℝ) + 1) * (2 / 3) ^ d ≤ eta d ^ 2

theorem eventually_tight : ∀ᶠ d : ℕ in atTop, Tight d := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show (0 : ℝ) ≤ 2 / 3 / (9 / 10) ^ 2 by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with d hd hu
  have hh : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [Tight, eta, pow_right_comm]
  rw [pow_one, div_pow, ← mul_div_assoc] at hu
  have hp := (div_lt_iff₀ (by positivity)).mp hu
  linarith only [hp, mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (2 / 3 : ℝ) ^ d by positivity)]

theorem Tight.cost_le (h : Tight d) (X : Signal) (hG : X.envelope ≤ 4)
    (hL : L ∈ Set.Icc (0 : ℝ) (d + 1)) :
    exp (cost X.law X.prior d L) - 1 ≤ eta d ^ 2 := by
  have hn : 0 ≤ second X.law X.prior := E_nonneg fun _ _ ↦ sq_nonneg _
  have hb : second X.law X.prior ≤ 1 / 3 := ref_second X.interior hG
  have hs : 0 ≤ cost X.law X.prior d L :=
    mul_nonneg hL.1 (pow_nonneg (by positivity) _)
  have hx : 2 * cost X.law X.prior d L ≤ eta d ^ 2 := by
    apply le_trans _ h
    rw [cost, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hL.2 (by norm_num))
      (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity) (by positivity)
  have he : eta d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht : cost X.law X.prior d L ≤ 1 / 2 := by
    linarith only [hx, pow_le_one₀ (n := 2) (eta_pos d).le he]
  let x := cost X.law X.prior d L
  have hl := exp_bound_div_one_sub_of_interval hs (by linarith)
  have ha : 1 / (1 - x) ≤ 1 + 2 * x := by
    change x ≤ 1 / 2 at ht
    change 0 ≤ x at hs
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith only [hl.trans ha, hx]

/-- Lemma 6.4(i), for every bounded test and every finite experiment. -/
theorem Tight.approx (h : Tight d) (X : Signal) (h₁ : 0 < d) (hG : X.envelope ≤ 4)
    (hL : L ∈ Set.Icc (0 : ℝ) (d + 1)) (hc : 0 ≤ c)
    (hf : ∀ q ∈ Set.Icc (0 : ℝ) 1, |φ q| ≤ c) :
    |ordinary X h₁ (rate d L) (fun _ b ↦ φ b) - plant X.law X.post d L φ| ≤ c * eta d :=
  approximation X h₁ hL.1 (eta_pos d) (h.cost_le X hG hL) hc hf

theorem Tight.cut (h : Tight d) (X : Signal) (h₁ : 0 < d) (hG : X.envelope ≤ 4)
    (hL : L ∈ Set.Icc (0 : ℝ) (d + 1)) (K : ℕ) (hc : 0 ≤ c)
    (hf : ∀ q ∈ Set.Icc (0 : ℝ) 1, |φ q| ≤ c) :
    |(advance X h₁ (rate_nonneg d hL.1) K).test (fun _ b ↦ φ b) - plant X.law X.post d L φ| ≤
      c * (eta d + 2 * tail (rate d L) K) := by
  have ht := cut_error X h₁ (rate_nonneg d hL.1) K (φ := fun _ b ↦ φ b) (fun _ _ ↦ hf)
  exact (abs_sub_le _ _ _).trans ((add_le_add ht (h.approx X h₁ hG hL hc hf)).trans_eq (by ring))

end

end

end Papers.arxiv_2611_05981.Comparison
