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

public import Papers.arxiv_2611_05981.SoftFieldStability
import Mathlib.Tactic.Linarith

/-!
# The accumulated finite-width error through the first crossing
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Finset

variable {P : Params} {δ γ : ℝ} {r s : ℕ}

theorem amplification_ge (γ : ℝ) (r : ℕ) : 1 ≤ amplification γ r := by
  induction r with
  | zero => simp [amplification]
  | succ r ih =>
    rw [amplification, prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le ih (le_max_left _ _)

theorem amplification_succ (γ : ℝ) (r : ℕ) :
    amplification γ (r + 1) = amplification γ r * max 1 (M γ (r + 2)) :=
  prod_range_succ _ _

theorem Params.loss_prefix (P : Params) (ht : 0 < P.T) (hs : H P.gamma s ≤ 13)
    (hr : r ≤ s) :
    P.loss s r ≤ amplification P.gamma r * (r * P.localLoss s) := by
  induction r with
  | zero =>
    rw [loss, (P.first_step ht).1, (P.first_step ht).2]
    simp
  | succ r ih =>
    have hv := P.localLoss_nonneg ht s
    have hl := P.loss_nonneg ht (show r ≤ s by omega)
    have he := ih (by omega)
    have hc := le_mul_of_one_le_left hv (amplification_ge P.gamma r)
    refine (P.loss_step ht hr ((H_mono _ hr).trans hs)).trans ?_
    rw [amplification_succ, Nat.cast_succ]
    refine (mul_le_mul (le_max_right 1 _) (add_le_add he hc)
      (add_nonneg hl hv) (le_trans zero_le_one (le_max_left _ _))).trans_eq ?_
    ring

/-- The uniform sufficient constant for the window condition T δ^10 ≥ C. -/
@[expose] def stabilityConstant :=
  amplificationConstant * (depthConstant * (338 + 52 * depthConstant))

theorem Params.truncation_bound (P : Params) (ht : 0 < P.T) (hδ : 0 < δ)
    (h1 : δ ≤ 1) (hγ : P.gamma ≤ gammaStar - δ) (hs : H P.gamma s ≤ 13)
    (hr : exp P.T * P.T ≤ P.rate) :
    H P.gamma (s + 1) - (P.path (s + 1)).h ≤ stabilityConstant / (P.T * δ ^ 10) := by
  have he := P.loss_prefix ht hs le_rfl
  rw [loss, sub_self, zero_div, zero_mul, add_zero] at he
  have ha := amplification_bound hδ h1 hγ hs
  have hd := depth_bound hδ h1 hγ hs
  have hc : P.localLoss s ≤ (338 + 52 * s) / P.T := by
    have hp := P.pos
    rw [localLoss, add_div]
    refine add_le_add ?_ le_rfl
    rw [div_le_div_iff₀ hp ht]
    linarith only [hr]
  have hb : 0 ≤ amplificationConstant := (exp_pos _).le
  have hn : 0 ≤ (s : ℝ) := by positivity
  refine he.trans ((mul_le_mul ha (mul_le_mul_of_nonneg_left hc hn)
    (mul_nonneg hn (P.localLoss_nonneg ht _)) (by positivity)).trans ?_)
  have hl : (338 + 52 * s) * δ ≤ 338 + 52 * depthConstant := by
    linarith only [h1, hd]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul hd hl (by positivity) depthConstant_pos.le) hb
  unfold stabilityConstant
  field_simp
  linarith only [h]

/-- Step 1 in the proof of Theorem 4.8(iii). -/
theorem Params.reach_twelve (P : Params) (ht : 0 < P.T) (hδ : 0 < δ)
    (h1 : δ ≤ 1) (hγ : P.gamma ≤ gammaStar - δ) (hr : exp P.T * P.T ≤ P.rate)
    (hw : stabilityConstant ≤ P.T * δ ^ 10) :
    ∃ r : ℕ, (r : ℝ) ≤ (depthConstant + 1) / δ ∧ 12 ≤ (P.path r).h := by
  obtain ⟨s, hs, he, hn, _⟩ := near_critical_escape hδ h1 hγ
  have hh := (P.truncation_bound ht hδ h1 hγ (hs s le_rfl) hr).trans
    ((div_le_one (by positivity)).mpr hw)
  exact ⟨s + 1, by simpa only [Nat.cast_succ] using hn, by linarith only [he, hh]⟩

end

end

end Papers.arxiv_2611_05981.SoftField
