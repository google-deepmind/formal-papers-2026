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

public import Papers.arxiv_2611_05981.SoftFieldCompensator

/-!
# Exponentiating a compensated one-point inequality
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {A B : Type} {p y : A → ℝ} {q z : B → ℝ} {f : ℝ → ℝ} {c d : ℝ}

theorem Test.boosted_test (hf : Test f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (y : A → ℝ) (hc : 0 ≤ c) (n : ℕ) : Test (boosted p y c f n) := by
  induction n with
  | zero => simpa only [show boosted p y c f 0 = f from funext (boosted_zero p y c f)] using hf
  | succ n ih =>
    have he : boosted p y c f (n + 1) = fun t ↦ ((n : ℝ) + 1)⁻¹ *
        (c * boosted p y c f n t + applyShifts p y (boosted p y c f n) t) := by
      funext t
      rw [← boosted_succ hf hp hs, inv_mul_cancel_left₀ (by positivity)]
    rw [he]
    exact ((ih.scale hc).add (ih.shifts hp hs y)).scale (by positivity)

theorem boosted_mono (hf : Test f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hr : Summable q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ g, Test g → ∀ t, c * g t + applyShifts p y g t ≤ d * g t + applyShifts q z g t)
    (n : ℕ) (t : ℝ) : boosted p y c f n t ≤ boosted q z d f n t := by
  induction n generalizing t with
  | zero => simp only [boosted_zero, le_refl]
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ) + 1)
    rw [boosted_succ hf hp hs, boosted_succ hf hq hr]
    have hL := hf.boosted_test hp hs y hc n
    have hR := hf.boosted_test hq hr z hd n
    exact (h _ hL t).trans (add_le_add (mul_le_mul_of_nonneg_left (ih t) hd)
      (applyShifts_mono hq hr hL hR ih _ _))

/-- The constants act as null events in the two Poisson processes.
They may differ, and are removed by an explicit exponential factor. -/
theorem exponential_mono (hf : Test f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hr : Summable q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ g, Test g → ∀ t, c * g t + applyShifts p y g t ≤ d * g t + applyShifts q z g t)
    (t : ℝ) :
    exp ((∑' i, p i) - d) * applyShifts (weight p) (shift y) f t ≤
      exp ((∑' i, q i) - c) * applyShifts (weight q) (shift z) f t := by
  have hl := boosted_series hf hp hs y c t
  have hu := boosted_series hf hq hr z d t
  have he := hl.summable.tsum_le_tsum (fun n ↦ boosted_mono hf hp hs hq hr hc hd h n t)
    hu.summable
  rw [hl.tsum_eq, hu.tsum_eq] at he
  apply le_of_mul_le_mul_left _ (exp_pos (c + d))
  rw [← mul_assoc, ← mul_assoc (exp _) (exp _), ← exp_add, ← exp_add,
    show c + d + ((∑' i, p i) - d) = c + ∑' i, p i by ring,
    show c + d + ((∑' i, q i) - c) = d + ∑' i, q i by ring, exp_add, exp_add, mul_assoc, mul_assoc]
  exact he

end

end

end Papers.arxiv_2611_05981.SoftField
