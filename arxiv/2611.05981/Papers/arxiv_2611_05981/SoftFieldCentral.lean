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

public import Papers.arxiv_2611_05981.SoftFieldBins
import Mathlib.Tactic.Linarith

/-!
# Central mass of the signed compound Poisson update
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {L : Law} {T β : ℝ}

theorem four_fifths_le : 4 / 5 ≤ c₀ := by
  unfold c₀
  nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]

theorem Regular.h_lower (h : Regular L) : 4 / 5 * L.total ≤ L.h :=
  (mul_le_mul_of_nonneg_right four_fifths_le h.total_nonneg).trans h.h_bounds.1

/-- The central mass estimate of Lemma 4.10. The final bin is included
even if the mean is exactly a multiple of half the window size. -/
theorem Regular.central_lower (h : Regular L) (hw : Window L T) (ht : 2 ≤ T) :
    1 / (10 * (1 + L.h)) ≤ central (weight L.intensity) (shift L.jump) T := by
  let N := ⌊2 * L.shiftMean / T⌋₊ + 1
  have hp : 0 < T := by linarith only [ht]
  have hn : 0 < N := Nat.succ_pos _
  have hN : 2 * L.shiftMean ≤ N * T := by
    rw [← div_le_iff₀ hp]
    unfold N
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hU : (N : ℝ) ≤ 2 * L.total + 1 := by
    have h₁ : 2 * L.shiftMean / T ≤ 2 * L.total := by
      rw [div_le_iff₀ hp]
      linarith only [h.shiftMean_le, hw.first_le h,
        mul_le_mul_of_nonneg_right ht h.total_nonneg]
    have h₂ := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      h.shiftMean_nonneg) hp.le)
    unfold N
    rw [Nat.cast_succ]
    exact add_le_add (h₂.trans h₁) le_rfl
  have hc : (4 : ℝ) * N ≤ 10 * (1 + L.h) := by linarith only [hU, h.h_lower]
  exact (one_div_le_one_div_of_le (by positivity) hc).trans
    (bin_bound (weight_nonneg h.p_nonneg) (weight_total h.p_nonneg h.p_finite)
      (shift_nonneg (fun _ ↦ a_nonneg _)) h.cloud_first hp hn hN)

theorem clip_update_total (L : Law) (β T : ℝ) :
    ((update β L).clip T).total =
      β * exp L.h * central (weight L.intensity) (shift L.jump) T := by
  rw [central, ← tsum_mul_left]
  simp only [Law.total, Law.clip, update, difference, mul_ite, mul_zero]

theorem Regular.clipped_mass (h : Regular L) (hw : Window L T) (ht : 2 ≤ T)
    (hb : 0 ≤ β) :
    β * exp L.h / (10 * (1 + L.h)) ≤ ((update β L).clip T).total := by
  rw [clip_update_total, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h.central_lower hw ht) (mul_nonneg hb (exp_pos _).le)

end

end

end Papers.arxiv_2611_05981.SoftField
