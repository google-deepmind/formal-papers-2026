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

public import Papers.arxiv_2611_05981.LocalTuple

/-!
# Uniform control of the lost mass using the reciprocal marginal envelope
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {l b d N : ℕ} {a : ℝ}

/-- A squared lower bound for the prior normalizer when every child probability
is at least a away from both endpoints. -/
@[expose] def threshold (a : ℝ) (N : ℕ) := (2 * a ^ N) ^ 2

theorem threshold_pos (ha : 0 < a) (N : ℕ) : 0 < threshold a N := by
  unfold threshold
  positivity

theorem retain_loss (hd : 0 < d) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {u : Fin (N * d) → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (s : Fin N → Signs d) :
    1 - retain (threshold a N) (normalizer (rows N d ℝ u) s) ≤
      a * ∑ i, G (u i) := by
  have hp := threshold_pos ha.1 N
  have hsum := sum_nonneg (s := univ) (fun i _ ↦ (G_pos (hu i)).le)
  by_cases he : ∀ i, Inside a (u i)
  · have hn := normalizer_floor (q := rows N d ℝ u) hd ha (fun _ _ ↦ he _) s
    rw [retain_one hp (pow_le_pow_left₀
      (mul_nonneg (by norm_num) (pow_nonneg ha.1.le N)) hn 2), sub_self]
    exact mul_nonneg ha.1.le hsum
  push Not at he
  obtain ⟨i, hi⟩ := he
  have hm : min (u i) (1 - u i) < a := lt_of_not_ge (fun h ↦ hi (le_min_iff.mp h))
  have ht : 0 < min (u i) (1 - u i) := lt_min (hu i).1 (sub_pos.mpr (hu i).2)
  have hs : 1 ≤ a * G (u i) := by
    rw [G, ← div_eq_mul_inv, one_le_div ht]
    exact hm.le
  exact (sub_le_self _ (retain_mem hp _).1).trans (hs.trans
    (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ ↦ (G_pos (hu j)).le) (mem_univ i))
      ha.1.le))

theorem trailing_loss (Y : Signal) (hY : Y.envelope ≤ 4) (P Q : Law l)
    (hd : 0 < d) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (s : Fin N → Signs d) :
    trailing Y l (N * d) (loss (threshold a N) l s) P Q ≤ a * (↑(N * d) * 4) := by
  let f := fun z ↦ G (Y.prior z)
  refine le_trans (b := a * E (iid Y.law (N * d)) (singleCost f)) ?_ ?_
  · rw [← E_mul]
    refine E_mono fun x _ ↦ ?_
    rw [loss, total_followed P (u := Y.prior ∘ x) (fun _ ↦ Y.closed _) s]
    exact retain_loss hd ha (u := Y.prior ∘ x) (fun _ ↦ Y.interior _) s
  rw [singleCost_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)) ha.1.le

theorem tuple_loss (X Y : Signal) (hY : Y.envelope ≤ 4) (hb : b ≤ l)
    (hd : 0 < d) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (s : Fin N → Signs d) :
    tuple X Y b (loss (threshold a N) l s) ≤ a * (↑(N * d) * 4) := by
  rw [tuple_append X Y hb]
  exact E_le fun _ _ ↦ E_le fun _ _ ↦ trailing_loss Y hY _ _ hd ha s

end

end

end Papers.arxiv_2611_05981.LocalLaw
