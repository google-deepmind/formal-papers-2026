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

public import Papers.arxiv_2611_05981.LocalRegular

/-!
# Lipschitz estimates before normalizing the extension weights
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {l d N : ℕ} {C : ℝ}

theorem push_stability (l : ℕ) (s : Fin N → Signs d) (p q : Law (l + N * d)) :
    total l s p * tv (push l s p) (push l s q) ≤
      ((Fintype.card (Assignment (l + 1)) : ℝ) + 2) / 2 * tv p q := by
  let P := push l s p
  let Q := push l s q
  have he (z) : total l s p * |P.wt z - Q.wt z| ≤ tv p q +
      |total l s p - total l s q| * Q.wt z := by
    rw [← abs_of_nonneg (total_mem l s p).1, ← abs_mul, mul_sub, abs_of_nonneg
      (total_mem l s p).1]
    refine (abs_sub_le _ (total l s q * Q.wt z) _).trans (add_le_add ?_ ?_)
    · unfold P Q
      rw [push_wt, push_wt]
      exact pr_sub p q _
    rw [← sub_mul, abs_mul, abs_of_nonneg (Q.pos z), abs_sub_comm]
  have ht := sum_le_sum (s := univ) fun z _ ↦ he z
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, Q.total, mul_one] at ht
  change total l s p * ((∑ z, |P.wt z - Q.wt z|) / 2) ≤ _
  rw [← mul_div_assoc]
  linarith only [ht, total_diff l s p q]

theorem weighted_diff (l : ℕ) (s : Fin N → Signs d) {f : Law (l + 1) → ℝ}
    (hC : 0 ≤ C) (hf : ∀ p, |f p| ≤ C) (hl : ∀ p q, |f p - f q| ≤ C * tv p q)
    (p q : Law (l + N * d)) :
    |total l s p * f (push l s p) - total l s q * f (push l s q)| ≤
      C * (((Fintype.card (Assignment (l + 1)) : ℝ) + 2) / 2 + 2) * tv p q := by
  refine (abs_sub_le _ (total l s p * f (push l s q)) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (total_mem l s p).1]
  have ha := mul_le_mul_of_nonneg_left (hl (push l s p) (push l s q)) (total_mem l s p).1
  have hb := mul_le_mul (total_diff l s p q) (hf (push l s q)) (abs_nonneg _)
    (mul_nonneg (by norm_num) (tv_nonneg _ _))
  linarith only [ha, hb, mul_le_mul_of_nonneg_left (push_stability l s p q) hC]

/-- Homogeneous form of a test, before division by the squared prior mass. -/
@[expose] def homogeneous (l : ℕ) (s : Fin N → Signs d) (f : Test (l + 1)) :
    Test (l + N * d) :=
  fun p q ↦ total l s p * (total l s q * f (push l s p) (push l s q))

theorem regular_homogeneous (l : ℕ) (s : Fin N → Signs d) {f : Test (l + 1)}
    (hf : Regular f) : Regular (homogeneous l s f) := by
  obtain ⟨C, h⟩ := hf
  let L := C * (((Fintype.card (Assignment (l + 1)) : ℝ) + 2) / 2 + 2)
  have hC := h.pos
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨max (4 * C) (2 * L), le_max_of_le_left (by positivity), ?_, ?_, ?_⟩
  · intro p q
    rw [homogeneous, abs_mul, abs_mul, abs_of_nonneg (total_mem l s p).1,
      abs_of_nonneg (total_mem l s q).1]
    refine le_trans ?_ (le_max_left _ _)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
    exact mul_le_mul (total_mem _ _ _).2 (mul_le_mul (total_mem _ _ _).2 (h.bound _ _)
      (abs_nonneg _) (by norm_num)) (mul_nonneg (total_mem _ _ _).1 (abs_nonneg _))
      (by norm_num)
  · intro p p' q
    rw [homogeneous, homogeneous, mul_left_comm, mul_left_comm (total l s p'), ← mul_sub,
      abs_mul, abs_of_nonneg (total_mem _ _ _).1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (tv_nonneg _ _))
    rw [mul_assoc]
    exact mul_le_mul (total_mem _ _ _).2 (weighted_diff l s (f := fun a ↦ f a (push l s q))
      h.pos (fun _ ↦ h.bound _ _) (fun _ _ ↦ h.first _ _ _) p p') (abs_nonneg _) (by norm_num)
  intro p q q'
  rw [homogeneous, homogeneous, ← mul_sub, abs_mul, abs_of_nonneg (total_mem _ _ _).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (tv_nonneg _ _))
  rw [mul_assoc]
  exact mul_le_mul (total_mem _ _ _).2 (weighted_diff l s (f := f (push l s p))
    h.pos (h.bound _) (h.second _) q q') (abs_nonneg _) (by norm_num)

end

end

end Papers.arxiv_2611_05981.LocalLaw
