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

public import Papers.arxiv_2611_05981.OrdinaryEnvelope
public import Papers.arxiv_2611_05981.PinHybrid

/-!
# Controlling the square-root increment at a single clause
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {x y t : ℝ} {d : ℕ}

theorem gap_identity (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap x y * (√x + √y) ^ 2 = (x - y) ^ 2 := by
  rw [gap, ← mul_pow, mul_comm (√x - √y), ← sq_sub_sq, sq_sqrt hx, sq_sqrt hy]

theorem gap_lower (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (x - y) ^ 2 ≤ 4 * gap x y := by
  rw [← gap_identity hx.1 hy.1, mul_comm (4 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (gap_nonneg _ _)
  have ha : √x ≤ 1 := by simpa using sqrt_le_sqrt hx.2
  have hb : √y ≤ 1 := by simpa using sqrt_le_sqrt hy.2
  nlinarith only [ha, hb, sqrt_nonneg x, sqrt_nonneg y]

theorem gap_increment (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    gap (1 - t * x) (1 - t * y) ≤ t ^ 2 * gap (1 - x) (1 - y) := by
  have hl : 1 - x ≤ 1 - t * x := sub_le_sub_left (mul_le_of_le_one_left hx.1 ht.2) _
  have hr : 1 - y ≤ 1 - t * y := sub_le_sub_left (mul_le_of_le_one_left hy.1 ht.2) _
  have hx' := sub_nonneg.mpr hx.2
  have hy' := sub_nonneg.mpr hy.2
  by_cases h : x = y
  · simp [h, gap]
  have hp : 0 < √(1 - t * x) + √(1 - t * y) := by
    rcases hx.2.eq_or_lt with he|he
    · exact add_pos_of_nonneg_of_pos (sqrt_nonneg _)
        (sqrt_pos.mpr ((sub_pos.mpr (hy.2.lt_of_ne (by exact fun e ↦ h (he.trans e.symm)))).trans_le
          hr))
    · exact add_pos_of_pos_of_nonneg (sqrt_pos.mpr ((sub_pos.mpr he).trans_le hl)) (sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [gap_identity (hx'.trans hl) (hy'.trans hr)]
  calc
    _ = t ^ 2 * gap (1 - x) (1 - y) * (√(1 - x) + √(1 - y)) ^ 2 := by
      rw [mul_assoc, gap_identity hx' hy']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add (sqrt_le_sqrt hl) (sqrt_le_sqrt hr)) _)
      (mul_nonneg (sq_nonneg _) (gap_nonneg _ _))

theorem prod_unit (x : Fin d → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (s : Finset (Fin d)) :
    (∏ i ∈ s, x i) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun i _ ↦ (hx i).1, prod_le_one₀ (fun i _ ↦ (hx i).1) (fun i _ ↦ (hx i).2)⟩

theorem prod_le_at (x : Fin d → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : Fin d) :
    (∏ j, x j) ≤ x i := by
  rw [← mul_prod_erase univ x (mem_univ i)]
  exact mul_le_of_le_one_right (hx i).1 (prod_unit x hx _).2

theorem gap_telescope (x y : Fin d → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    gap (1 - ∏ i, x i) (1 - ∏ i, y i) ≤ d * ∑ i : Fin d,
      (∏ j ∈ univ.erase i, hybrid x y i.val j ^ 2) * gap (1 - x i) (1 - y i) := by
  let F := fun z : Fin d → ℝ ↦ √(1 - ∏ i, z i)
  let f := fun i : Fin d ↦ F (hybrid x y (i.val + 1)) - F (hybrid x y i.val)
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  change (F x - F y) ^ 2 ≤ _
  rw [telescoping F x y]
  refine hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity))
  have ha (j : Fin d) : hybrid x y i.val j ∈ Set.Icc (0 : ℝ) 1 := by
    unfold hybrid
    split
    · exact hx j
    · exact hy j
  unfold f F
  rw [(hybrid_step x y i).1, (hybrid_step x y i).2, prod_pow, mul_comm (x i), mul_comm (y i)]
  exact gap_increment (prod_unit _ ha _) (hx i) (hy i)

end

end

end Papers.arxiv_2611_05981.Ordinary
