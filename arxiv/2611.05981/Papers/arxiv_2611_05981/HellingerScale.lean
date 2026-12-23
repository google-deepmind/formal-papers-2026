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

public import Papers.arxiv_2611_05981.Hellinger

/-!
# Reference normalization for finite measures
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A : Type} [Fintype A] {x y p q : ℝ}

theorem scale_gap (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    gap (x * p) (y * q) = x * p + y * q +
      √x * √y * (gap p q - p - q) := by
  rw [gap_linear (mul_nonneg hx hp) (mul_nonneg hy hq), gap_linear hp hq,
    sqrt_mul hx, sqrt_mul hy]
  ring

theorem scale_sum (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : CoreLaw.Dist A) :
    ∑ a, gap (x * p.wt a) (y * q.wt a) =
      gap x y + √x * √y * ∑ a, gap (p.wt a) (q.wt a) := by
  simp only [scale_gap hx hy (p.pos _) (q.pos _), sum_add_distrib, ← mul_sum,
    sum_sub_distrib, p.total, q.total, gap_linear hx hy]
  ring

/-- Reference normalization inequality in Section 6.1, including zero masses. -/
theorem normalize (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : CoreLaw.Dist A) :
    y * ∑ a, gap (p.wt a) (q.wt a) ≤
      2 * ∑ a, gap (x * p.wt a) (y * q.wt a) := by
  rw [scale_sum hx hy]
  let D := ∑ a, gap (p.wt a) (q.wt a)
  have h₁ : 0 ≤ D := sum_nonneg fun _ _ ↦ gap_nonneg _ _
  have h₂ : D ≤ 2 := by
    apply le_trans (sum_le_sum fun a _ ↦ gap_sum (p.pos a) (q.pos a))
    rw [sum_add_distrib, p.total, q.total]
    norm_num
  change y * D ≤ 2 * (gap x y + √x * √y * D)
  have h := mul_nonneg (sub_nonneg.mpr h₂) (gap_nonneg x y)
  rw [gap_linear hx hy] at h ⊢
  linarith only [h, mul_nonneg h₁ hx]

theorem normalize_bit (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    x * hd p q ≤ 2 * ∑ b, gap (x * signed p b) (y * signed q b) := by
  rw [hd_comm, hd_sum]
  refine (normalize hy hx (bern q hq) (bern p hp)).trans_eq ?_
  congr 1
  exact sum_congr rfl fun _ _ ↦ gap_comm _ _

variable {d N : ℕ} {r : Fin N → Fin d → ℝ}

theorem posterior_bounds (s : Fin N → Signs d) (hr : ∀ j i, r j i ∈ Set.Icc (0 : ℝ) 1) :
    posterior r s ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ := (weight_mem false r s hr).1
  have h₁ := (weight_mem true r s hr).1
  rw [posterior]
  split
  · constructor <;> norm_num
  next h =>
    have hf := lt_of_le_of_ne (show 0 ≤ normalizer r s from add_nonneg h₀ h₁) (Ne.symm h)
    exact ⟨div_nonneg h₁ hf.le, (div_le_one hf).mpr (le_add_of_nonneg_left h₀)⟩

theorem weight_eq (s : Fin N → Signs d) (hr : ∀ j i, r j i ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    normalizer r s * signed (posterior r s) b = weight b r s := by
  have h₀ := (weight_mem false r s hr).1
  have h₁ := (weight_mem true r s hr).1
  rw [posterior]
  split
  next h =>
    rw [h, zero_mul]
    unfold normalizer at h
    cases b <;> linarith only [h, h₀, h₁]
  next h =>
    cases b
    · change normalizer r s * (1 - weight true r s / normalizer r s) = _
      rw [mul_sub, mul_one, mul_div_cancel₀ _ h, normalizer, add_sub_cancel_right]
    · exact mul_div_cancel₀ _ h

end

end

end Papers.arxiv_2611_05981.Ordinary
