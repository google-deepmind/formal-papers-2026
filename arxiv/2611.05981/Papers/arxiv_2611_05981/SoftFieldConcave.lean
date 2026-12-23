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

public import Papers.arxiv_2611_05981.SoftFieldMonotone
public import Papers.arxiv_2611_05981.SquareField
import Mathlib.Analysis.Convex.Slope

/-!
# All continuous concave posterior tests vanishing at the endpoints
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {ψ : ℝ → ℝ} {x : ℝ}

/-- The posterior test class of Lemma 4.5. -/
structure Utility (ψ : ℝ → ℝ) : Prop where
  cont : ContinuousOn ψ (Set.Icc 0 1)
  concave : ConcaveOn ℝ (Set.Icc 0 1) ψ
  left : ψ 0 = 0
  right : ψ 1 = 0

/-- Change variables to the half-log-odds coordinate, including the cosh weight. -/
@[expose] def score (ψ : ℝ → ℝ) (z : ℝ) := cosh z * ψ (q z)

theorem Utility.nonneg (h : Utility ψ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ψ x := by
  have hh := h.concave.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simpa only [smul_eq_mul, h.left, h.right, mul_zero, zero_add, mul_one] using hh

theorem Utility.bound (h : Utility ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ψ (q z) ≤ C := by
  obtain ⟨x, hx, he⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) h.cont
  exact ⟨_, h.nonneg hx, fun z ↦ he (Square.q_mem z)⟩

private theorem right_slope (h : Utility ψ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 1, ψ y ≤ ψ x + m * (y - x) := by
  let S := {s : ℝ | ∃ z, x < z ∧ z ≤ 1 ∧ (ψ z - ψ x) / (z - x) = s}
  have hs : S.Nonempty := ⟨_, 1, hx.2, le_rfl, rfl⟩
  have hl (y : ℝ) (hy : 0 ≤ y) (hh : y < x) :
      (ψ x - ψ y) / (x - y) ∈ upperBounds S := by
    rintro _ ⟨z, hz, hu, rfl⟩
    exact h.concave.slope_anti_adjacent ⟨hy, hh.le.trans hx.2.le⟩
      ⟨hx.1.le.trans hz.le, hu⟩ hh hz
  refine ⟨sSup S, fun y hy ↦ ?_⟩
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have hb : BddAbove S := ⟨_, hl 0 le_rfl hx.1⟩
    have hh := le_csSup hb (show (ψ y - ψ x) / (y - x) ∈ S from ⟨y, hxy, hy.2, rfl⟩)
    linarith only [(div_le_iff₀ (sub_pos.mpr hxy)).mp hh]
  · simp [hxy]
  have hh := csSup_le hs (hl y hy.1 hxy)
  linarith only [(le_div_iff₀ (sub_pos.mpr hxy)).mp hh]

theorem Utility.support (h : Utility ψ) (t : ℝ) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ score ψ t = c * exp t + d * exp (-t) ∧
      ∀ z, score ψ z ≤ c * exp z + d * exp (-z) := by
  obtain ⟨m, hm⟩ := right_slope h (show q t ∈ Set.Ioo (0 : ℝ) 1 from ⟨q_pos _, q_lt_one _⟩)
  let c := (ψ (q t) + m * (1 - q t)) / 2
  let d := (ψ (q t) + m * (0 - q t)) / 2
  have he (z : ℝ) : c * exp z + d * exp (-z) = cosh z * (ψ (q t) + m * (q z - q t)) := by
    rw [← Square.q_right, ← Square.q_left]
    unfold c d
    ring
  refine ⟨c, d, ?_, ?_, ?_, fun z ↦ ?_⟩
  · unfold c
    exact div_nonneg (h.right.symm.trans_le (hm 1 (Set.right_mem_Icc.mpr zero_le_one)))
      (by norm_num)
  · unfold d
    exact div_nonneg (h.left.symm.trans_le (hm 0 (Set.left_mem_Icc.mpr zero_le_one)))
      (by norm_num)
  · rw [he, sub_self, mul_zero, add_zero, score]
  rw [he]
  exact mul_le_mul_of_nonneg_left (hm _ (Square.q_mem z)) (cosh_pos z).le

theorem Utility.clip (h : Utility ψ) {c : ℝ} (hc : 0 ≤ c) :
    Test (fun z ↦ min (score ψ z) c) := by
  refine ⟨fun z ↦ le_min (mul_nonneg (cosh_pos _).le (h.nonneg (Square.q_mem z))) hc,
    ⟨c, fun _ ↦ min_le_right _ _⟩, fun t ↦ ?_⟩
  rcases le_total (score ψ t) c with ht|ht
  · obtain ⟨a, b, ha, hb, he, hu⟩ := h.support t
    exact ⟨a, b, ha, hb, (min_eq_left ht).trans he, fun z ↦
      (min_le_left _ _).trans (hu z)⟩
  have hh : Test (fun _ ↦ c) := by simpa only [mul_one] using Test.one.scale hc
  obtain ⟨a, b, ha, hb, he, hu⟩ := hh.support t
  exact ⟨a, b, ha, hb, (min_eq_right ht).trans he, fun z ↦
    (min_le_right _ _).trans (hu z)⟩

end

end

end Papers.arxiv_2611_05981.SoftField
