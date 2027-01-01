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

public import Papers.arxiv_2611_05981.PlantedRecSeries

/-!
# Local Lipschitz continuity of the reference update in total variation
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

variable {ν ρ : Measure BitProb} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {δ a b U β γ B : ℝ} {f : Score} {w : ℝ × ℝ}

private theorem exp_decrease (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    exp (-a) - exp (-b) ≤ |a - b| := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (a - b)) (exp_pos (-a)).le
  rw [← exp_add, show -a + (a - b) = -b by ring] at he
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (a - b)) (exp_pos (-a)).le
  have hm := mul_le_of_le_one_left (abs_nonneg (a - b)) hu
  linarith only [he, hl, hm]

theorem exp_lip (ha : 0 ≤ a) (hb : 0 ≤ b) : |exp (-a) - exp (-b)| ≤ |a - b| := by
  refine abs_sub_le_iff.mpr ⟨exp_decrease ha hb, ?_⟩
  rw [abs_sub_comm]
  exact exp_decrease hb ha

/-- Exponential series with a beta prefactor and a compensating loss. -/
@[expose] def action (β a : ℝ) (ν : Measure BitProb) (f : Score) :=
  β * exp (-a) * series (refOp ν) f (1, 1)

theorem Close.action_bound (h : Close ν ρ δ) (hd : 0 ≤ δ)
    (hν : ν.real Set.univ ≤ U) (hρ : ρ.real Set.univ ≤ U)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : |a - b| ≤ 4 * δ)
    (hβ : |β| ≤ B) (hf : Good f 1) :
    |action β a ν f - action γ b ρ f| ≤ (|β - γ| + 8 * B * δ) * exp (1 + 4 * U) := by
  have hB := (abs_nonneg β).trans hβ
  have h₁ : |β * exp (-a)| ≤ B := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr ha))).trans hβ
  have h₂ : |β * exp (-a) - γ * exp (-b)| ≤ B * (4 * δ) + |β - γ| := by
    refine (abs_sub_le _ (β * exp (-b)) _).trans ?_
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    exact add_le_add (mul_le_mul hβ ((exp_lip ha hb).trans he) (abs_nonneg _) hB)
      (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hb)))
  rw [action, action]
  refine (abs_sub_le _ (β * exp (-a) * series (refOp ρ) f (1, 1)) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul (_ - _)]
  have hr := (ref_series_bound hρ hf unit_box).trans
    (exp_le_exp.mpr (le_add_of_nonneg_left zero_le_one))
  refine (add_le_add (mul_le_mul h₁ (h.series_bound hd hν hρ hf unit_box) (abs_nonneg _) hB)
    (mul_le_mul h₂ hr (abs_nonneg _) ((abs_nonneg _).trans h₂))).trans_eq ?_
  ring

/-- The last assertion of Lemma 4.3, in the dual total variation convention.
The input and output measures are in bit coordinates with the weight undone. -/
theorem reference_lipschitz (h : Close ν ρ δ) (hd : 0 ≤ δ)
    (hν : ν.real Set.univ ≤ U) (hρ : ρ.real Set.univ ≤ U) (hβ : |β| ≤ B)
    (γ : ℝ) {ψ : BitProb → ℝ} (hm : Measurable ψ) (hb : ∀ q, |ψ q| ≤ 1) :
    |reference β ν ψ - reference γ ρ ψ| ≤
      (|β - γ| + 8 * B * δ) * exp (1 + 4 * U) := by
  have he : |2 * ν.real Set.univ - 2 * ρ.real Set.univ| ≤ 4 * δ := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h.mass, hd]
  simp only [reference, neg_mul]
  exact h.action_bound hd hν hρ (by positivity) (by positivity) he hβ (probe_good hm hb)

end

end

end Papers.arxiv_2611_05981.PlantedRec
