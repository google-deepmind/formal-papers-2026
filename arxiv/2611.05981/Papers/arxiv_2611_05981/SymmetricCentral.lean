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

public import Papers.arxiv_2611_05981.SymmetricCells

/-!
# The central window estimate for measures of arbitrary support
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

open Finset

variable {μ ν : Measure ℝ} {T : ℝ} {N : ℕ}

theorem covered [IsProbabilityMeasure ν] (hp : ∀ᵐ x ∂ν, 0 ≤ x) (ht : 0 < T) (N : ℕ) :
    (∑ i ∈ range N, (∫ x, cell T i x ∂ν) ^ 2) ≤ (ν ∗ mirror ν).real (Set.Icc (-T) T) := by
  rw [← integral_indicator_one measurableSet_Icc, difference_map, integral_map (by fun_prop)
    (measurable_one.indicator measurableSet_Icc).aestronglyMeasurable]
  have h₁ := integrable_finsetSum (range N) (fun i _ ↦ cell_pair_int ν T i)
  have h₂ : Integrable (fun x : ℝ × ℝ ↦
      (Set.Icc (-T) T).indicator (1 : ℝ → ℝ) (x.1 - x.2)) (ν.prod ν) := by
    have hb : Measurable (fun x : ℝ × ℝ ↦
        (Set.Icc (-T) T).indicator (1 : ℝ → ℝ) (x.1 - x.2)) :=
      (measurable_one.indicator measurableSet_Icc).comp (measurable_fst.sub measurable_snd)
    refine (integrable_const (1 : ℝ)).mono' hb.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases he : x.1 - x.2 ∈ Set.Icc (-T) T <;> simp [he]
  refine le_trans ?_ (integral_mono_ae h₁ h₂ ?_)
  · rw [integral_finsetSum _ (fun i _ ↦ cell_pair_int ν T i)]
    exact le_of_eq (sum_congr rfl fun i _ ↦ by
      rw [integral_prod_mul (cell T i) (cell T i), sq])
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae hp] with p h₃ h₄
  exact cell_collision ht h₃ h₄ N

theorem central_bound [IsProbabilityMeasure ν] (hp : ∀ᵐ x ∂ν, 0 ≤ x)
    (hi : Integrable (fun x ↦ x) ν) (ht : 0 < T) (hn : 0 < N)
    (he : 2 * (∫ x, x ∂ν) ≤ N * T) :
    1 / (4 * N : ℝ) ≤ (ν ∗ mirror ν).real (Set.Icc (-T) T) := by
  have hc := sum_mul_sq_le_sq_mul_sq (range N) (fun _ ↦ (1 : ℝ))
    (fun i ↦ ∫ x, cell T i x ∂ν)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hc
  have h₁ := cell_cover hp hi ht hn he
  have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h₁ 2
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₂, hc, mul_le_mul_of_nonneg_left (covered hp ht N) (Nat.cast_nonneg N)]

theorem Admissible.central_lower (hm : Admissible μ)
    (hw : ∀ᵐ z ∂μ, |z| ≤ T) (ht : 2 ≤ T) :
    1 / (10 * (1 + h μ)) ≤ (kernel μ).real (Set.Icc (-T) T) := by
  have := hm.finite_intensity
  let d := ∫ x, x ∂compound (intensity μ)
  have hd : 0 ≤ d := integral_nonneg_of_ae (compound_nonneg μ)
  let N := ⌊2 * d / T⌋₊ + 1
  have hp : 0 < T := by linarith only [ht]
  have hn : 0 < N := Nat.succ_pos _
  have hN : 2 * d ≤ N * T := by
    rw [← div_le_iff₀ hp]
    unfold N
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hU : (N : ℝ) ≤ 2 * mass μ + 1 := by
    have h₁ : 2 * d / T ≤ 2 * mass μ := by
      rw [div_le_iff₀ hp]
      have hb : 2 * d ≤ (T + 2) * mass μ := hm.first_window hw
      linarith only [hb, mul_le_mul_of_nonneg_right ht (mass_nonneg μ)]
    have h₂ := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd) hp.le)
    unfold N
    rw [Nat.cast_succ]
    exact add_le_add (h₂.trans h₁) le_rfl
  have hc : (4 : ℝ) * N ≤ 10 * (1 + h μ) := by linarith only [hU, hm.lower]
  exact (one_div_le_one_div_of_le (by positivity) hc).trans
    (central_bound (compound_nonneg μ) hm.compound_finite hp hn hN)

/-- Lemma 4.10, with almost sure support in the closed window. -/
theorem output [IsFiniteMeasure μ] (hs : mirror μ = μ)
    (hw : ∀ᵐ z ∂μ, |z| ≤ T) (ht : 2 ≤ T) :
    (∫ z, |z| ∂kernel μ) ≤ 2 * (∫ z, w z * a z ∂μ) ∧
    2 * (∫ z, w z * a z ∂μ) ≤ (∫ z, |z| + 2 ∂μ) ∧
    1 / (10 * (1 + h μ)) ≤ (kernel μ).real (Set.Icc (-T) T) := by
  have hm := window_admissible hs hw
  exact ⟨hm.absolute_moment, hm.jump_first, hm.central_lower hw ht⟩

end

end

end Papers.arxiv_2611_05981.Symmetric
