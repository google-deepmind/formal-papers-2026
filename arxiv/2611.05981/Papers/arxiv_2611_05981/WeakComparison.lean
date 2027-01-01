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

public import Papers.arxiv_2611_05981.WeakHellinger

/-!
# The comparison coefficient and the updated inverse moment
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary TreeUpdate

variable {d N : ℕ} {D v : ℝ} {μ : ProbabilityMeasure Observation}

theorem updated_cost (hd : 0 < d) (N : ℕ) (hG : InteriorBound (firstLaw μ) 4) :
    Integrable (fun z ↦ G (ratio pre z)) (starLaw μ d N : Measure (Trial d N)) ∧
    mean (starLaw μ d N) (fun z ↦ G (ratio pre z)) ≤
      1 + 2 * (1 + 6 * (1 / 3) ^ d) ^ N := by
  have he : (fun z ↦ mass pre z / small z) =ᵐ[(starLaw μ d N : Measure (Trial d N))]
      (fun z ↦ G (ratio pre z)) := by
    filter_upwards [prior_positive hd N (interior_prior hG)] with z hz
    have hu : posterior (table pre z) z.2 ∈ Set.Icc (0 : ℝ) 1 :=
      posterior_bounds _ (fun j i ↦ (z.1 (finProdFinEquiv (j, i))).1.property)
    rw [small_ratio _ hz, ratio, clamp_mem hu]
  obtain ⟨hh, hb⟩ := cost_comparison hd N hG
  exact ⟨hh.congr he, (integral_congr_ae he).symm.trans_le hb⟩

theorem envelope_sum (h : Window d D) (hG : InteriorBound (firstLaw μ) 4) :
    ∃ u ≤ (7 / 2 : ℝ), HasSum (fun N ↦ pois D N *
      mean (starLaw μ d N) (fun z ↦ G (ratio pre z))) u := by
  let z := 1 + 6 * (1 / 3 : ℝ) ^ d
  have hd : 0 < d := lt_of_lt_of_le (by decide) h.width
  have hs := (pois_total D).add ((pois_power D z).mul_left 2)
  let f := fun N ↦ pois D N * mean (starLaw μ d N) (fun y ↦ G (ratio pre y))
  have hf (N : ℕ) : f N ≤ pois D N + 2 * (pois D N * z ^ N) := by
    refine (mul_le_mul_of_nonneg_left (updated_cost hd N hG).2
      (pois_nonneg h.rate _)).trans_eq ?_
    unfold z
    ring
  have hn (N : ℕ) : 0 ≤ f N := by
    refine mul_nonneg (pois_nonneg h.rate _) (integral_nonneg fun y ↦ ?_)
    exact inv_nonneg.mpr (gap_nonneg (ratio pre y))
  have he := (Summable.of_nonneg_of_le hn hf hs.summable).hasSum
  exact ⟨_, (hasSum_le hf he hs).trans h.odds, he⟩

/-- Lemma 6.5 for all joint input laws. The higher precision (and hence
interior) reference is the first coordinate, with no calibration required. -/
theorem hellinger_comparison :
    ∀ᶠ d : ℕ in atTop, ∀ v ∈ Set.Icc (0 : ℝ) (1 / 6),
      ∃ A : ℕ → ℝ, (∀ N, 0 ≤ A N) ∧
      (∀ μ : ProbabilityMeasure Observation, InteriorBound (firstLaw μ) 4 →
        v ≤ mean μ uncertainty → ∀ N,
          Integrable (fun z ↦ gapSum z / mass pre z) (starLaw μ d N : Measure (Trial d N)) ∧
          mean (starLaw μ d N) (fun z ↦ gapSum z / mass pre z) ≤ A N * mean μ discrepancy) ∧
      ∀ L ∈ Set.Icc (0 : ℝ) (d + 1), let D := 2 ^ (d + 1) * L
        (∃ m ≤ 128 * (d : ℝ) ^ 2 * L * exp (-2 * (d - 1) * v),
          HasSum (fun N ↦ pois D N * A N) m) ∧
        ∀ μ : ProbabilityMeasure Observation, InteriorBound (firstLaw μ) 4 →
          ∃ u ≤ (7 / 2 : ℝ), HasSum (fun N ↦ pois D N *
            mean (starLaw μ d N) (fun z ↦ G (ratio pre z))) u := by
  filter_upwards [eventually_ge_atTop 2, eventual_window] with d hd hw v hv
  refine ⟨coeff d v, fun N ↦ coeff_nonneg _ _ (by linarith [hv.2]),
    fun _ hG hV N ↦ fixed_comparison hd N hG hv hV, ?_⟩
  intro L hL D
  have h : Window d D := by
    apply hw
    · exact mul_nonneg (by positivity) hL.1
    unfold D
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hL.2 (by positivity)
  exact ⟨⟨_, h.decay hv rfl, coeff_sum _ _ _⟩, fun _ hG ↦ envelope_sum h hG⟩

end

end

end Papers.arxiv_2611_05981.Weak
