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

public import Papers.arxiv_2611_05981.WeakPlantApprox
import Mathlib.Topology.UrysohnsLemma

/-!
# Total variation control of the one-step posterior
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Comparison

variable {μ ν : ProbabilityMeasure BitProb} {C : ℝ}

theorem event_bound
    (h : ∀ f : BitProb → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      mean μ f - mean ν f ≤ C) {S : Set BitProb} (hs : MeasurableSet S) :
    (μ : Measure BitProb).real S - (ν : Measure BitProb).real S ≤ C := by
  by_contra! he
  let ε := ((μ : Measure BitProb).real S - (ν : Measure BitProb).real S - C) / 3
  have hp : 0 < ε := div_pos (sub_pos.mpr he) (by norm_num)
  have hp' := (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨F, hF, hc, hμ⟩ := hs.exists_isClosed_sdiff_lt
    (measure_ne_top (μ : Measure BitProb) S) hp'
  obtain ⟨U, hU, ho, _, hν⟩ := hs.exists_isOpen_sdiff_lt
    (measure_ne_top (ν : Measure BitProb) S) hp'
  obtain ⟨f, hf, hg, hb⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl hc
    (Set.disjoint_left.mpr fun _ hu hx ↦ hu (hU (hF hx)))
  have h₁ : (μ : Measure BitProb).real F ≤ mean μ f := by
    rw [← integral_indicator_one hc.measurableSet]
    refine integral_mono ((integrable_const _).indicator hc.measurableSet)
      (integrable μ f.continuous) fun x ↦ ?_
    by_cases hx : x ∈ F
    · rw [Set.indicator_of_mem hx]
      exact (hg hx).symm.le
    rw [Set.indicator_of_notMem hx]
    exact (hb x).1
  have h₂ : mean ν f ≤ (ν : Measure BitProb).real U := by
    rw [← integral_indicator_one ho.measurableSet]
    refine integral_mono (integrable ν f.continuous)
      ((integrable_const _).indicator ho.measurableSet) fun x ↦ ?_
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact (hb x).2
    rw [Set.indicator_of_notMem hx]
    exact (hf hx).le
  have h₃ : (μ : Measure BitProb).real (S \ F) < ε :=
    ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
      hμ).trans_eq (ENNReal.toReal_ofReal hp.le)
  have h₄ : (ν : Measure BitProb).real (U \ S) < ε :=
    ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
      hν).trans_eq (ENNReal.toReal_ofReal hp.le)
  rw [measureReal_sdiff hF hc.measurableSet] at h₃
  rw [measureReal_sdiff hU hs] at h₄
  unfold ε at h₃ h₄
  linarith only [h f f.continuous hb, h₁, h₂, h₃, h₄, he]

theorem variation_bound
    (h : ∀ f : BitProb → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      |mean μ f - mean ν f| ≤ C) {S : Set BitProb} (hs : MeasurableSet S) :
    |(μ : Measure BitProb).real S - (ν : Measure BitProb).real S| ≤ C := by
  rw [abs_sub_le_iff]
  exact ⟨event_bound (fun f hf hb ↦ (abs_le.mp (h f hf hb)).2) hs,
    event_bound (fun f hf hb ↦ (le_abs_self _).trans
      ((abs_sub_comm _ _).trans_le (h f hf hb))) hs⟩

/-- Lemma 6.4(i) as a uniform bound over all Borel events of posterior probabilities. -/
theorem planted_approximation :
    ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d, ∀ L : ℝ, ∀ hL : L ∈ Set.Icc (0 : ℝ) (d + 1),
      ∀ μ : ProbabilityMeasure Observation, ∀ h : PriorPair μ, InteriorBound (firstLaw μ) 4 →
        ∀ S : Set BitProb, MeasurableSet S →
          |(lastLaw (h.next hd (rate_nonneg d hL.1)) : Measure BitProb).real S -
            (planted (lastLaw μ) d hL.1 : Measure BitProb).real S| ≤ (9 / 10 : ℝ) ^ d := by
  filter_upwards [eventually_tight] with d ht hd L hL μ h hG S hs
  refine variation_bound (fun f hf hb ↦ ?_) hs
  exact (plant_test h hG hd ht hL hf zero_le_one (fun x ↦
    (abs_of_nonneg (hb x).1).trans_le (hb x).2)).trans_eq (one_mul _)

end

end

end Papers.arxiv_2611_05981.Weak
