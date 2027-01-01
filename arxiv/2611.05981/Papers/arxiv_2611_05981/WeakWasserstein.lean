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

public import Papers.arxiv_2611_05981.WeakTransport
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Wasserstein stability for all Borel input distributions
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open TauCeti

variable {d : ℕ} {L : ℝ}

theorem optimal (μ ν : ProbabilityMeasure BitProb) :
    ∃ γ : ProbabilityMeasure Observation, firstLaw γ = μ ∧ lastLaw γ = ν ∧
      ENNReal.ofReal (mean γ separation) =
        wassersteinEDist 1 (μ : Measure BitProb) (ν : Measure BitProb) := by
  obtain ⟨ρ, hρ, he⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 1) one_ne_zero ENNReal.one_ne_top (μ : Measure BitProb) (ν : Measure BitProb)
    ⟨_, isCoupling_prod _ _⟩
  let γ : ProbabilityMeasure Observation := ⟨ρ, hρ.isProbabilityMeasure⟩
  refine ⟨γ, ProbabilityMeasure.toMeasure_injective hρ.fst_eq,
    ProbabilityMeasure.toMeasure_injective hρ.snd_eq, ?_⟩
  have hc : Continuous (fun z : Observation ↦ edist z.1 z.2) :=
    continuous_fst.edist continuous_snd
  rw [← he, eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable, mean,
    ofReal_integral_eq_lintegral_ofReal (integrable γ separation_continuous)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact lintegral_congr (fun z ↦ by
    rw [eNorm_eq_self, edist_dist, Subtype.dist_eq, Real.dist_eq]
    rfl)

/-- Lemma 6.4(ii). The extended distance agrees here with ordinary Wasserstein
distance since both probability measures are supported on the unit interval. -/
theorem wasserstein_stability (μ ν : ProbabilityMeasure BitProb) (hd : 0 < d) (hL : 0 ≤ L) :
    wassersteinEDist 1 (planted μ d hL : Measure BitProb) (planted ν d hL : Measure BitProb) ≤
      ENNReal.ofReal (4 * d * L) *
        wassersteinEDist 1 (μ : Measure BitProb) (ν : Measure BitProb) := by
  obtain ⟨γ, rfl, rfl, he⟩ := optimal μ ν
  rw [wassersteinEDist_one_eq_iSup_of_compactSpace, ← he,
    ← ENNReal.ofReal_mul (by positivity)]
  exact iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans (test_stability γ hd hL hf))

end

end

end Papers.arxiv_2611_05981.Weak
