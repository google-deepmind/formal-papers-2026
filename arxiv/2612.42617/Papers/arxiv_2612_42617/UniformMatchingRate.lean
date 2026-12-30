/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.MatchingMinimax

/-! # A common starting sample size for the matching rate -/

@[expose] public section

open Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2612_42617

/-- A family has a common eventual bound if it holds along every choice of
one member at each sample size. A choice of a failing member proves the reverse implication. -/
theorem eventually_forall_iff_all_selections {ι : Type*} [Nonempty ι]
    (P : ℕ → ι → Prop) :
    (∀ᶠ n in atTop, ∀ i, P n i) ↔ ∀ s : ℕ → ι, ∀ᶠ n in atTop, P n (s n) := by
  classical
  constructor
  · exact fun h s => h.mono fun n hn => hn (s n)
  · intro h
    let s (n : ℕ) : ι := if hf : ∃ i, ¬ P n i then hf.choose else Classical.ofNonempty
    filter_upwards [h s] with n hn i
    by_contra hf
    have hex : ∃ i, ¬ P n i := ⟨i, hf⟩
    exact hex.choose_spec (by simpa [s, hex] using hn)

/-- Common envelopes for the three limits and common thresholds for the
pointwise hypotheses ensure admissibility along every selection. The envelopes
can decay arbitrarily slowly. -/
theorem matchingRateConditions_of_uniform_controls {ι : Type*} {dim : ι → ℕ → ℕ}
    {spectra : (i : ι) → (n : ℕ) → Set (Fin (dim i n) → ℝ)}
    {c : ι → ℕ → ℝ≥0} {t : ι → ℕ → ℝ} {σsq : ℝ≥0} {ν R dMax φ E L κ t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hfinite : ∀ᶠ n in atTop, ∀ i,
      (∀ d ∈ spectra i n, ∀ j, 0 ≤ d j ∧ d j ≤ dMax) ∧ (dim i n : ℝ) / n ≤ φ ∧
      HasEffectiveDimensionBound (spectra i n) E t₁ ∧ HasScaleRegularity (spectra i n) L t₂ ∧
      t i n = cleanCrossoverScale n (spectra i n) R ν σsq ∧ 0 < t i n ∧
      HasWeakDirectionBound n (spectra i n) (c i n) σsq ν R κ)
    (hlimits : ∀ᶠ n in atTop, ∀ i, (c i n : ℝ) ≤ e n ∧ |t i n| ≤ e n ∧
      |Real.log ((t i n)⁻¹) / n| ≤ e n) (s : ℕ → ι) :
    MatchingRateConditions (fun n => spectra (s n) n) (fun n => c (s n) n)
      (fun n => t (s n) n) σsq ν R dMax φ E L κ := by
  have hlim {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, |f n| ≤ e n) : Tendsto f atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using he.neg) he
    · exact hf.mono fun n hh => (abs_le.mp hh).1
    · exact hf.mono fun n hh => (abs_le.mp hh).2
  have h := hfinite.mono fun n hn => hn (s n)
  have u := hlimits.mono fun n hn => hn (s n)
  exact ⟨h.mono (fun _ hn => hn.1), h.mono (fun _ hn => hn.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (.of_forall fun n => (c (s n) n).val_nonneg) (u.mono fun _ hn => hn.1),
    ⟨t₁, ht₁, h.mono (fun _ hn => hn.2.2.1)⟩, ⟨t₂, ht₂, h.mono (fun _ hn => hn.2.2.2.1)⟩,
    h.mono (fun _ hn => hn.2.2.2.2.1), h.mono (fun _ hn => hn.2.2.2.2.2.1),
    hlim (u.mono fun _ hn => hn.2.1), hlim (u.mono fun _ hn => hn.2.2),
    h.mono (fun _ hn => hn.2.2.2.2.2.2)⟩

/-- If the matching-rate hypotheses hold after arbitrary selection at each
sample size, the paper's estimator and minimax inequalities hold from one
sample size onward for the entire family. The rate constants precede the family. -/
theorem thresholdTikhonov_minimax_matching_rate_uniform (k : ℕ) {A b E L φ dMax κ ν R : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hR : 0 < R) (hν : 1 ≤ ν) (hκ : 0 < κ)
    (hD : 0 ≤ dMax) (hφ : 0 ≤ φ) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hA : 2 ≤ A) (hAφ : φ / A < biasComparisonTolerance) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {ι : Type*} [Nonempty ι] (dim : ι → ℕ → ℕ)
      (spectra : (i : ι) → (n : ℕ) → Set (Fin (dim i n) → ℝ))
      (c : ι → ℕ → ℝ≥0) (t : ι → ℕ → ℝ),
      (∀ s : ℕ → ι, MatchingRateConditions (fun n => spectra (s n) n)
        (fun n => c (s n) n) (fun n => t (s n) n) σsq ν R dMax φ E L κ) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i,
        let rate := classMatchingRate n (spectra i n) (c i n) σsq ν R
        let risk := minimaxLearningRisk n (spectra i n) ν R (c i n) σsq
        let f := thresholdTikhonov (k+1) (A * max (t i n) (c i n : ℝ)) (b * c i n)
        let worst := worstLearningRisk (n := n) (spectra i n) ν R (c i n) σsq (spectralEstimator f)
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m, M, hm, hM, h⟩ := thresholdTikhonov_minimax_matching_rate
    k σsq hσ hR hν hκ hD hφ hE hL hA hAφ hb hq
  refine ⟨m, M, hm, hM, ?_⟩
  intro ι _ dim spectra c t hfamily
  apply eventually_atTop.1
  apply (eventually_forall_iff_all_selections _).2
  intro s
  exact h _ _ _ (hfamily s)

end Papers.arxiv_2612_42617
