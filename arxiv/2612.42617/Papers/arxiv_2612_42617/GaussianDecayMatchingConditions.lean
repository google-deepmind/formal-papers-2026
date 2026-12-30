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

public import Papers.arxiv_2612_42617.GaussianDecayCrossover
public import Papers.arxiv_2612_42617.GaussianDecayRegularity
public import Papers.arxiv_2612_42617.GaussianDecayWeakDirections
public import Papers.arxiv_2612_42617.MatchingMinimax

/-! # The minimax hypotheses for Gaussian-decay covariance families -/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

/-- The envelope constants and the aspect bounds are fixed before the covariance
and noise sequences. Each allowed spectrum represents all its orientations. -/
structure GaussianDecayModel {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
    (c : ℕ → ℝ≥0) (η L U φlo φhi : ℝ) : Prop where
  aspect : ∀ᶠ n : ℕ in atTop, φlo ≤ (p n:ℝ)/n ∧ (p n:ℝ)/n ≤ φhi
  vanishing : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0)
  nonempty : ∀ᶠ n in atTop, (S n).Nonempty
  spectra : ∀ᶠ n in atTop, ∀ d ∈ S n, HasGaussianDecaySpectrum d η L U

/-- The two-sided Gaussian-decay envelope verifies the general minimax theorem's
class hypotheses, uniformly over the model sequences. -/
theorem gaussianDecay_matchingRateConditions {η L U R ν φlo φhi : ℝ} (σsq : ℝ≥0)
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν) (hσ : 0 < σsq)
    (hφ : 0 < φlo) :
    ∃ E : ℝ, 0 < E ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0),
      GaussianDecayModel S c η L U φlo φhi →
      MatchingRateConditions S c (fun n => cleanCrossoverScale n (S n) R ν
        σsq) σsq ν R U φhi E (2*E) (φlo/2) := by
  obtain ⟨E,hE,hregular⟩ := gaussianDecay_spectralRegularity hη hL hLU
  refine ⟨E,hE,?_⟩
  intro p S c h
  have hν₀ := zero_lt_one.trans_le hν
  have hU := hL.trans_le hLU
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hdim := h.aspect.mono fun _ h => h.1
  have ht := gaussianDecay_crossover_eventually (R:=R) (ν:=ν) hη hL hU hR hν₀ hσ' hφ hdim
  let l := ((σsq:ℝ)*(Real.sqrt (ν⁻¹/η)/4)/R^2)^ν⁻¹
  let u := ((σsq:ℝ)*(4*Real.sqrt (ν⁻¹/η))/R^2)^ν⁻¹
  let t := fun n => cleanCrossoverScale n (S n) R ν σsq
  have hband : ∀ᶠ n : ℕ in atTop, l*(Real.sqrt (Real.log n)/n)^ν⁻¹ ≤ t n ∧ t n ≤
    u*(Real.sqrt (Real.log n)/n)^ν⁻¹ := by
    filter_upwards [ht,h.nonempty,h.spectra] with n htn hne hs
    exact htn (S n) hne hs
  have hlimits := gaussianDecay_scale_limits hν₀ (show 0 < l by dsimp [l]; positivity) hband
  have hhead := mul_pos hL (Real.exp_pos (-η))
  refine ⟨?_,h.aspect.mono (fun _ hh => hh.2),h.vanishing,
    ⟨L*Real.exp (-η),hhead,h.spectra.mono (fun n hs => (hregular (S n) hs).1)⟩,
    ⟨L*Real.exp (-η),hhead,h.spectra.mono (fun n hs => (hregular (S n) hs).2)⟩,
    Eventually.of_forall (fun _ => rfl),hlimits.1,hlimits.2.1,hlimits.2.2,
    gaussianDecay_weakDirections_eventually hη hL hU hR hσ hν hφ hdim
      (h.vanishing.eventually_le_const zero_lt_one) h.spectra⟩
  filter_upwards [h.spectra] with n hs d hd i
  exact ⟨(mul_nonneg hL.le (Real.exp_pos _).le).trans (hs d hd i).1,
    (hs d hd i).2.trans (mul_le_of_le_one_right hU.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sq_nonneg _))))⟩

end Papers.arxiv_2612_42617
