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

public import Papers.arxiv_2612_42617.PolynomialCrossoverLimits
public import Papers.arxiv_2612_42617.PolynomialRegularity
public import Papers.arxiv_2612_42617.PolynomialWeakDirections
public import Papers.arxiv_2612_42617.MatchingMinimax

/-! # Verifying the minimax hypotheses for polynomial covariance classes -/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

/-- The polynomial family in the paper with constants uniform over sample sizes
and spectra. Each allowed spectrum represents every orthogonal orientation. -/
structure PolynomialModel {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
    (c : ℕ → ℝ≥0) (a L U φlo φhi : ℝ) : Prop where
  aspect : ∀ᶠ n : ℕ in atTop, φlo ≤ (p n:ℝ)/n ∧ (p n:ℝ)/n ≤ φhi
  vanishing : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0)
  nonempty : ∀ᶠ n in atTop, (S n).Nonempty
  spectra : ∀ᶠ n in atTop, ∀ d ∈ S n, HasPolynomialSpectrum d a L U

/-- The polynomial envelope supplies all analytic and weak-direction hypotheses
used by the general minimax theorem, with constants uniform over sequences. -/
theorem polynomial_matchingRateConditions {a L U R ν φlo φhi : ℝ} (σsq : ℝ≥0)
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν) (hσ : 0 < σsq)
    (hφ : 0 < φlo) :
    ∃ E : ℝ, 0 < E ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0),
      PolynomialModel S c a L U φlo φhi →
      MatchingRateConditions S c (fun n => cleanCrossoverScale n (S n) R ν
        σsq) σsq ν R U φhi E (2*E) (φlo/2) := by
  obtain ⟨E,hE,hregular⟩ := polynomial_spectralRegularity ha hL hLU
  refine ⟨E,hE,?_⟩
  intro p S c h
  have ha₀ := zero_lt_one.trans ha
  have hν₀ := zero_lt_one.trans_le hν
  have hU := hL.trans_le hLU
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hdim := h.aspect.mono fun _ h => h.1
  have ht := polynomial_crossover_eventually (R := R) (ν := ν) ha₀ hL hU hR hν₀ hσ' hφ hdim
  let e := a/(a*ν+1)
  let l := ((σsq:ℝ)*L^a⁻¹/(2*R^2))^e
  let u := ((σsq:ℝ)*U^a⁻¹/R^2)^e
  let t := fun n => cleanCrossoverScale n (S n) R ν σsq
  have hband : ∀ᶠ n : ℕ in atTop, l*(n:ℝ)^(-e) ≤ t n ∧ t n ≤ u*(n:ℝ)^(-e) := by
    filter_upwards [ht, h.nonempty, h.spectra] with n htn hne hs
    have hcross := htn (S n) hne hs
    exact ⟨hcross.1,hcross.2.1⟩
  have hlimits := polynomial_scale_limits (show 0 < l by dsimp [l]; positivity)
    (show 0 < e by dsimp [e]; positivity) hband
  refine ⟨?_, h.aspect.mono (fun _ h => h.2), h.vanishing,
    ⟨L,hL,h.spectra.mono (fun n hs => (hregular (S n) hs).1)⟩,
    ⟨L,hL,h.spectra.mono (fun n hs => (hregular (S n) hs).2)⟩,
    Eventually.of_forall (fun _ => rfl), hlimits.1,hlimits.2.1,hlimits.2.2,
    polynomial_weakDirections_eventually ha hL hU hR hσ hν hφ hdim
      (h.vanishing.eventually_le_const zero_lt_one) h.spectra⟩
  filter_upwards [h.spectra] with n hs d hd i
  have hi : 1 ≤ ((i.val+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  exact ⟨(show 0 ≤ L*((i.val+1 : ℕ):ℝ)^(-a) by positivity).trans ((hs d hd) i).1,
    ((hs d hd) i).2.trans (mul_le_of_le_one_right hU.le
      (Real.rpow_le_one_of_one_le_of_nonpos hi (neg_nonpos.mpr ha₀.le)))⟩

end Papers.arxiv_2612_42617
