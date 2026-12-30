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

public import Papers.arxiv_2612_42617.GaussianDecayCount
public import Papers.arxiv_2612_42617.ExponentialWeakDirections

/-! # Weak directions for Gaussian-decay spectra -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The Gaussian-decay upper tail is bounded by an exponential envelope because
the coordinate index starts at one. Its first lower eigenvalue is unchanged. -/
theorem gaussianDecay_weakDirections_eventually {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {σsq : ℝ≥0}
    {η L U R ν φlo : ℝ} (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R)
    (hσ : 0 < σsq) (hν : 1 ≤ ν) (hφlo : 0 < φlo)
    (haspect : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n)
    (hnoise : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1)
    (hspectra : ∀ᶠ n in atTop, ∀ d ∈ spectra n, HasGaussianDecaySpectrum d η L U) :
    ∀ᶠ n in atTop, HasWeakDirectionBound n (spectra n) (c n) σsq ν R (φlo/2) := by
  apply weakDirections_eventually_of_exponential_upper (H:=L*Real.exp (-η)) hη
    (mul_pos hL (Real.exp_pos _)) hU hR hσ hν hφlo haspect hnoise
  · filter_upwards [hspectra] with n hs d hd j
    have hj : 1 ≤ ((j.val+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    refine ⟨by simpa using (mul_nonneg hL.le (Real.exp_pos _).le).trans ((hs d hd) j).1,?_⟩
    apply ((hs d hd) j).2.trans
    apply mul_le_mul_of_nonneg_left _ hU.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hη.le)
    rw [pow_two]
    exact le_mul_of_one_le_right (zero_le_one.trans hj) hj
  · filter_upwards [hspectra] with n hs d hd hp
    simpa using ((hs d hd) ⟨0,hp⟩).1

end Papers.arxiv_2612_42617
