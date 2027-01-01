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

public import Papers.arxiv_2612_42617.SourceBiasBounds

/-!
# Latent minimax lower bound (Proposition D.1)

The sign experiment pays a factor 3/8 for each coordinate and uses a
variance budget of 1/16. The resulting constant 3/128 is uniform in the
spectrum, threshold and measurement variance.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Proposition D.1. Take the two suprema of the pointwise sign bound.
No upper bound on the measurement variance or on the eigenvalues is needed
for this part of the minimax lower bound. -/
theorem latent_minimax_lower_bound {spectra : Set (Fin p → ℝ)}
    {c σ₀sq : ℝ≥0} {ν R : ℝ} (hn : 0 < n) (hσ : 0 < σ₀sq)
    (hν : 1 ≤ ν) (hR : 0 ≤ R) (hd : ∀ d ∈ spectra, ∀ i, 0 ≤ d i) :
    ENNReal.ofReal (3/128) *
      (⨆ d ∈ spectra, ⨆ (t : ℝ) (_ : 0 < t),
        ENNReal.ofReal (structuredRateAt n d c σ₀sq ν R t)) ≤
      minimaxLearningRisk n spectra ν R c σ₀sq := by
  simp only [ENNReal.mul_iSup, iSup_le_iff]
  intro d hmem t ht
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact structuredRateAt_le_minimaxLearningRisk hmem (hd d hmem) hn hσ hν hR ht

/-- The real supremum used for the matching upper bound equals the nested
supremum in the lower bound after embedding in the extended nonnegative reals.
The variance term bounds every candidate by σ₀² p/n. -/
theorem ofReal_classStructuredRate_eq_iSup (n : ℕ) (spectra : Set (Fin p → ℝ))
    (c σ₀sq : ℝ≥0) (ν R : ℝ) :
    ENNReal.ofReal (classStructuredRate n spectra c σ₀sq ν R) =
      ⨆ d ∈ spectra, ⨆ (t : ℝ) (_ : 0 < t),
        ENNReal.ofReal (structuredRateAt n d c σ₀sq ν R t) := by
  apply le_antisymm
  · let J := ⨆ e ∈ spectra, ⨆ (t : ℝ) (_ : 0 < t),
      ENNReal.ofReal (structuredRateAt n e c σ₀sq ν R t)
    change _ ≤ J
    by_cases hJ : J = ∞
    · exact le_top.trans_eq hJ.symm
    rw [ENNReal.ofReal_le_iff_le_toReal hJ]
    apply Real.sSup_le _ ENNReal.toReal_nonneg
    rintro _ ⟨e, he, t, ht, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hJ]
    exact le_iSup_of_le e <| le_iSup_of_le he <| le_iSup_of_le t <| le_iSup_of_le ht le_rfl
  · refine iSup_le fun d => iSup_le fun hd => iSup_le fun t => iSup_le fun ht => ?_
    exact ENNReal.ofReal_le_ofReal (structuredRateAt_le_classStructuredRate hd c σ₀sq ν R ht)

/-- The same lower bound in terms of the class rate used for upper bounds. -/
theorem classStructuredRate_le_minimaxLearningRisk {spectra : Set (Fin p → ℝ)}
    {c σ₀sq : ℝ≥0} {ν R : ℝ} (hn : 0 < n) (hσ : 0 < σ₀sq)
    (hν : 1 ≤ ν) (hR : 0 ≤ R) (hd : ∀ d ∈ spectra, ∀ i, 0 ≤ d i) :
    ENNReal.ofReal (3/128 * classStructuredRate n spectra c σ₀sq ν R) ≤
      minimaxLearningRisk n spectra ν R c σ₀sq := by
  rw [ENNReal.ofReal_mul (by norm_num), ofReal_classStructuredRate_eq_iSup]
  exact latent_minimax_lower_bound hn hσ hν hR hd

end Papers.arxiv_2612_42617
