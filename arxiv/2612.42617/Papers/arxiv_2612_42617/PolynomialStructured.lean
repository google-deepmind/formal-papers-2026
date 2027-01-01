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

/-! # Comparison of the structured rate with the clean crossover -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- The structured risk is at most a fixed multiple of the clean crossover
to the power ν for every measurement variance. The matching lower comparison
holds whenever the measurement variance is at most the clean crossover. -/
theorem structuredRate_crossover_bounds {p n : ℕ} {S : Set (Fin p → ℝ)}
    {R ν t : ℝ} (c σsq : ℝ≥0) (hne : S.Nonempty) (hν : 0 ≤ ν) (hσ : 0 < σsq)
    (ht : 0 < t) (htdef : t = cleanCrossoverScale n S R ν σsq) :
    classStructuredRate n S c σsq ν R ≤ R^2*(2*t)^ν ∧
      ((c:ℝ) ≤ t → R^2*t^ν ≤ (2*(2:ℝ)^(ν+1))*classStructuredRate n S c σsq ν R) := by
  refine ⟨?_, fun hc => crossover_clean_le_classStructuredRate hne c σsq hν ht htdef hc⟩
  obtain ⟨d,hd⟩ := hne
  unfold classStructuredRate
  apply csSup_le
  · exact ⟨_,d,hd,1,one_pos,rfl⟩
  rintro _ ⟨v, hv, s, hs, rfl⟩
  by_cases hst : s ≤ 2*t
  · apply (min_le_left ..).trans
    have hsmall : s^(ν+1)/(s+c) ≤ s^ν := by
      rw [Real.rpow_add_one hs.ne']
      exact (div_le_iff₀ (add_pos_of_pos_of_nonneg hs c.val_nonneg)).mpr
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right c.val_nonneg) (Real.rpow_nonneg hs.le _))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hsmall.trans (Real.rpow_le_rpow hs.le hst hν)) (sq_nonneg _)
  · apply (min_le_right ..).trans
    have hcnt := (eigenvalueCountAt_antitone v (le_of_not_ge hst)).trans
      (eigenvalueCountAt_le_class hv (2*t))
    change (σsq:ℝ) * eigenvalueCountAt v s / n ≤ _
    calc
      _ ≤ (σsq:ℝ) * ((classEigenvalueCount S (2*t):ℝ)/n) := by rw [← mul_div_assoc]; gcongr
      _ ≤ (σsq:ℝ)*((R^2*(2:ℝ)^ν/σsq)*t^ν) :=
        mul_le_mul_of_nonneg_left (cleanCrossover_countRatio_lt htdef ht hσ).le σsq.val_nonneg
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le]; field_simp

end Papers.arxiv_2612_42617
