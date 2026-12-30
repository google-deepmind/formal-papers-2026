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

public import Papers.arxiv_2612_42617.SpectralUpperRate
public import Papers.arxiv_2612_42617.WeakDirectionRate

/-! # The matching rate and the general two-term lower bound -/

@[expose] public section

open scoped ENNReal NNReal
namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- The lower-count part of the paper's affected-dimension assumption at one sample size.
The condition is required only for spectra at which the perturbation rate strictly
exceeds the structured rate. The aspect ratio supplies the count's upper bound. -/
def HasWeakDirectionBound (n : ℕ) (spectra : Set (Fin p → ℝ)) (c σsq : ℝ≥0)
    (ν R κ : ℝ) : Prop :=
  ∀ d ∈ spectra, classStructuredRate n {d} c σsq ν R < sourcePerturbationRate d c ν R →
    κ*(n:ℝ) ≤ ((Finset.univ.filter fun j => d j ≤ (c:ℝ)).card : ℝ)

/-- The supremum over thresholds for a single spectrum has the same value in the
nonnegative extended reals and in the real structured-rate definition. -/
theorem ofReal_singletonStructuredRate (d : Fin p → ℝ) (c σsq : ℝ≥0) (ν R : ℝ) :
    ENNReal.ofReal (classStructuredRate n {d} c σsq ν R) =
      ⨆ (s : ℝ) (_ : 0<s), ENNReal.ofReal (structuredRateAt n d c σsq ν R s) := by
  let T : ℝ≥0∞ := ⨆ (s : ℝ) (_ : 0<s), ENNReal.ofReal (structuredRateAt n d c σsq ν R s)
  change _ = T
  apply le_antisymm
  · by_cases hinf : T = ∞
    · rw [hinf]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hinf]
    apply csSup_le
    · exact ⟨_, d, Set.mem_singleton _, 1, one_pos, rfl⟩
    · rintro _ ⟨a, ha, s, hs, rfl⟩
      have hEq : a = d := ha
      subst a
      apply (ENNReal.ofReal_le_iff_le_toReal hinf).mp
      exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  · exact iSup_le fun s => iSup_le fun hs => ENNReal.ofReal_le_ofReal
      (structuredRateAt_le_classStructuredRate (Set.mem_singleton d) c σsq ν R hs)

/-- The general lower rate controls the matching rate with all terms evaluated at
one spectrum before the supremum. This includes c=0, rank zero, and an empty class. -/
theorem classMatchingRate_le_generalLowerRate {spectra : Set (Fin p → ℝ)} (c σsq : ℝ≥0)
    {ν R κ : ℝ} (_hn : 0 < n) (hκ : 0 < κ) (hsize : 2 ≤ κ * (n : ℝ)) (hν : 1 ≤ ν)
    (hd : ∀ d ∈ spectra, ∀ i, 0 ≤ d i) (hweak : HasWeakDirectionBound n spectra c σsq ν R κ) :
    ENNReal.ofReal (min 1 (κ/2)/2) * classMatchingRate n spectra c σsq ν R ≤
      generalLowerRate n spectra ν R c σsq := by
  let α := min 1 (κ/2)
  have hα : 0 ≤ α := le_min zero_le_one (by positivity)
  have hα₁ : α ≤ 1 := min_le_left _ _
  change ENNReal.ofReal (α/2) * _ ≤ _
  rw [classMatchingRate, ENNReal.mul_iSup]
  apply iSup_le
  intro d
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro hmem
  let S := classStructuredRate n {d} c σsq ν R
  let P := sourcePerturbationRate d c ν R
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty d) c σsq ν R
  have hP : 0 ≤ P := by dsimp [P,sourcePerturbationRate]; positivity
  have hST : ENNReal.ofReal S = ⨆ (s : ℝ) (_ :
    0<s), ENNReal.ofReal (structuredRateAt n d c σsq ν R s) :=
    ofReal_singletonStructuredRate d c σsq ν R
  let H := ⨆ (k : Fin p) (_ : 0<d k), ENNReal.ofReal (rotationRate n d c k ν R)
  have hclass : ENNReal.ofReal S + H ≤ generalLowerRate n spectra ν R c σsq := by
    rw [hST]
    exact le_iSup_of_le d (le_iSup_of_le hmem le_rfl)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ α/2)]
  change ENNReal.ofReal (α/2*(S+P)) ≤ _
  apply le_trans _ hclass
  by_cases hdom : S < P
  · obtain ⟨k,hk,hrot⟩ := exists_rotationRate_ge_perturbation d (hd d hmem) c
      hκ hν hsize (hweak d hmem hdom) (hS.trans_lt hdom)
    have hsmall : α/2*(S+P) ≤ α*P := by nlinarith [mul_nonneg hα (sub_nonneg.mpr hdom.le)]
    have hkbound : ENNReal.ofReal (rotationRate n d c k ν R) ≤ H :=
      le_iSup_of_le k (le_iSup_of_le hk le_rfl)
    exact ((ENNReal.ofReal_le_ofReal (hsmall.trans hrot)).trans hkbound).trans (le_add_self)
  · have hp := le_of_not_gt hdom
    have hsmall : α/2*(S+P) ≤ S := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hα₁) hS, mul_nonneg hα (sub_nonneg.mpr hp)]
    exact (ENNReal.ofReal_le_ofReal hsmall).trans le_self_add

end Papers.arxiv_2612_42617
