/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.ExponentialShifts
import Mathlib.NumberTheory.Harmonic.Bounds
import PaperLib.Probability.ExtremeValue.ExponentialMaxima

/-!
# Expected maximum of the exponential shifts

The logarithmic bound used in both stability estimates of §4.2.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The maximum of the unshifted exponentials. -/
@[expose] def expShiftMaximum (δ : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty δ

theorem le_expShiftMaximum (δ : ι → ℝ) (i : ι) : δ i ≤ expShiftMaximum δ :=
  Finset.le_sup' δ (Finset.mem_univ i)

private theorem expShiftMaximum_eq_finFamilyMax (e : ι ≃ Fin (Fintype.card ι))
    [NeZero (Fintype.card ι)] :
    expShiftMaximum = finFamilyMax (fun j (δ : ι → ℝ) ↦ δ (e.symm j)) := by
  funext δ
  rw [expShiftMaximum, finFamilyMax_apply]
  apply le_antisymm <;> rw [Finset.sup'_le_iff]
  · intro i _
    have h := Finset.le_sup' (fun j ↦ δ (e.symm j)) (Finset.mem_univ (e i))
    simpa only [e.symm_apply_apply] using h
  · exact fun j _ ↦ le_expShiftMaximum δ (e.symm j)

theorem expShiftMaximum_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable (expShiftMaximum (ι := ι)) (expShiftLaw ι β) := by
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin ι
  rw [expShiftMaximum_eq_finFamilyMax e]
  exact integrable_finFamilyMax_expMeasure hβ fun j ↦
    (measurePreserving_eval (fun _ : ι ↦ expMeasure β) (e.symm j)).hasLaw

/-- The exact harmonic expectation gives the logarithmic bound on the largest shift. -/
theorem expShiftMaximum_expectation_le {β : ℝ} (hβ : 0 < β) :
    (∫ δ, expShiftMaximum δ ∂expShiftLaw ι β) ≤ (1 + Real.log (Fintype.card ι)) / β := by
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let : IsProbabilityMeasure (expShiftLaw ι β) := expShiftLaw_isProbabilityMeasure ι hβ
  let : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin ι
  have hind : iIndepFun (fun j (δ : ι → ℝ) ↦ δ (e.symm j)) (expShiftLaw ι β) :=
    (iIndepFun_pi (μ := fun _ : ι ↦ expMeasure β) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ aemeasurable_id).precomp e.symm.injective
  rw [expShiftMaximum_eq_finFamilyMax e,
    integral_finFamilyMax_expMeasure hβ hind
      (fun j ↦ (measurePreserving_eval (fun _ : ι ↦ expMeasure β) (e.symm j)).hasLaw),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (inv_nonneg.mpr hβ.le)

end

end

end Papers.arxiv_2609_32357
