/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgeVolterraBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The triangular product rule for noncommuting Bochner primitives
-/

open MeasureTheory Set
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {F G : ℝ → A} {l r t a : ℝ} {m n : ℕ}

/-- `firstLater` is given by `{p : ℝ × ℝ | p.2 < p.1}`. -/
def firstLater := {p : ℝ × ℝ | p.2 < p.1}

theorem measured : MeasurableSet firstLater :=
  measurableSet_lt measurable_snd measurable_fst

theorem triangle_left (F : ℝ → A) (hg : IntegrableOn G (Ico l r)) (ht : t ∈ Ico l r) :
    (∫ s in Ico l r, firstLater.indicator (fun p => F p.1 * G p.2) (t,s)) =
      F t * ∫ s in Ico l t, G s := by
  have he : Ico l t ⊆ Ico l r := Ico_subset_Ico_right ht.2.le
  rw [← integral_const_mul_of_integrable (hg.mono_set he)]
  calc
    _ = ∫ s in Ico l r, (Ico l t).indicator (fun s => F t * G s) s := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      by_cases h : s < t <;> simp [firstLater, indicator, h, hs.1]
    _ = _ := by rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr he]

theorem triangle_right (G : ℝ → A) (hf : IntegrableOn F (Ico l r)) (ht : t ∈ Ico l r) :
    (∫ s in Ico l r, firstLaterᶜ.indicator (fun p => F p.1 * G p.2) (s,t)) =
      (∫ s in Ico l t, F s) * G t := by
  have he : Icc l t ⊆ Ico l r := Icc_subset_Ico_right ht.2
  rw [integral_Ico_eq_integral_Ioc (f := F), ← integral_Icc_eq_integral_Ioc,
    ← integral_mul_const_of_integrable (hf.mono_set he)]
  calc
    _ = ∫ s in Ico l r, (Icc l t).indicator (fun s => F s * G t) s := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      simp [firstLater, indicator, hs.1]
    _ = _ := by rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr he]

theorem product_rule [CompleteSpace A] (hf : IntegrableOn F (Ico l r))
    (hg : IntegrableOn G (Ico l r)) :
    (∫ t in Ico l r, F t) * (∫ t in Ico l r, G t) =
      (∫ t in Ico l r, F t * (∫ s in Ico l t, G s)) +
      (∫ t in Ico l r, (∫ s in Ico l t, F s) * G t) := by
  unfold IntegrableOn at hf hg
  have hp := hf.mul_prod hg
  calc
    _ = ∫ p, F p.1 * G p.2 ∂(volume.restrict (Ico l r)).prod (volume.restrict (Ico l r)) :=
      (integral_prod_bilin (ContinuousLinearMap.mul ℝ A) hf hg).symm
    _ = _ := by
      rw [← integral_add_compl measured hp, ← integral_indicator measured,
        ← integral_indicator measured.compl, integral_prod _ (hp.indicator measured),
        integral_prod_symm _ (hp.indicator measured.compl)]
      exact congrArg₂ (·+·)
        (setIntegral_congr_fun measurableSet_Ico fun _ ht => triangle_left F hg ht)
        (setIntegral_congr_fun measurableSet_Ico fun _ ht => triangle_right G hf ht)


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
