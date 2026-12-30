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

public import Papers.quantum_learning_and_measurement.LearnBridgeFourierPeriod

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Vector tests restricted to an arbitrary part of the unit interval
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel

/-- Fields of `Test` for vector tests restricted to an arbitrary part of the unit interval:
`measurable`, `subset`, `strong`, `limited`, `nonneg`. -/
structure Test (I : Set ℝ) (f : ℝ → E) (a : ℝ) : Prop where
  /-- `Test.measurable` has type `MeasurableSet I`. -/
  measurable : MeasurableSet I
  /-- `Test.subset` has type `I ⊆ time`. -/
  subset : I ⊆ time
  /-- `Test.strong` has type `StronglyMeasurable f`. -/
  strong : StronglyMeasurable f
  /-- `Test.limited` has type `∀ t ∈ I, ‖f t‖ ≤ a`. -/
  limited : ∀ t ∈ I, ‖f t‖ ≤ a
  /-- `Test.nonneg` has type `0 ≤ a`. -/
  nonneg : 0 ≤ a

omit [InnerProductSpace ℂ E] in
theorem Test.finite (h : Test I f a) : volume I ≠ ∞ :=
  measure_ne_top_of_subset h.subset (by unfold time; simp [Real.volume_Ico])

omit [InnerProductSpace ℂ E] in
theorem Test.integrable (h : Test I f a) : IntegrableOn f I :=
  (integrableOn_const h.finite).mono' h.strong.aestronglyMeasurable
    ((ae_restrict_mem h.measurable).mono h.limited)

omit [InnerProductSpace ℂ E] in
theorem Test.integrable_sq (h : Test I f a) : IntegrableOn (fun t => ‖f t‖^2) I :=
  (show IntegrableOn (fun _ => a^2) I volume from integrableOn_const h.finite).mono'
    (((show Continuous (fun x : ℝ => x^2) by fun_prop).comp_stronglyMeasurable
        h.strong.norm).aestronglyMeasurable)
    ((ae_restrict_mem h.measurable).mono fun t ht => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.limited _ ht) 2)

omit [InnerProductSpace ℂ E] in
theorem Test.energy (h : Test I f a) : (∫ t in I, ‖f t‖^2) ≤ volume.real I * a^2 := by
  refine (integral_mono_ae h.integrable_sq (integrableOn_const h.finite)
    ((ae_restrict_mem h.measurable).mono fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (h.limited t ht) 2)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

variable [CompleteSpace E]

theorem Test.bessel (h : Test I f a) {φ : ℤ → ℝ → ℂ} {u : Set ℝ}
    [IsFiniteMeasure (volume.restrict u)]
    (S : System (volume.restrict u) φ c) (hu : time ⊆ u) (s : Finset ℤ) :
    ∑ i ∈ s, ‖coeff (volume.restrict I) (φ i) f‖^2 ≤ c * (volume.real I * a^2) := by
  have hsub := Set.inter_eq_self_of_subset_right (h.subset.trans hu)
  have hi : Integrable (I.indicator f) (volume.restrict u) :=
    (integrable_indicator_iff h.measurable).mpr (by
      rw [IntegrableOn,Measure.restrict_restrict h.measurable,
        Set.inter_eq_self_of_subset_left (h.subset.trans hu)]
      exact h.integrable)
  have he (t : ℝ) : ‖I.indicator f t‖^2 = I.indicator (fun t => ‖f t‖^2) t := by
    by_cases ht : t ∈ I <;> simp [Set.indicator,ht]
  have hi₂ : Integrable (fun t => ‖I.indicator f t‖^2) (volume.restrict u) := by
    simp_rw [he]
    refine (integrable_indicator_iff h.measurable).mpr ?_
    rw [IntegrableOn,Measure.restrict_restrict h.measurable,
      Set.inter_eq_self_of_subset_left (h.subset.trans hu)]
    exact h.integrable_sq
  have hh := S.bessel s hi hi₂
  have he' (i : ℤ) : coeff (volume.restrict u) (φ i) (I.indicator f) =
      coeff (volume.restrict I) (φ i) f := by
    simp only [coeff,← Set.indicator_smul, setIntegral_indicator h.measurable,hsub]
  simp_rw [he',he] at hh
  rw [setIntegral_indicator h.measurable,hsub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.energy S.positive.le)


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
