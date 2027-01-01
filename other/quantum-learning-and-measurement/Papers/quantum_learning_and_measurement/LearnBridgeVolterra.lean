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

public import Papers.quantum_learning_and_measurement.LearnBridgeBitGap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Volterra iteration of a bounded strongly measurable generator
-/

open MeasureTheory Set
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {F G : ℝ → A} {l r t a : ℝ} {m n : ℕ}

/-- Fields of `Generator` for volterra iteration of a bounded strongly measurable generator:
`measurable`, `limited`. -/
structure Generator (F : ℝ → A) (a : ℝ) : Prop where
  /-- `Generator.measurable` has type `StronglyMeasurable F`. -/
  measurable : StronglyMeasurable F
  /-- `Generator.limited` has type `∀ t, ‖F t‖ ≤ a`. -/
  limited : ∀ t, ‖F t‖ ≤ a

/-- `iter` in volterra iteration of a bounded strongly measurable generator. -/
def iter (F : ℝ → A) (l : ℝ) : ℕ → ℝ → A
  | 0, _ => 1
  | n+1, t => ∫ s in Ico l t, F s * iter F l n s

/-- `terms` is given by `iter F l n r`. -/
def terms (F : ℝ → A) (l r : ℝ) (n : ℕ) := iter F l n r

omit [NormedAlgebra ℝ A] in
theorem Generator.nonneg (h : Generator F a) : 0 ≤ a :=
  (norm_nonneg _).trans (h.limited 0)

omit [NormedAlgebra ℝ A] in
theorem Generator.times (h : Generator F a) {X : ℝ → A} (hx : Continuous X) (l r : ℝ) :
    IntervalIntegrable (fun t => F t * X t) volume l r := by
  refine ((continuous_const.mul hx.norm : Continuous fun t => a * ‖X t‖).intervalIntegrable l
      r).mono_fun'
    (h.measurable.mul hx.stronglyMeasurable).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h.limited t) (norm_nonneg _))

theorem continuous_primitive {g : ℝ → A} (hg : ∀ x y, IntervalIntegrable g volume x y) (l : ℝ) :
    Continuous (fun t => ∫ s in Ico l t, g s) := by
  have h := (intervalIntegral.continuous_primitive hg l).comp (continuous_const.max continuous_id :
      Continuous fun t => max l t)
  apply h.congr
  intro t
  change (∫ s in l..max l t, g s) = _
  rcases le_total l t with hl | hl
  · rw [max_eq_right hl, intervalIntegral.integral_of_le hl, integral_Ico_eq_integral_Ioc]
  rw [max_eq_left hl, intervalIntegral.integral_same, Ico_eq_empty_of_le hl, setIntegral_empty]

theorem Generator.iter_continuous (h : Generator F a) (l : ℝ) (n : ℕ) :
    Continuous (iter F l n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_primitive (h.times ih) l

theorem Generator.integrable (h : Generator F a) (l r : ℝ) (n : ℕ) :
    IntegrableOn (fun s => F s * iter F l n s) (Ico l r) := by
  rcases le_total l r with hl | hl
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hl).mp
      (h.times (h.iter_continuous l n) l r)).mono_set Ico_subset_Icc_self
  rw [Ico_eq_empty_of_le hl]
  exact integrableOn_empty


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
