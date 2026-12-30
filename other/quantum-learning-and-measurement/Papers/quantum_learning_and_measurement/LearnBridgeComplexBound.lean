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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectSum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Combining real and imaginary product measurements for two models
-/

open MeasureTheory Finset
open scoped Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
open ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {A : Ops X E} {B : Ops X F} {v w : E} {v' w' : F}

attribute [local instance] realIPs

/-- `Both` is given by `∀ g, Legal g → |pairing μ (fun x => (H x).re) g| ≤ c ∧ |pairing μ (fun x
=> (H x).im) g| ≤ c`. -/
def Both (μ : ∀ i, Measure (X i)) (H : (∀ i, X i) → ℂ) (c : ℝ) :=
  ∀ g, Legal g → |pairing μ (fun x => (H x).re) g| ≤ c ∧
    |pairing μ (fun x => (H x).im) g| ≤ c

theorem amp_integrable_real (ha : 0 < a) (hb : 0 < b)
    (hA : Limited A a) (hm : StrongOps A) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) :
    Integrable (fun x => (amp A v w x).re) (Measure.pi μ) := by
  have hi := integral_coefficient (μ := μ) (normal_contract ha hA)
    (normal_measurable a hm) (divide_vector hb hv) (divide_vector hb hw)
  have he : coefficient (normal a A) (b⁻¹ • v) (b⁻¹ • w) =
      (fun x => (a^n*b^2)⁻¹ * (amp A v w x).re) := funext (normal_form a b A v w)
  rw [he] at hi
  have hp : a^n*b^2 ≠ 0 := by positivity
  have heq : (fun x => a^n*b^2 * ((a^n*b^2)⁻¹ * (amp A v w x).re)) =
      (fun x => (amp A v w x).re) := by
    funext x
    rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  rw [← heq]
  exact hi.const_mul (a^n*b^2)

omit [∀ i, MeasurableSpace (X i)] in
theorem amp_imaginary (A : Ops X E) (v w : E) (x : ∀ i, X i) :
    (amp A (Complex.I • v) w x).re = (amp A v w x).im := by
  simp [amp, inner_smul_left]

variable [CompleteSpace E] [CompleteSpace F]

theorem amp_bound (ha : 0 < a) (hb : 0 < b)
    (hA : Limited A a) (hm : StrongOps A) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (ht : Both μ (amp A v w) c) (hn : 1 ≤ n) :
    ∫ x, ‖amp A v w x‖ ∂Measure.pi μ ≤
      2 * (a^n*b^2 * rate n (c / (a^n*b^2))) := by
  have hI : ‖Complex.I • v‖ ≤ b := by rw [norm_smul, Complex.norm_I, one_mul]; exact hv
  have hi := amp_integrable_real (μ := μ) ha hb hA hm hv hw
  have hj := amp_integrable_real (μ := μ) ha hb hA hm hI hw
  have hr := scaled_predictor (μ := μ) ha hb hA hm hv hw (fun g hg => (ht g hg).1) hn
  have ht' : ∀ g, Legal g → |pairing μ
      (fun x => (amp A (Complex.I • v) w x).re) g| ≤ c := by
    simp_rw [amp_imaginary]
    exact fun g hg => (ht g hg).2
  have hh := scaled_predictor ha hb hA hm hI hw ht' hn
  simp_rw [amp_imaginary] at hj hh
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hi.abs.add hj.abs)
      (Filter.Eventually.of_forall fun x => Complex.norm_le_abs_re_add_abs_im _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.abs hj.abs, two_mul]
  exact add_le_add hr hh

theorem difference_bound (ha : 0 < a)
    (hA : Limited A a) (hm : StrongOps A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hB : Limited B a) (hm' : StrongOps B) (hv' : ‖v'‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (ht : Both μ (fun x => amp A v w x - amp B v' w' x) c) (hn : 1 ≤ n) :
    ∫ x, ‖amp A v w x - amp B v' w' x‖ ∂Measure.pi μ ≤
      2 * (a^n*2 * rate n (c / (a^n*2))) := by
  have ht' : Both μ (amp (parallelOps A B) (pair v (-v')) (pair w w')) c := by
    rw [show amp (parallelOps A B) (pair v (-v')) (pair w w') =
      fun x => amp A v w x - amp B v' w' x from funext (parallel_amp _ _ _ _ _ _)]
    exact ht
  have hh := amp_bound ha (by positivity : 0 < Real.sqrt 2)
    (parallel_limited hA hB) (parallel_strong hm hm')
    (pair_small hv (by rw [norm_neg]; exact hv')) (pair_small hw hw') ht' hn
  simp_rw [parallel_amp, Real.sq_sqrt zero_le_two] at hh
  exact hh


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
