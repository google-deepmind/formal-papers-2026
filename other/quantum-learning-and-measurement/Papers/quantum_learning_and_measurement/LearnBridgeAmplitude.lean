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

public import Papers.quantum_learning_and_measurement.LearnBridgeComplexBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurability and pointwise bounds for time-dependent amplitudes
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

theorem amp_measurable_re (ha : 0 < a) (hA : Limited A a) (hm : StrongOps A)
    (v w : E) : Measurable (fun x => (amp A v w x).re) := by
  let G := coefficient (normal a A) ((1 : ℝ)⁻¹ • v) ((1 : ℝ)⁻¹ • w)
  have hg : Measurable G := measurable_coefficient (normal_contract ha hA)
    (normal_measurable a hm) _ _
  have he : (fun x => (amp A v w x).re) = (fun x => a^n * G x) := by
    funext x
    rw [show G x = _ from normal_form a 1 A v w x, one_pow, mul_one,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [he]
  exact measurable_const.mul hg

theorem amp_measurable (ha : 0 < a) (hA : Limited A a) (hm : StrongOps A) (v w : E) :
    Measurable (amp A v w) := by
  have hr := amp_measurable_re ha hA hm v w
  have hi := amp_measurable_re ha hA hm (Complex.I • v) w
  simp_rw [amp_imaginary] at hi
  have he : amp A v w = fun x =>
      ((amp A v w x).re : ℂ) + ((amp A v w x).im : ℂ) * Complex.I :=
    funext fun x => (Complex.re_add_im _).symm
  rw [he]
  exact (Complex.continuous_ofReal.measurable.comp hr).add
    ((Complex.continuous_ofReal.measurable.comp hi).mul measurable_const)

omit [∀ i, MeasurableSpace (X i)] in
theorem act_bound (ha : 0 ≤ a) (hA : Limited A a) (hw : ‖w‖ ≤ 1) (x : ∀ i, X i) :
    ‖act A w x‖ ≤ a^n := by
  induction n with
  | zero => rw [act,pow_zero]; exact hw
  | succ n ih =>
    rw [act, pow_succ']
    exact ((A 0 _).le_of_opNorm_le (hA _ _) _).trans
      (mul_le_mul_of_nonneg_left
        (ih (A := fun i => A i.succ) (fun i => hA i.succ) (Fin.tail x)) ha)

omit [∀ i, MeasurableSpace (X i)] in
theorem amp_size (ha : 0 ≤ a) (hA : Limited A a) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (x : ∀ i, X i) : ‖amp A v w x‖ ≤ a^n :=
  (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans
    (act_bound ha hA hw x))

omit [∀ i, MeasurableSpace (X i)] in
theorem difference_size (ha : 0 ≤ a) (hA : Limited A a) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hB : Limited B a) (hv' : ‖v'‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (x : ∀ i, X i) :
    ‖amp A v w x - amp B v' w' x‖ ≤ 2 * a^n := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (amp_size ha hA hv hw x) (amp_size ha hB hv' hw' x))


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
