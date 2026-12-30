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

public import Papers.quantum_learning_and_measurement.ReceiverSkyDecode

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A sign measurement preserving the full qubit chord
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- Squared distance of the vectors of square roots of the outcome probabilities. -/
def roots {A : Type*} [Fintype A] (p q : A → ℝ) :=
  ∑ j, (Real.sqrt (p j) - Real.sqrt (q j))^2

/-- `separationSq` is given by `(Real.cos x - Real.cos y)^2 + (Real.sin x - Real.sin y)^2`. -/
def separationSq (x y : ℝ) :=
  (Real.cos x - Real.cos y)^2 + (Real.sin x - Real.sin y)^2

theorem qubit_chord (x y : ℝ) :
    ‖rotated x - rotated y‖^2 = separationSq x y := by
  rw [qubit_norm]
  simp only [rotated,PiLp.sub_apply,ket_zero,ket_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,separationSq]

variable {H A : Type*} [Fintype A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem any_reading (M : Instrument Qubit H A) (x y : ℝ) :
    roots (outcome M (rotated x)) (outcome M (rotated y)) ≤ separationSq x y := by
  rw [← qubit_chord,← M.total]
  apply Finset.sum_le_sum
  intro j _
  simp only [outcome,Real.sqrt_sq (norm_nonneg _),map_sub]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

lemma roots_balanced {x : ℝ} (hx : |x| ≤ 1 / 10 ^ 32) :
    Real.sqrt (prob balanced x true) = Real.sqrt 2/2 * (Real.cos x + Real.sin x) ∧
    Real.sqrt (prob balanced x false) = Real.sqrt 2/2 * (Real.cos x - Real.sin x) := by
  have hs := abs_le.mp ((Real.abs_sin_le_abs (x:=x)).trans hx)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  have hc : 1/2 ≤ Real.cos x := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=x),hh]
  have hp : 0 ≤ Real.cos x + Real.sin x := by linarith only [hc,hs.1]
  have hm : 0 ≤ Real.cos x - Real.sin x := by linarith only [hc,hs.2]
  have hr : 0 ≤ Real.sqrt 2 / 2 := by positivity
  constructor
  · apply (Real.sqrt_eq_iff_eq_sq (normalized balanced x |>.1 true) (mul_nonneg hr hp)).mpr
    rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
    simp [prob,balanced,intensity]
    ring
  apply (Real.sqrt_eq_iff_eq_sq (normalized balanced x |>.1 false) (mul_nonneg hr hm)).mpr
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
  simp [prob,balanced,intensity]
  ring

theorem isometry {x y : ℝ} (hx : |x| ≤ 1 / 10 ^ 32) (hy : |y| ≤ 1 / 10 ^ 32) :
    roots (prob balanced x) (prob balanced y) = separationSq x y := by
  rw [roots,Fintype.sum_bool,(roots_balanced hx).1,(roots_balanced hx).2,
    (roots_balanced hy).1,(roots_balanced hy).2,← mul_sub,← mul_sub,mul_pow,mul_pow,
    div_pow,Real.sq_sqrt (by norm_num),separationSq]
  ring

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
