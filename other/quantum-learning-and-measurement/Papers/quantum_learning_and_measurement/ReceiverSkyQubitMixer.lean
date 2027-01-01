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

public import Papers.quantum_learning_and_measurement.ReceiverSkyThreeQueries

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Norm-preserving operations for a two-interval one-qubit receiver
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `mixGate` is given by `two u v v (-u)`. -/
def mixGate (u v : ℝ) := two u v v (-u)

theorem mix_action (u v : ℝ) (x : Qubit) :
    mixGate u v x = ket (u*x 0+v*x 1) (v*x 0-u*x 1) := by
  simp only [mixGate,two_apply,neg_mul,sub_eq_add_neg]

theorem mix_norm {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) (x : Qubit) :
    ‖mixGate u v x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [mix_action,qubit_norm,ket_zero,ket_one,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  linear_combination ((x 0).re^2+(x 0).im^2+(x 1).re^2+(x 1).im^2)*h

/-- `layerMix` in norm-preserving operations for a two-interval one-qubit receiver. -/
def layerMix {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) : Qubit →ₗᵢ[ℂ] Qubit where
  toLinearMap := mixGate u v
  norm_map' := mix_norm h

/-- `shift` is given by `two 1 0 0 z`. -/
def shift (z : ℂ) := two 1 0 0 z

theorem shift_action (z : ℂ) (x : Qubit) : shift z x = ket (x 0) (z*x 1) := by
  simp only [shift,two_apply,zero_mul,one_mul,zero_add,add_zero]

theorem shift_norm {z : ℂ} (hz : ‖z‖ = 1) (x : Qubit) : ‖shift z x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [shift_action,qubit_norm,ket_zero,ket_one,norm_mul,hz,one_mul]

theorem shift_twice (z : ℂ) (x : Qubit) : shift z (shift z x) = shift (z^2) x := by
  simp only [shift_action,ket_zero,ket_one,pow_two,mul_assoc]

/-- `splitFactor` is given by `Real.sqrt 2/2`. -/
def splitFactor := Real.sqrt 2/2

theorem split_sq : splitFactor^2 = 1/2 := by
  unfold splitFactor
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- `plusMinus` is given by `mixGate splitFactor splitFactor`. -/
def plusMinus := mixGate splitFactor splitFactor

theorem pm_norm (x : Qubit) : ‖plusMinus x‖ = ‖x‖ :=
  mix_norm (by rw [split_sq];norm_num) x

theorem sum_output (x : Qubit) : ‖(plusMinus x) 0‖^2 = ‖x 0+x 1‖^2/2 := by
  rw [plusMinus,mix_action,ket_zero,← mul_add,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,split_sq]
  ring

theorem output_cross (x : Qubit) (hx : ‖x‖ = 1) :
    ‖(plusMinus x) 0‖^2 = (1+2*(x 1 * conj (x 0)).re)/2 := by
  have h := qubit_norm x
  rw [hx,one_pow] at h
  rw [sum_output,norm_add_sq (𝕜:=ℂ)]
  simp only [RCLike.inner_apply,RCLike.re_to_complex]
  linarith only [h]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
