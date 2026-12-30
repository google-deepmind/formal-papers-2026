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

public import Papers.quantum_learning_and_measurement.LearnBridgeIncomingNorm
public import Papers.quantum_learning_and_measurement.BlockCubature

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Stacked Kraus densities over an arbitrary outcome space

Only the effect must be integrable for the mass and quadrature arguments.
The continuation will separately specify its record kernel.
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

variable {Hout : Type*} [NormedAddCommGroup Hout] [InnerProductSpace ℂ Hout]
  [CompleteSpace H] [CompleteSpace G]
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Fields of `Instrument` for stacked Kraus densities over an arbitrary outcome space: `stack`,
`integrable`, `total`. -/
structure Instrument (ν : Measure Y) (H G : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] where
  /-- `Instrument.stack` has type `Y → H →L[ℂ] G`. -/
  stack : Y → H →L[ℂ] G
  /-- `Instrument.integrable` has type `Integrable (fun y => effect (stack y)) ν`. -/
  integrable : Integrable (fun y => effect (stack y)) ν
  /-- `Instrument.total` has type `(∫ y, effect (stack y) ∂ν) = 1`. -/
  total : (∫ y, effect (stack y) ∂ν) = 1

namespace Instrument
variable (I : Instrument ν H G)

theorem mass_integrable (v : Joint E H) :
    Integrable (fun y => ‖send (I.stack y) v‖^2) ν := by
  simp_rw [← reduced_effect]
  exact (reduced v).integrable_comp I.integrable

theorem mass (v : Joint E H) :
    (∫ y, ‖send (I.stack y) v‖^2 ∂ν) = ‖v‖^2 := by
  simp_rw [← reduced_effect]
  rw [(reduced v).integral_comp_comm I.integrable,I.total,reduced_one]

theorem mass_nn (v : Joint E H) :
    (∫⁻ y, ENNReal.ofReal (‖send (I.stack y) v‖^2) ∂ν) = ENNReal.ofReal (‖v‖^2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (I.mass_integrable v)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),I.mass]

variable [FiniteDimensional ℂ H]

/-- `weight` is given by `∑ i, ‖I.stack y (stdOrthonormalBasis ℂ H i)‖^2`. -/
def weight (y : Y) :=
  ∑ i, ‖I.stack y (stdOrthonormalBasis ℂ H i)‖^2

theorem weight_integrable : Integrable I.weight ν := by
  refine integrable_finsetSum _ fun i _ => ?_
  simp_rw [← state_effect]
  exact (state _).integrable_comp I.integrable

theorem le_weight (v : Joint E H) (y : Y) :
    ‖send (I.stack y) v‖^2 ≤ I.weight y * ‖v‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((send (I.stack y)).le_of_opNorm_le
    (send_le _) v) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (Detector.opNorm_trace _ _) (sq_nonneg _)

theorem quadrature [IsProbabilityMeasure ν] {ι : Type*} [Finite ι]
    {q : Y → ι → ℝ} (hq : ∀ i, Integrable (fun y => q y i) ν) :
    ∃ (n : ℕ) (b : Fin n → Y) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧
      ∑ i, w i • effect (I.stack (b i)) = (1:Op H) ∧
      ∀ i, ∑ j, w j * q (b j) i = ∫ y, q y i ∂ν := by
  let _ := Fintype.ofFinite ι
  have : FiniteDimensional ℝ (Op H) := FiniteDimensional.trans ℝ ℂ _
  obtain ⟨n,b,w,hw,he,h⟩ := Block.Cubature.simultaneous I.integrable hq
  exact ⟨n,b,w,hw,he.trans I.total,h⟩


end Instrument
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
