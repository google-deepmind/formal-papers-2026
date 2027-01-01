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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

/-- `compared` is given by `∫ y, √((P.rnDeriv ν y).toReal) * √((Q.rnDeriv ν y).toReal) ∂ν`. -/
def compared (P Q ν : Measure Ω) :=
  ∫ y, √((P.rnDeriv ν y).toReal) * √((Q.rnDeriv ν y).toReal) ∂ν

/-- `fidelity` is given by `compared P Q (P + Q)`. -/
def fidelity (P Q : Measure Ω) := compared P Q (P + Q)

theorem dominated {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [SigmaFinite μ] (hp : P ≪ μ) (hq : Q ≪ μ) : fidelity P Q = compared P Q μ := by
  have h₀ := Measure.AbsolutelyContinuous.add_left_iff.mpr ⟨hp,hq⟩
  have h₁ := Measure.rnDeriv_mul_rnDeriv (κ:=μ)
    (show P ≪ P + Q from Measure.AbsolutelyContinuous.rfl.add_right _)
  have h₂ := Measure.rnDeriv_mul_rnDeriv (κ:=μ)
    (show Q ≪ P + Q from Measure.AbsolutelyContinuous.rfl.add_right' _)
  rw [fidelity,compared,compared,← integral_toReal_rnDeriv_mul h₀]
  apply integral_congr_ae
  filter_upwards [h₁,h₂] with y hy hz
  rw [← hy,← hz,Pi.mul_apply,Pi.mul_apply,ENNReal.toReal_mul,ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg,Real.sqrt_mul ENNReal.toReal_nonneg]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt ENNReal.toReal_nonneg,mul_comm]

theorem density_formula {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [SigmaFinite μ] {f g : Ω → ℝ} (hp : P ≪ μ) (hq : Q ≪ μ)
    (hf : (fun y => (P.rnDeriv μ y).toReal) =ᵐ[μ] f)
    (hg : (fun y => (Q.rnDeriv μ y).toReal) =ᵐ[μ] g) :
    fidelity P Q = ∫ y, √(f y) * √(g y) ∂μ := by
  rw [dominated hp hq,compared]
  apply integral_congr_ae
  filter_upwards [hf,hg] with y hy hz
  exact congrArg₂ (· * ·) (congrArg Real.sqrt hy) (congrArg Real.sqrt hz)

end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
