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

public import Papers.quantum_learning_and_measurement.LearnBridgeChoiDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realizing Choi observations by a measurable Kraus stack with a retained register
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
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe (Op)
open Setting Joint
open Readout Volterra
namespace Feedback

open Filter TopologicalSpace
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s : Set Y}
  {ι : Type} [Fintype ι] [CompleteSpace H]

namespace Choi

/-- Abbreviation for `Register ι (Register ι H)`. -/
abbrev Output (ι H : Type) := Register ι (Register ι H)

/-- `stackLinear` in realizing Choi observations by a measurable Kraus stack with a retained
register. -/
def stackLinear : Op (Register ι H) →ₗ[ℂ] (H →L[ℂ] Output ι H) where
  toFun := kraus
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    rfl
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    rfl

variable [FiniteDimensional ℂ H] [Nontrivial H]

namespace Process
variable (P : Process Y ι H)

/-- `stack` is given by `kraus (CFC.sqrt (P.density y))`. -/
def stack (y : Y) := kraus (CFC.sqrt (P.density y))

theorem stack_measurable : StronglyMeasurable P.stack :=
  (stackLinear (ι := ι) (H := H)).continuous_of_finiteDimensional.comp_stronglyMeasurable
    (sqrt_strong P.strong P.density_pos)

theorem stack_effect (y : Y) :
    effect (P.stack y) = sumBlocks (H := H) ι (P.density y) := by
  rw [stack,Choi.stack_effect,sqrt_effect (P.density_pos y)]

theorem stack_integrable : Integrable (fun y => effect (P.stack y)) P.reference := by
  simp_rw [P.stack_effect]
  exact (sumBlocks (H := H) ι).integrable_comp P.integrable

theorem stack_integral (hs : MeasurableSet s) :
    (∫ y in s, effect (P.stack y) ∂P.reference) = sumBlocks (H := H) ι (P.op s) := by
  simp_rw [P.stack_effect]
  rw [(sumBlocks (H := H) ι).integral_comp_comm P.integrable.integrableOn,
    P.density_integral hs]

/-- `instrument` in realizing Choi observations by a measurable Kraus stack with a retained
register. -/
def instrument : Instrument P.reference H (Output ι H) where
  stack := P.stack
  integrable := P.stack_integrable
  total := by
    simpa only [setIntegral_univ,P.total] using P.stack_integral MeasurableSet.univ

theorem trace_ae :
    ∀ᵐ y ∂P.reference, P.instrument.weight y = (Module.finrank ℂ H : ℝ) := by
  filter_upwards [P.density_trace] with y hy
  change (∑ i, ‖P.stack y (stdOrthonormalBasis ℂ H i)‖^2) = _
  rw [← trace_effect,P.stack_effect]
  exact hy

theorem norm_ae : ∀ᵐ y ∂P.reference, ‖P.stack y‖ ≤ Real.sqrt (Module.finrank ℂ H) := by
  filter_upwards [P.trace_ae] with y hy
  refine (Real.le_sqrt (norm_nonneg (P.stack y)) (dimension (H := H)).le).mpr ?_
  exact (Detector.opNorm_trace (stdOrthonormalBasis ℂ H) (P.stack y)).trans_eq hy


end Process
end Choi
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
