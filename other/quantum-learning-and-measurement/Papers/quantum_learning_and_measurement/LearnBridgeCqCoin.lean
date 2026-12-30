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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqPost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Kernel of a binary test on a mixed classical and quantum output
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open ProbabilityTheory
namespace Test
variable (D : Test Ω I J) (P : State Ω I) {K : Y → State Ω I}

/-- `select` is given by `if b then D else D.other`. -/
def select (b : Bool) := if b then D else D.other

/-- `coin` is given by `ENNReal.ofReal (D.value P) • Measure.dirac true + ENNReal.ofReal
(D.other.value P) • Measure.dirac false`. -/
def coin := ENNReal.ofReal (D.value P) • Measure.dirac true +
  ENNReal.ofReal (D.other.value P) • Measure.dirac false

theorem coin_single (b : Bool) : D.coin P {b} = ENNReal.ofReal ((D.select b).value P) := by
  cases b <;> simp [coin,select]

theorem coin_real : (D.coin P).real {true} = D.value P := by
  rw [Measure.real,coin_single,ENNReal.toReal_ofReal (nonneg _ _)]
  rfl

theorem strong (h : State.Bundle ν K) : StronglyMeasurable (fun y => D.value (K y)) :=
  Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    (pairL (D.ask j)).continuous.comp_stronglyMeasurable (h.strong _ (D.split.measurable j))

theorem integrable (h : State.Bundle ν K) : Integrable (fun y => D.value (K y)) ν :=
  integrable_finsetSum _ fun j _ =>
    (pairL (D.ask j)).integrable_comp (h.integrable (D.split.measurable j))

theorem mix (h : State.Bundle ν K) : D.value h.mix = ∫ y, D.value (K y) ∂ν := by
  unfold value
  rw [integral_finsetSum _ (fun j _ =>
    (pairL (D.ask j)).integrable_comp (h.integrable (D.split.cell_measurable j)))]
  exact sum_congr rfl fun j _ =>
    ((pairL (D.ask j)).integral_comp_comm (h.integrable (D.split.cell_measurable j))).symm

/-- `kernel` has type `Kernel Y Bool` in kernel of a binary test on a mixed classical and quantum
output. -/
def kernel (h : State.Bundle ν K) : Kernel Y Bool where
  toFun y := D.coin (K y)
  measurable' := Measure.measurable_of_measurable_coe _ fun s _ => by
    simp only [coin,add_apply,smul_apply,smul_eq_mul]
    exact (((D.strong h).measurable.ennreal_ofReal).mul measurable_const).add
      (((D.other.strong h).measurable.ennreal_ofReal).mul measurable_const)

theorem kernel_apply (h : State.Bundle ν K) (y : Y) : D.kernel h y = D.coin (K y) := rfl

theorem coin_mix (h : State.Bundle ν K) : D.coin h.mix = D.kernel h ∘ₘ ν := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [coin_single,Feedback.comp_apply _ _ (measurableSet_singleton b),mix,
    ofReal_integral_eq_lintegral_ofReal ((D.select b).integrable h)
      (Eventually.of_forall fun y => (D.select b).nonneg (K y))]
  simp_rw [kernel_apply,coin_single]


end Test
end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
