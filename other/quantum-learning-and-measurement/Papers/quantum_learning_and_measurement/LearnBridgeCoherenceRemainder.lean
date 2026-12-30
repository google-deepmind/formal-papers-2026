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

public import Papers.quantum_learning_and_measurement.LearnBridgeAveragingFailure
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fourth-order control of the short-exposure coherence remainder
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

open Asymptotics NormedSpace

/-- `z` is given by `-2 * Complex.I * x`. -/
def z (x : ℝ) : ℂ := -2 * Complex.I * x

/-- `response` is given by `expect initial (exp (z x • A))`. -/
def response (A : Op Space) (x : ℝ) := expect initial (exp (z x • A))

/-- `cubicApprox` is given by `∑ i ∈ range 4, ((i.factorial:ℂ)⁻¹ * z x ^ i) * expect initial
(A^i)`. -/
def cubicApprox (A : Op Space) (x : ℝ) :=
  ∑ i ∈ range 4, ((i.factorial:ℂ)⁻¹ * z x ^ i) * expect initial (A^i)

theorem remainder (A : Op Space) :
    (fun x => response A x - cubicApprox A x) =O[𝓝 0] (fun x : ℝ => x^4) := by
  have ht : Tendsto (fun x => z x • A) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x => z x • A) := by unfold z; fun_prop
    simpa [z] using hc.tendsto 0
  have he := (exp_hasFPowerSeriesAt_zero (𝕂 := ℂ) (𝔸 := Op Space)).isBigO_sub_partialSum_pow 4
  have hb : (fun x => ‖z x • A‖) =O[𝓝 0] (fun x : ℝ => x) := by
    refine IsBigO.of_bound (2 * ‖A‖) (Eventually.of_forall fun x => ?_)
    simp only [z,norm_smul,norm_mul,norm_neg,Complex.norm_I,norm_norm,RCLike.norm_ofNat,norm_one,
      Complex.norm_real]
    exact le_of_eq (by ring)
  have h := (he.comp_tendsto ht).trans (hb.pow 4)
  have hm := ((expect initial).isBigO_comp _ _).trans h
  simpa only [Function.comp_apply,zero_add,map_sub,response,cubicApprox,
    FormalMultilinearSeries.partialSum,expSeries_apply_eq,smul_pow,map_sum,map_smul,
    smul_eq_mul,mul_assoc] using hm


end QuantumLearning.Control.Counterexample
end

end Papers.quantum_learning_and_measurement
