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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectTangent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp Pinsker inequality for measurable decisions including singular records
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct

open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open scoped Classical in
theorem local_cost (h : klDiv μ ν ≠ ∞) (S : Set Ω) (r : ℝ) :
    (r-r^2/6)*μ.real S - (r+r^2/3)*ν.real S ≤
      ∫ x in S, klFun (μ.rnDeriv ν x).toReal ∂ν := by
  obtain ⟨h₁,h₂⟩ := klDiv_ne_top_iff.mp h
  have hi := (integrable_klFun_rnDeriv_iff h₁).mpr h₂
  have hf : Integrable (fun x => (μ.rnDeriv ν x).toReal) (ν.restrict S) :=
    Measure.integrable_toReal_rnDeriv.integrableOn
  have hk := hf.const_mul (r-r^2/6)
  have hq := integrable_const (μ := ν.restrict S) (r+r^2/3)
  have he := integral_mono (hk.sub hq) hi.integrableOn
    (fun _ => minorant ENNReal.toReal_nonneg r)
  simp only [Pi.sub_apply,integral_sub hk hq,integral_const_mul,Measure.setIntegral_toReal_rnDeriv
      h₁,
    setIntegral_const,smul_eq_mul] at he
  rw [mul_comm (r+r^2/3)]
  exact he

open scoped Classical in
theorem pinsker {S : Set Ω} (hS : MeasurableSet S) :
    ENNReal.ofReal (2 * (μ.real S - ν.real S)^2) ≤ klDiv μ ν := by
  by_cases h : klDiv μ ν = ∞
  · rw [h]
    exact le_top
  obtain ⟨h₁,h₂⟩ := klDiv_ne_top_iff.mp h
  have hi := (integrable_klFun_rnDeriv_iff h₁).mpr h₂
  let r := 2 * (μ.real S - ν.real S)
  have he := add_le_add (local_cost h S r) (local_cost h Sᶜ (-r))
  rw [integral_add_compl hS hi,measureReal_compl hS,measureReal_compl hS,
    probReal_univ,probReal_univ] at he
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal h)
  rw [toReal_klDiv_eq_integral_klFun h₁]
  refine le_trans (le_of_eq ?_) he
  dsimp [r]
  ring


end Direct
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
