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

public import Papers.quantum_learning_and_measurement.OrderTrace
public import Papers.quantum_learning_and_measurement.OrderParallelLDL
public import Papers.quantum_learning_and_measurement.OrderFixedLDL
public import Papers.quantum_learning_and_measurement.OrderJointLDL

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Three attained information values from exact scores
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open Metrology

/-- `parallelJ` is given by `20073370441200006771/9498132544294400000`. -/
def parallelJ : ℚ := 20073370441200006771/9498132544294400000

theorem parallel_verified : Velocity parallelF parallelV parallelL parallelG :=
  ⟨parallel_pd, parallel_transport, parallel_derivative, parallel_skew, parallel_cost⟩

theorem parallel_trace : tr8 parallelF parallelG = parallelJ := by decide +kernel

theorem parallel_lower :
    ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC parallelF ∧
      oneFisher H phaseState phaseDerivative = (parallelJ : ℝ) ∧
      2113401/1000000 < oneFisher H phaseState phaseDerivative := by
  obtain ⟨H,h₁,h₂,h₃⟩ := scored parallel_verified parallelJ parallel_trace
  refine ⟨H,h₁,h₂,h₃,?_⟩
  rw [h₃]
  have hk : (2113401/1000000 : ℚ) < parallelJ := by decide +kernel
  have h := (Rat.cast_lt (K:=ℝ)).mpr hk
  push_cast at h
  exact h

/-- `fixedJ` is given by
`11399951026127982694922426053422738063/5234460607013328589809964856161280000`. -/
def fixedJ : ℚ := 11399951026127982694922426053422738063/5234460607013328589809964856161280000

theorem fixed_verified : Velocity fixedF fixedV fixedL fixedG :=
  ⟨fixed_pd, fixed_transport, fixed_derivative, fixed_skew, fixed_cost⟩

theorem fixed_trace : tr8 fixedF fixedG = fixedJ := by decide +kernel

theorem fixed_lower :
    ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC fixedF ∧
      oneFisher H phaseState phaseDerivative = (fixedJ : ℝ) ∧
      435573/200000 < oneFisher H phaseState phaseDerivative := by
  obtain ⟨H,h₁,h₂,h₃⟩ := scored fixed_verified fixedJ fixed_trace
  refine ⟨H,h₁,h₂,h₃,?_⟩
  rw [h₃]
  have hk : (435573/200000 : ℚ) < fixedJ := by decide +kernel
  have h := (Rat.cast_lt (K:=ℝ)).mpr hk
  push_cast at h
  exact h

/-- `jointJ` is given by
`115871567007206722628542958041602861459/52970822222884697142035389815455200000`. -/
def jointJ : ℚ := 115871567007206722628542958041602861459/52970822222884697142035389815455200000

theorem joint_verified : Velocity jointF jointV jointL jointG :=
  ⟨joint_pd, joint_transport, joint_derivative, joint_skew, joint_cost⟩

theorem joint_trace : tr8 jointF jointG = jointJ := by decide +kernel

theorem joint_lower :
    ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC jointF ∧
      oneFisher H phaseState phaseDerivative = (jointJ : ℝ) ∧
      109373/50000 < oneFisher H phaseState phaseDerivative := by
  obtain ⟨H,h₁,h₂,h₃⟩ := scored joint_verified jointJ joint_trace
  refine ⟨H,h₁,h₂,h₃,?_⟩
  rw [h₃]
  have hk : (109373/50000 : ℚ) < jointJ := by decide +kernel
  have h := (Rat.cast_lt (K:=ℝ)).mpr hk
  push_cast at h
  exact h

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
