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

public import Papers.quantum_learning_and_measurement.ReceiverSkyGridDistance
public import Papers.quantum_learning_and_measurement.ReceiverSkySlotError

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attainable uniform cancellation thresholds for the five and fifteen sample tests
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- Pointwise errors in the five complex target samples only.
The nuisance shapes are fixed. -/
theorem five_error_threshold (i j : Fin 12) (hn : i ≠ j) (r : ℝ) :
    canErase (coefficient (nominal j)) (nominal i) r ↔
      ‖detPair (nominal i) (nominal j)‖ / budget (coefficient (nominal j)) ≤ r := by
  have he : probe (coefficient (nominal j)) (nominal i) =
      detPair (nominal i) (nominal j) := (expanded_det _ _).symm
  have h : probe (coefficient (nominal j)) (nominal i) ≠ 0 := he.symm ▸ independent_pair i j hn
  rw [exact_uniform_error _ _ (nonzero_budget h),he]

theorem grid_critical (i : Fin 12) :
    probe (gridWeight i) (encoded (gridCentres i)) = coord pivot := by
  have hp := reads_target i _ (allFilters i) i
  rw [ite_eq_left rfl] at hp
  exact hp

theorem grid_error_threshold (i : Fin 12) (r : ℝ) :
    canErase (gridWeight i) (encoded (gridCentres i)) r ↔
      ‖coord pivot‖ / budget (gridWeight i) ≤ r := by
  have h : probe (gridWeight i) (encoded (gridCentres i)) ≠ 0 := by
    rw [grid_critical]; exact pivot_ne
  rw [exact_uniform_error _ _ (nonzero_budget h),grid_critical]

/-- `gridField` is given by `fun j => encoded (gridCentres t) j / 10^120`. -/
def gridField (t : Fin 12) : Trace15 :=
  fun j => encoded (gridCentres t) j / 10^120

theorem field_error_threshold (t : Fin 12) (r : ℝ) :
    canErase (gridWeight t) (gridField t) r ↔
      (‖coord pivot‖ / (10:ℝ)^120) / budget (gridWeight t) ≤ r := by
  have h : probe (gridWeight t) (encoded (gridCentres t)) ≠ 0 := by
    rw [grid_critical]; exact pivot_ne
  have he : probe (gridWeight t) (gridField t) =
      probe (gridWeight t) (encoded (gridCentres t)) / 10^120 := by
    simp only [probe,gridField,Finset.sum_div,mul_div_assoc]
  rw [exact_uniform_error _ _ (nonzero_budget h),he,grid_critical,norm_div,norm_pow]
  norm_num

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
