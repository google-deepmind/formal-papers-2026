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

public import Papers.quantum_learning_and_measurement.ResetBridgeFringeProduct
public import Papers.quantum_learning_and_measurement.GuardedPhaseLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The per-factor bound for any final readout
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {z u : ι → ℂ} {L : ι → ℝ}


variable {v : ℝ} {Z : ι → Mat Wire} {Ω : Type} [Fintype Ω] {E : Ω → Mat Q}

theorem each (hv : Valid v) (hZ : ∀ i, cross channelSpace (Z i))
    (he : ∀ y, (E y).PosSemidef) (ht : ∑ y, E y = 1) :
    √(protectedInfo (fun _ => v) (fun _ => 1) Z E) ≤
      v/√(1-v^2) * ∑ i, min (√(1-v^2)) (√(1-‖multiplier v (Z i)‖^2)) *
        ∏ j ∈ univ.erase i, ‖multiplier v (Z j)‖ := by
  have hc (i : ι) : Controls (multiplier v (Z i)) (velocity v (Z i)) (localRate v (Z i)) :=
    controls_of_value (multiplier_le hv (hZ i)) (frozen hv (hZ i)) (local_bound hv (hZ i))
  have h := readout (fun i => multiplier_le hv (hZ i))
    (fun i => rate_nonneg hv (Z i)) hc he ht
  simpa only [protectedInfo,coherence,slope,velocities,one_smul,velocity,total,localRate,
    Finset.mul_sum,mul_assoc] using h

theorem unit_product (hv : Valid v) (hZ : ∀ i, cross channelSpace (Z i))
    (hz : ∀ i, ‖multiplier v (Z i)‖ = 1) (E : Ω → Mat Q) :
    protectedInfo (fun _ => v) (fun _ => 1) Z E = 0 := by
  have hu (i : ι) : (phaseDerivative v * Z i).trace = 0 := frozen hv (hZ i) (hz i)
  simp only [protectedInfo,slope,velocities,one_smul,productSlope,hu,mul_zero,
    Finset.sum_const_zero,zero_measurement]

end QuantumLearning.GuardedPhase.Fringe

end

end Papers.quantum_learning_and_measurement
