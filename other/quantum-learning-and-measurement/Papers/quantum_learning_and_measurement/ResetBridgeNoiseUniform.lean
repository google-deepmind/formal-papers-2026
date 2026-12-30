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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Homogeneous panels in the general guarded phase model
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


/-- `uniform` is given by `fun _ => v`. -/
def uniform (m : ℕ) (v : ℝ) : Fin m → ℝ := fun _ => v


theorem uniform_velocity (v : ℝ) (m : ℕ) :
    velocities (uniform m v) (uniform m 1) = fun _ => phaseDerivative v := by
  funext i
  simp [velocities,uniform]

theorem uniform_tangent (v : ℝ) (m : ℕ) :
    Stream.tangent (GuardedPhase.nominal (uniform m v)) (velocities (uniform m v) (uniform m 1)) =
      tangent m (channel v) (phaseDerivative v) := by
  rw [uniform_velocity]
  rfl

theorem uniform_joint (m : ℕ) (v : ℝ) : uniformJ m v = J m v := by
  change Stream.jAll (phaseSpaces (Fin m)) (GuardedPhase.nominal (uniform m v))
    (velocities (uniform m v) (uniform m 1)) = _
  rw [uniform_velocity]
  rfl

theorem uniform_coherence (Z : Mat Wire) (m : ℕ) (v : ℝ) :
    coherence (uniform m v) (fun _ => Z) = (channel v * Z).trace ^ m := by
  simp [coherence,multiplier,uniform]

theorem uniform_slope (Z : Mat Wire) (m : ℕ) (v : ℝ) :
    slope (uniform m v) (uniform m 1) (fun _ => Z) =
      (m:ℂ) * (channel v * Z).trace ^ (m-1) * (phaseDerivative v * Z).trace := by
  rw [slope,uniform_velocity]
  simp [productSlope,multiplier,uniform,Finset.card_erase_of_mem,Finset.mem_univ,
    mul_assoc]

theorem Visible.joint_bit (hv : Visible v) (m : ℕ) {Z : Mat Wire}
    (hz : cross channelSpace Z) (h0 : ((channel v * Z).trace ^ m).im = 0) :
    ∃ H K : Mat (Fin m → Wire), joint channelSpace H K ∧
      fisher (Stream.bitEffects H K) (channel v) (phaseDerivative v) =
        ((m:ℂ) * (channel v * Z).trace ^ (m-1) * (phaseDerivative v * Z).trace).im^2 := by
  have he : (Stream.tensor (GuardedPhase.nominal (uniform m v)) *
      Stream.tensor (fun _ : Fin m => Z)).trace.im = 0 := by
    rw [← coherence_trace,uniform_coherence,h0]
  have hx (i : Fin m) : proc (phaseSpaces (Fin m) i) (GuardedPhase.nominal (uniform m v) i) :=
    hv.nominal
  have hd (i : Fin m) : (velocities (uniform m v) (uniform m 1) i).IsHermitian := by
    rw [uniform_velocity]
    exact phase_hermitian _
  obtain ⟨H,K,hj,_,_,_,_,hi⟩ := Stream.imaginary_bit hx hd
    (fun _ _ h => phase_total _ _ h) (fun _ => hz) he
  rw [← uniform_slope, slope_trace]
  rw [uniform_velocity] at hi ⊢
  exact ⟨H,K,hj,hi⟩

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
