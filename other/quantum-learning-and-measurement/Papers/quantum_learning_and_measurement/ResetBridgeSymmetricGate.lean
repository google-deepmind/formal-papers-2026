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

public import Papers.quantum_learning_and_measurement.ResetBridgeSeparation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two diagonal phase alternatives on a qubit
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gate

/-- `phase` is given by `diagonal fun i => if i then point γ s else 1`. -/
def phase (γ : Angle) (s : Bool) : Mat Bool :=
  diagonal fun i => if i then point γ s else 1

lemma phase_unit (γ : Angle) (s : Bool) : (phase γ s)ᴴ * phase γ s = 1 := by
  ext i j
  cases i <;> cases j
  · simp [phase, Matrix.mul_apply]
  · simp [phase, Matrix.mul_apply]
  · simp [phase, Matrix.mul_apply]
  · simpa [phase, Matrix.mul_apply] using (point_unit γ s)

/-- `signed` is given by `⟨phase γ false,phase γ true,phase_unit _ _,phase_unit _ _⟩`. -/
def signed (γ : Angle) : Gate Bool :=
  ⟨phase γ false,phase γ true,phase_unit _ _,phase_unit _ _⟩

theorem signed_minus (γ : Angle) :
    (signed γ).minus = diagonal (fun i => if i then Complex.exp (-(γ.θ:ℂ)*Complex.I) else 1) := by
  simp [signed,phase,point_exp]

theorem signed_plus (γ : Angle) :
    (signed γ).plus = diagonal (fun i => if i then Complex.exp ((γ.θ:ℂ)*Complex.I) else 1) := by
  simp [signed,phase,point_exp]

theorem relative_phase (γ : Angle) :
    (signed γ).minusᴴ * (signed γ).plus = point γ true • shift γ := by
  have h : star (point γ false) = point γ true := by
    apply Complex.ext <;> simp [point]
  have hu : point γ true*point γ false = 1 := by rw [← h,point_unit]
  ext i j
  cases i <;> cases j <;> simp [signed,phase,shift,Matrix.mul_apply,h,hu]

theorem signed_moduli (γ : Angle) : (signed γ).moduli = (qubitPhase γ).moduli := by
  have hu : ‖point γ true‖ = 1 := by rw [point_exp,Complex.norm_exp]; simp
  have h (ρ : Mat Bool) :
      ‖(ρ * (signed γ).minusᴴ * (signed γ).plus).trace‖ =
      ‖(ρ * (qubitPhase γ).minusᴴ * (qubitPhase γ).plus).trace‖ := by
    rw [Matrix.mul_assoc,relative_phase,Matrix.mul_smul,trace_smul,norm_smul,hu,one_mul]
    simp [qubitPhase]
  simp only [moduli,h]

theorem signed_angle (γ : Angle) : (signed γ).angle = γ := by
  have he : (signed γ).angle.θ = (qubitPhase γ).angle.θ :=
    congrArg (fun S : Set ℝ => Real.arccos (sInf S)) (signed_moduli γ)
  rw [phase_angle] at he
  exact Angle.mk.injEq _ _ _ _ _ _ |>.mpr he

end Gate
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
