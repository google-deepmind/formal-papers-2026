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

public import Papers.quantum_learning_and_measurement.StopBridgeRealQubit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

variable {B : Multiset ℕ} {flex : Bool}
  {α : Type} [Fintype α] [DecidableEq α] {X : ℝ → Mat α}

open Qubit
namespace Rotation
variable {r s u z : ℝ}


open CombFactor
open scoped InnerProductSpace

/-- `leg` in the companion construction. -/
def leg (b : Bool) : Repeat.gate.Probe :=
  ⟨basisKet (A := Fin 2) (if b then 1 else 0), basisKet_norm _⟩

/-- `factor` is given by `if b then 1 else Complex.exp ((-θ : ℝ) * Complex.I)`. -/
def factor (θ : ℝ) (b : Bool) : ℂ := if b then 1 else Complex.exp ((-θ : ℝ) * Complex.I)

theorem evolve (θ : ℝ) (b : Bool) :
    act (Repeat.gate.U θ) (leg b).val = factor θ b • (leg b).val := by
  let e := ContinuousLinearMap.id ℝ ℝ
  change act (PhaseGate.evolution e θ) (basisKet (A := Fin 2) (if b then 1 else 0)) =
    factor θ b • basisKet (A := Fin 2) (if b then 1 else 0)
  have ha : PhaseGate.angle e θ = ((-θ : ℝ) : ℂ) * Complex.I := by
    change -Complex.I * ↑θ = _
    rw [Complex.ofReal_neg]; ring
  ext i
  cases b <;> fin_cases i <;>
    simp [act,PhaseGate.evolution,ha,PhaseGate.proj,Matrix.mulVec,dotProduct,
      basisKet_apply,Matrix.single_apply,factor]

theorem rotated_arm (θ : ℝ) (b : Bool) :
    Repeat.gate.arm (leg b) (Repeat.gate.U θ) = factor θ b • Repeat.gate.reference := by
  have hh := Repeat.gate.arm_zero (leg b)
  rw [Gate.arm,gate_origin] at hh
  have he : act (1 : Mat Repeat.gate.space) (leg b).val = (leg b).val := by
    simp [act]
  rw [he] at hh
  rw [Gate.arm,evolve,← hh]
  ext i
  simp [act,Matrix.mulVec_smul]

theorem coefficient (θ : ℝ) (i j : Bool) :
    Repeat.gate.coefficient (leg i) (leg j) θ = conj (factor θ j) * factor θ i := by
  rw [Gate.coefficient,rotated_arm,rotated_arm,inner_smul_left,inner_smul_right,
    inner_self_eq_norm_sq_to_K,Repeat.gate.reference_norm]
  simp

theorem factor_unit (θ : ℝ) (b : Bool) : conj (factor θ b) * factor θ b = 1 := by
  rw [Complex.conj_mul']
  have hh : ‖factor θ b‖ = 1 := by
    cases b
    · exact Complex.norm_exp_ofReal_mul_I (-θ)
    simp [factor]
  rw [hh,Complex.ofReal_one,one_pow]

theorem half_factor (θ : ℝ) : factor θ false =
    ((Real.cos (θ/2) : ℂ) - Complex.I * (Real.sin (θ/2) : ℂ)) ^ 2 := by
  have ht : ((-θ : ℝ) : ℂ) * Complex.I =
      ((-(θ/2) : ℝ) : ℂ) * Complex.I + ((-(θ/2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [factor,ite_eq_right (by decide : ¬ (false = true)),ht,Complex.exp_add,← sq,
    Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,
    Real.sin_neg,Complex.ofReal_neg]
  ring

end Rotation
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
