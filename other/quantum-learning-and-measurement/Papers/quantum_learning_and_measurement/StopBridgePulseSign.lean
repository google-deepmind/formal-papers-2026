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

public import Papers.quantum_learning_and_measurement.StopBridgeCircleRisk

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


/-- Abbreviation for `Packet G (fun _ => Bool)`. -/
abbrev Pulse (G : Grid n) := Packet G (fun _ => Bool)

namespace Pulse

variable (p : Pulse G)

/-- `signal` is given by `rp (Qubit.sign b) (p.out i θ)`. -/
def signal (i : Fin n) (b : Bool) (θ : ℝ) := rp (Qubit.sign b) (p.out i θ)

theorem positive (i : Fin n) (θ : ℝ) : (p.out i θ).PosSemidef := by
  simpa only [Packet.path,add_zero] using (p.regular θ i).psd 0

theorem nonneg (i : Fin n) (b : Bool) (θ : ℝ) : 0 ≤ signal p i b θ :=
  rp_nonneg (Qubit.sign_povm.positive b) (positive p i θ)

theorem sum (i : Fin n) (θ : ℝ) : ∑ b, signal p i b θ = (p.out i θ).trace.re :=
  Qubit.sign_povm.read_total (p.out i) θ

theorem total (θ : ℝ) : ∑ i, ∑ b, signal p i b θ = 1 := by
  simp only [sum]
  simpa only [mass,Packet.path,add_zero] using Packet.total p θ 0

end Pulse

/-- `meter` is given by `Operation.single ((1 : Mat α) ⊗ₖ Qubit.sign b)`. -/
def meter (α : Type) [DecidableEq α] (b : Bool) : Operation (α × Bool) (α × Bool) :=
  Operation.single ((1 : Mat α) ⊗ₖ Qubit.sign b)

theorem meter_effect (b : Bool) :
    (meter α b).pull 1 = (1 : Mat α) ⊗ₖ Qubit.sign b := by
  dsimp only [Operation.pull,meter,Operation.single]
  rw [Fintype.sum_unique (ι := Unit)]
  simp [conjTranspose_kronecker,Qubit.sign_herm,
    ← mul_kronecker_mul,Qubit.sign_sq]

theorem meter_complete (α : Type) [Fintype α] [DecidableEq α] :
    Complete (A := fun _ => α × Bool) (meter α) := by
  have ht := Qubit.sign_povm.total
  rw [Fintype.sum_bool] at ht
  rw [Complete,Fintype.sum_bool,meter_effect,meter_effect,← kronecker_add,ht,one_kronecker_one]

theorem meter_read (X : Mat α) {Y : Mat Bool} (hy : Y.PosSemidef) (b : Bool) :
    ((meter α b).push (X ⊗ₖ Y)).trace.re = X.trace.re * rp (Qubit.sign b) Y := by
  have he := Complex.nonneg_iff.mp (hy.mul_mul_conjTranspose_same (Qubit.sign b)).trace_nonneg
  rw [meter,Operation.single_action,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,one_mul,mul_one,trace_kronecker,Complex.mul_re,← he.2,mul_zero,sub_zero,
    trace_mul_cycle,Qubit.sign_herm,Qubit.sign_sq]
  rfl

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
