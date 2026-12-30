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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotDilation
public import Papers.quantum_learning_and_measurement.StopBridgeSharp
public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredProfile

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
/-- Abbreviation for `(D × D) × A`. -/
abbrev Entry (D A : Type) := (D × D) × A

/-- Abbreviation for `Σ i, (C i).aux`. -/
abbrev Labels (C : ι → Operation (Entry D A) B) := Σ i, (C i).aux

/-- `wires` is given by `Matrix.of fun u j => (C z.1).op z.2 u.1 (j,u.2)`. -/
def wires (C : ι → Operation (Entry D A) B) (z : Labels C) :
    Matrix (B × A) (D × D) ℂ :=
  Matrix.of fun u j => (C z.1).op z.2 u.1 (j,u.2)

/-- `effect` is given by `∑ i, (C i).pull 1`. -/
def effect (C : ι → Operation (Entry D A) B) :=
  ∑ i, (C i).pull 1

/-- `Admissible` is given by `∀ K : Mat (D × D), Channel K → ∀ X : Mat A, (H * (K ⊗ₖ X)).trace =
X.trace`. -/
def Admissible (H : Mat (Entry D A)) :=
  ∀ K : Mat (D × D), Channel K → ∀ X : Mat A, (H * (K ⊗ₖ X)).trace = X.trace

/-- `Normalized` is given by `Admissible (effect C)`. -/
def Normalized (C : ι → Operation (Entry D A) B) := Admissible (effect C)

variable (C : ι → Operation (Entry D A) B)

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] in
theorem effect_entry (i j : D × D) (a b : A) :
    effect C (i,a) (j,b) =
      ((Slot.packed (wires C))ᴴ * Slot.packed (wires C))
        (channelFiber i a) (channelFiber j b) := by
  simp only [effect,Operation.pull,Matrix.mul_one,Matrix.sum_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Slot.packed,Matrix.of_apply,
    Fintype.sum_prod_type,wires,channelFiber]
  rw [sum_comm (f:=fun x : B => _)]
  simp only [Labels,Fintype.sum_sigma]

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
