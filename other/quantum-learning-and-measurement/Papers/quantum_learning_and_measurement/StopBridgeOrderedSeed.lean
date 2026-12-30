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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedEnd

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
namespace Menu
open WordFamily Exclusive
variable [FiniteDimensional ℝ E] {m : Menu E} {s₀ : Segment E} {σ : I → Segment E}
variable {i : I}
namespace Ordered
open Phase.MemorySchedule.Capacity
variable {γ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β] {a : Gate E} {k₀ : ℕ}
namespace Packet
/-- `columns` is given by `⟨α,inferInstance,fun j => Matrix.of fun i _ => V i j⟩`. -/
def columns (V : Mat α) : Operation Unit α :=
  ⟨α,inferInstance,fun j => Matrix.of fun i _ => V i j⟩

omit [DecidableEq α] in
theorem columns_one (V : Mat α) : (columns V).push 1 = V * Vᴴ := by
  ext i j
  simp [columns,Operation.push,Matrix.mul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply]
  rfl

/-- `pairUnit` in the companion construction. -/
def pairUnit (A : Type) : A ≃ A × Unit where
  toFun z := (z,())
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := rfl

/-- `seed` is given by `(accompany R (columns V)).reindex (pairUnit R)`. -/
def seed (R : Type) [DecidableEq R] (V : Mat α) : Operation R (R × α) :=
  (accompany R (columns V)).reindex (pairUnit R)

omit [DecidableEq α] in
theorem seed_push (V : Mat α) (X : Mat γ) :
    (seed γ V).push X = X ⊗ₖ (V * Vᴴ) := by
  rw [seed,Operation.reindex_action,← columns_one,← accompany_apply]
  apply congrArg (accompany γ (columns V)).push
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [Matrix.kroneckerMap_apply,pairUnit]

end Packet
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
