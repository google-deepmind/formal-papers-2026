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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedIndices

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
/-- `prefixRows` in the companion construction. -/
def prefixRows {ι : Type} (n : Option ι → Type) (s : Finset ι) (A : Type) :
    (Row (fun i => n (some i)) s × (n none × A)) ≃
      (Row n (insertNone s) × A) :=
  let e := prefixIndices s
  let m := fun j : ↥(insertNone s) => n j
  (enter (fun i => m (e i)) A).trans (onIndices m e A)

omit [Fintype α] [DecidableEq α] in
theorem prefix_apply (s : Finset ι) {n : Option ι → Type} (K : ∀ j, Mat (n j))
    (Z : Mat α) :
    ((Stream.tensor (onWord (insertNone s) K)) ⊗ₖ Z).submatrix
      (prefixRows n s α) (prefixRows n s α) =
        Stream.tensor (onWord s (fun i => K (some i))) ⊗ₖ (K none ⊗ₖ Z) := by
  let e := prefixIndices s
  let m := fun i => n (e i)
  let f := enter m α
  have h := indices_apply e (onWord (insertNone s) K) Z
  exact (congrArg (fun H => Matrix.submatrix H f f) h).trans
    (enter_apply (n:=m) (fun i => K (e i)) Z)

/-- `mapRows` is given by `onIndices (fun j : ↥(s.map e) => n j) (s.equivMap e) A`. -/
def mapRows {ι J : Type} (n : J → Type) (s : Finset ι) (e : ι ↪ J) (A : Type) :
    (Row (fun i => n (e i)) s × A) ≃ (Row n (s.map e) × A) :=
  onIndices (fun j : ↥(s.map e) => n j) (s.equivMap e) A

omit [Fintype α] [DecidableEq α] in
theorem map_apply (s : Finset ι) (e : ι ↪ J) {n : J → Type} (K : ∀ j, Mat (n j))
    (Z : Mat α) :
    (Stream.tensor (onWord (s.map e) K) ⊗ₖ Z).submatrix
      (mapRows n s e α) (mapRows n s e α) =
        Stream.tensor (onWord s (fun i => K (e i))) ⊗ₖ Z :=
  indices_apply (s.equivMap e) (onWord (s.map e) K) Z

end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
