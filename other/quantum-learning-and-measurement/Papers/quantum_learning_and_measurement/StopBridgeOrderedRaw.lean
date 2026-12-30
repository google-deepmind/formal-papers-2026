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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedGate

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
open Phase.UnitaryMemory
open QuantumLearning.CombFactor (traceOut foldSub traceOut_smul traceOut_one)
variable {δ R : Type} [Fintype δ] [DecidableEq δ] [Fintype R] [DecidableEq R]
omit [FiniteDimensional ℝ E] in
theorem ordinary (a : Gate E) (x : E) (Z : Mat (a.space × R)) :
    (evolution a (1 : Mat (a.space × R)) (fun _ : Unit => (1 : Mat (a.space × R))) x).push Z =
      (a.U x ⊗ₖ (1 : Mat R)) * Z * (a.U x ⊗ₖ (1 : Mat R))ᴴ := by
  simp only [evolution,unlabelled,Operation.push,Matrix.one_mul,
    Matrix.mul_one]
  change (∑ _ : Unit, (a.U x ⊗ₖ (1 : Mat R)) * Z * (a.U x ⊗ₖ (1 : Mat R))ᴴ) = _
  exact Fintype.sum_unique _

theorem Experiment.call {r₀ t₀ : ℕ} {X : E → Mat (a.space × R)}
    (hr : r₀ ≤ t₀) (ht : t₀ < s₀.length)
    (hm : a ∈ (s₀.menu t₀).choices)
    (h : Experiment s₀ β (t₀ + 1)
      (fun x => (a.U x ⊗ₖ (1 : Mat R)) * X x * (a.U x ⊗ₖ (1 : Mat R))ᴴ) Y) :
    Experiment s₀ β r₀ X Y := by
  refine Experiment.circuit (V:=1) (T:=fun _ : Unit => (1 : Mat (a.space × R)))
    hr ht hm (by simp) (by simp) ?_
  simp only [ordinary]
  exact h

theorem Experiment.stop (Y : E → Mat β) : Experiment s₀ β k₀ Y Y := by
  have he : (Operation.single (1 : Mat β)).push = id := by
    funext Z
    simp [Operation.single_action]
  have h : Experiment s₀ β k₀ Y ((Operation.single (1 : Mat β)).push ∘ Y) :=
    .finish Y (fun Z => by rw [he]; rfl)
  rw [he,Function.id_comp] at h
  exact h

end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
