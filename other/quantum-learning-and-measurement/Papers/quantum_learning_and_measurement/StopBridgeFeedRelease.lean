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

public import Papers.quantum_learning_and_measurement.StopBridgeFeedTags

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
namespace Feed
open QuantumLearning.StopBridge.MeasurablePolicy.Packet (view on off decode instrument)
variable [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
/-- `tagged` is given by `∑ j, (view A j)ᴴ * Z j * view A j`. -/
def tagged (Z : ∀ j, Mat (A j)) : Mat (Σ j, A j) :=
  ∑ j, (view A j)ᴴ * Z j * view A j

theorem tagged_component (Z : ∀ j, Mat (A j)) (i : ι) :
    view A i * tagged Z * (view A i)ᴴ = Z i := by
  rw [tagged,Matrix.mul_sum,Matrix.sum_mul,Fintype.sum_eq_single i]
  · simp only [← Matrix.mul_assoc,on,Matrix.one_mul]
    rw [Matrix.mul_assoc,on,Matrix.mul_one]
  · intro j h
    simp only [← Matrix.mul_assoc,off h.symm,Matrix.zero_mul]

theorem tagged_read (X : Mat α) (Z : ∀ j, Mat (A j)) (i : ι) :
    (decode α A i).push (X ⊗ₖ tagged Z) = X ⊗ₖ Z i := by
  change (∑ _ : Unit, ((1 : Mat α) ⊗ₖ view A i) * (X ⊗ₖ tagged Z) *
    ((1 : Mat α) ⊗ₖ view A i)ᴴ) = _
  rw [Fintype.sum_unique,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,tagged_component]

omit [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem release {R : Family Ω E} (h : Closed R)
    {Q : ι → Ω → E → ℝ} {Z : ∀ j, E → Mat (A j)}
    (hq : ∀ i, R (fun x => X x ⊗ₖ Z i x) (Q i)) :
    R (fun x => X x ⊗ₖ tagged (fun i => Z i x)) (marginal Q) := by
  refine h MeasurablePolicy.Packet.instrument fun i => ?_
  simp only [Function.comp_def,tagged_read]
  exact hq i

end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
