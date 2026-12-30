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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedNormalize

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
variable [Fintype ι] {V : Matrix (a.space × R) α ℂ} {T : ι → Matrix γ (a.space × R) ℂ}
  {r₀ t₀ : ℕ}

/-- `connect` is given by `adapt a (unlabelled fun j => link V (T j))`. -/
def connect (a : Gate E) (V : Matrix (a.space × R) α ℂ)
    (T : ι → Matrix γ (a.space × R) ℂ) : Operation (Port a × α) γ :=
  adapt a (unlabelled fun j => link V (T j))

omit [FiniteDimensional ℝ E] in
omit [DecidableEq γ] in
theorem connect_valid (hv : Vᴴ * V = 1) (ht : ∑ j, (T j)ᴴ * T j = 1) :
    Preserves a (connect a V T) := by
  classical
  exact adapt_valid (unlabelled_normal (link_normal hv ht))

/-- `evolution` is given by `unlabelled fun j => T j * (channelTail (a.U x) * V)`. -/
def evolution (a : Gate E) (V : Matrix (a.space × R) α ℂ)
    (T : ι → Matrix γ (a.space × R) ℂ) (x : E) : Operation α γ :=
  unlabelled fun j => T j * (channelTail (a.U x) * V)

omit [FiniteDimensional ℝ E] [Fintype γ] [DecidableEq γ] in
omit [DecidableEq α] in
theorem connect_run (x : E) (Z : Mat α) :
    (connect a V T).push (Choi a x ⊗ₖ Z) = (evolution a V T x).push Z := by
  classical
  rw [connect,adapt_call]
  exact sum_congr rfl fun j _ => feed V (T j) _ Z

theorem Experiment.circuit (hr : r₀ ≤ t₀) (ht : t₀ < s₀.length)
    (hm : a ∈ (s₀.menu t₀).choices)
    (hv : Vᴴ * V = 1) (hq : ∑ j, (T j)ᴴ * T j = 1)
    (h : Experiment s₀ β (t₀ + 1) (fun x => (evolution a V T x).push (X x)) Y) :
    Experiment s₀ β r₀ X Y := by
  refine .step hr ht hm (connect_valid hv hq) ?_
  simp only [connect_run]
  exact h

end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
