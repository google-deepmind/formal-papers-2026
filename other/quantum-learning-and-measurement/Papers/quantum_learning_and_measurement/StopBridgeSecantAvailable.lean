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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantSingle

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

variable {T V : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : T → ℝ → V}
variable [Nonempty α] {s : Settings E α T}
theorem finite (h : m.choices.Finite) (v : E) : Regular m v := by
  classical
  let _ := h.fintype
  choose K hk hu using fun a : m.choices => gate a.val v
  obtain ⟨k,hk'⟩ := (Set.finite_range K).bddAbove
  refine ⟨max 1 k,le_max_left _ _,?_⟩
  intro δ hd hd'
  filter_upwards [eventually_all.mpr (fun a => hu a δ hd hd')] with p hp
  intro a ha
  exact (hp ⟨a,ha⟩).widen hd.le
    ((hk' (Set.mem_range_self _)).trans (le_max_right _ _))

theorem union {m₁ m₂ : Menu E} (h₁ : Regular m₁ v) (h₂ : Regular m₂ v) :
    Regular (m₁.union m₂) v := by
  obtain ⟨k,hk,hu⟩ := h₁
  obtain ⟨l,hl,hv⟩ := h₂
  refine ⟨max k l,hk.trans (le_max_left _ _),?_⟩
  intro δ hd hd'
  filter_upwards [hu δ hd hd',hv δ hd hd'] with p h₁ h₂
  rintro a (ha|ha)
  · exact (h₁ a ha).widen hd.le (le_max_left _ _)
  exact (h₂ a ha).widen hd.le (le_max_right _ _)

/-- Arbitrary finite menus and finite unions of compact families.
Different families may use different register sizes. -/
inductive Available (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Menu E → Prop
  | fixed (m : Menu E) (h : m.choices.Finite) : Available E m
  | continuous {T α : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
      [Fintype α] [DecidableEq α] [Nonempty α]
      (s : Settings E α T) (h : JointlySmooth s) : Available E s.menu
  | either {m₁ m₂ : Menu E} (h₁ : Available E m₁) (h₂ : Available E m₂) :
      Available E (m₁.union m₂)

theorem Available.regular (h : Available E m) (v : E) : Regular m v := by
  induction h with
  | fixed _ h => exact finite h v
  | continuous _ h => exact h.regular v
  | either _ _ ih₁ ih₂ => exact union ih₁ ih₂

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
