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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantInformation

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
/-- Abbreviation for `Schedules.Settings.choi a`. -/
abbrev Choi (a : Gate E) := Schedules.Settings.choi a
/-- `Holds` is given by `∀ a ∈ m.choices, Contact 1 (Choi a ∘ sample v t u) t u δ k`. -/
def Holds (m : Menu E) (v : E) (t u δ k : ℝ) :=
  ∀ a ∈ m.choices, Contact 1 (Choi a ∘ sample v t u) t u δ k

/-- `Regular` is given by `∃ k : ℝ, 1 ≤ k ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ p in pair, Holds m v p.1
p.2 δ k`. -/
def Regular (m : Menu E) (v : E) :=
  ∃ k : ℝ, 1 ≤ k ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ᶠ p in pair, Holds m v p.1 p.2 δ k

/-- `Covers` is given by `∀ j < s.length, Holds (s.menu j) v t u δ k`. -/
def Covers (s : Segment E) (v : E) (t u δ k : ℝ) :=
  ∀ j < s.length, Holds (s.menu j) v t u δ k

theorem combine (h : ∀ j < s₀.length, Regular (s₀.menu j) v) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ᶠ p in pair, Covers s₀ v p.1 p.2 δ k := by
  choose K hk hu using fun j : Fin s₀.length => h j j.prop
  obtain ⟨k,hk'⟩ := (Set.finite_range K).bddAbove
  refine ⟨max 1 k,le_max_left _ _,?_⟩
  intro δ hd hd'
  filter_upwards [eventually_all.mpr (fun j => hu j δ hd hd')] with p hp
  intro j hj a ha
  exact (hp ⟨j,hj⟩ a ha).widen hd.le
    ((hk' (Set.mem_range_self _)).trans (le_max_right _ _))

variable {a : ι → Gate E} {T : Finset ι}

theorem branch (h : Covers s₀ v t u δ k) (hd : Close t u δ) (hk : 1 ≤ k)
    (ht : T.card ≤ s₀.length)
    (ha : ∀ j ∈ T, ∃ i < s₀.length, a j ∈ (s₀.menu i).choices) :
    Contact (1 : Mat (Row (Sites a) T))
      (fun x => Stream.tensor (onWord T (installed a (sample v t u x))))
      t u δ ((4*k)^s₀.length) := by
  refine unit_word (G':=fun x => installed a (sample v t u x)) hd hk ht ?_
  intro j hj
  obtain ⟨i,hi,hj⟩ := ha j hj
  exact h i hi _ hj

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
