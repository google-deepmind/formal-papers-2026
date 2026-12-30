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

public import Papers.quantum_learning_and_measurement.WordSelectionRatio

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Linear scores for the individual devices
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {ι Ω : Type} {B : ι → Type} {slots : Ω → Finset ι} {α : ℝ}

/-- Fields of `Scheduler` for linear scores for the individual devices: `pick`, `range`, `works`.
-/
structure Scheduler (slots : Ω → Finset ι) (α : ℝ) where
  /-- `Scheduler.pick` has type `(ι → ℝ) → Ω`. -/
  pick : (ι → ℝ) → Ω
  /-- `Scheduler.range` has type `α ∈ Icc (0:ℝ) 1`. -/
  range : α ∈ Icc (0:ℝ) 1
  /-- `Scheduler.works` in linear scores for the individual devices. -/
  works (z : ι → ℝ) : (∀ i, 0 ≤ z i) →
    ∀ w : Ω, α * ∑ i ∈ slots w, z i ≤ ∑ i ∈ slots (pick z), z i

/-- Fields of `Menu` for linear scores for the individual devices: `K`, `x`, `c`, `bounds`,
`idle`. -/
structure Menu (B : ι → Type) where
  /-- `Menu.K` has type `∀ i, Set (B i)`. -/
  K : ∀ i, Set (B i)
  /-- `Menu.x` has type `∀ i, B i → ℝ`. -/
  x : ∀ i, B i → ℝ
  /-- `Menu.c` has type `∀ i, B i → ℝ`. -/
  c : ∀ i, B i → ℝ
  /-- `Menu.bounds` has type `∀ i, ∀ b ∈ K i, c i b ∈ Icc (0:ℝ) 6`. -/
  bounds : ∀ i, ∀ b ∈ K i, c i b ∈ Icc (0:ℝ) 6
  /-- `Menu.idle` has type `∀ i, ∃ b ∈ K i, x i b = 0 ∧ c i b = 0`. -/
  idle : ∀ i, ∃ b ∈ K i, x i b = 0 ∧ c i b = 0

variable (L : Menu B)

/-- `Menu.value` is given by `L.x i b - q * L.c i b`. -/
def Menu.value (q : ℝ) (i : ι) (b : B i) := L.x i b - q * L.c i b

/-- Fields of `Local` for linear scores for the individual devices: `find`, `mem`, `best`. -/
structure Local (M : Menu B) where
  /-- `Local.find` has type `ℝ → ∀ i, B i`. -/
  find : ℝ → ∀ i, B i
  /-- `Local.mem` has type `∀ q i, find q i ∈ M.K i`. -/
  mem : ∀ q i, find q i ∈ M.K i
  /-- `Local.best` has type `∀ q i, ∀ b ∈ M.K i, M.value q i b ≤ M.value q i (find q i)`. -/
  best : ∀ q i, ∀ b ∈ M.K i, M.value q i b ≤ M.value q i (find q i)

theorem Menu.attain [∀ i, TopologicalSpace (B i)] (hc : ∀ i, IsCompact (L.K i))
    (hx : ∀ i, Continuous (L.x i)) (hy : ∀ i, Continuous (L.c i)) : Nonempty (Local L) := by
  have h : ∀ q i, ∃ b ∈ L.K i, IsMaxOn (L.value q i) (L.K i) b := by
    intro q i
    obtain ⟨a,ha,_⟩ := L.idle i
    exact (hc i).exists_isMaxOn ⟨a,ha⟩ ((hx i).sub ((hy i).const_mul q)).continuousOn
  choose f hm ho using h
  exact ⟨⟨f,hm,fun q i _ hb => ho q i hb⟩⟩

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
