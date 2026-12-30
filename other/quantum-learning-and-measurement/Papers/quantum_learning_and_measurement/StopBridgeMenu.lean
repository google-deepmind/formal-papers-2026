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

public import Papers.quantum_learning_and_measurement.StopBridgeLengths

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `responses` is given by `{z | ∃ a ∈ A, ∃ u : a.Pair, a.gain u = z}`. -/
def responses (A : Set (Gate E)) : Set (E →L[ℝ] ℝ) :=
  {z | ∃ a ∈ A, ∃ u : a.Pair, a.gain u = z}

/-- Compactness is needed only for the resulting covectors. Different
settings may use different finite dimensions. -/
structure Menu (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] where
  /-- `Menu.choices` has type `Set (Gate E)`. -/
  choices : Set (Gate E)
  /-- `Menu.inhabited` has type `choices.Nonempty`. -/
  inhabited : choices.Nonempty
  /-- `Menu.compact` has type `IsCompact (responses choices)`. -/
  compact : IsCompact (responses choices)

namespace Menu

/-- `single` in the companion construction. -/
def single (a : Gate E) : Menu E where
  choices := {a}
  inhabited := Set.singleton_nonempty _
  compact := by
    have he : responses ({a} : Set (Gate E)) = Set.range a.gain := by
      ext z
      simp [responses]
    rw [he]
    let : CompactSpace a.Probe := a.probe_compact
    exact isCompact_range a.gain_continuous

/-- `union` in the companion construction. -/
def union (a b : Menu E) : Menu E where
  choices := a.choices ∪ b.choices
  inhabited := a.inhabited.mono Set.subset_union_left
  compact := by
    have he : responses (a.choices ∪ b.choices) =
        responses a.choices ∪ responses b.choices := by
      ext z
      simp only [responses, Set.mem_ofPred_eq, Set.mem_union]
      grind
    rw [he]
    exact a.compact.union b.compact

variable (m : Menu E)

theorem nonempty : (responses m.choices).Nonempty := by
  obtain ⟨a,ha⟩ := m.inhabited
  obtain ⟨u,_⟩ := a.extremes 0
  exact ⟨_, a, ha, u, rfl⟩

theorem maximum (v : E) :
    ∃ a ∈ m.choices, ∀ b ∈ m.choices, b.width v ≤ a.width v := by
  obtain ⟨z,hz,hmax⟩ := m.compact.exists_isMaxOn m.nonempty
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousOn
  obtain ⟨a,ha,u,rfl⟩ := hz
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨w,hw⟩ := b.extremes v
  rw [← hw]
  exact (hmax (show b.gain w ∈ responses m.choices from ⟨b,hb,w,rfl⟩)).trans (a.gain_le u v)

/-- `best` is given by `Classical.choose (m.maximum v)`. -/
def best (v : E) := Classical.choose (m.maximum v)
/-- `width` is given by `(m.best v).width v`. -/
def width (v : E) := (m.best v).width v

theorem best_mem (v : E) : m.best v ∈ m.choices := (Classical.choose_spec (m.maximum v)).1

theorem width_le {a : Gate E} (ha : a ∈ m.choices) (v : E) : a.width v ≤ m.width v :=
  (Classical.choose_spec (m.maximum v)).2 a ha

theorem nonnegative (v : E) : 0 ≤ m.width v := (m.best v).width_nonneg v

theorem single_width (a : Gate E) (v : E) : (single a).width v = a.width v := by
  have he : (single a).best v = a := (single a).best_mem v
  rw [width, he]

theorem supports : Supports (responses m.choices) (fun v => m.width v ^ 2) := by
  refine ⟨m.compact,?_,?_⟩
  · rintro z ⟨a,ha,u,rfl⟩ v
    exact sq_le_sq.mpr (((a.gain_abs u v).trans (m.width_le ha v)).trans (le_abs_self _))
  · intro v
    obtain ⟨u,hu⟩ := (m.best v).extremes v
    exact ⟨_,⟨_,m.best_mem v,u,rfl⟩,hu.trans (Real.sqrt_sq (m.nonnegative v)).symm⟩

end Menu

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
