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

public import Papers.quantum_learning_and_measurement.StopBridgeMenu

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open CombFactor

variable {E α T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Nonempty α] [TopologicalSpace T]

/-- Compact sets of continuously varying settings at one fixed time.
Only the value and first derivative at the operating point need to
depend continuously on the setting. -/
structure Settings (E α T : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [DecidableEq α] [TopologicalSpace T] where
  /-- `Settings.U` has type `T → E → Mat α`. -/
  U : T → E → Mat α
  /-- `Settings.W` has type `T → E →L[ℝ] Mat α`. -/
  W : T → E →L[ℝ] Mat α
  /-- `Settings.unitary` has type `∀ t x, (U t x)ᴴ * U t x = 1`. -/
  unitary : ∀ t x, (U t x)ᴴ * U t x = 1
  /-- `Settings.tangent` has type `∀ t, HasFDerivAt (U t) (W t) 0`. -/
  tangent : ∀ t, HasFDerivAt (U t) (W t) 0
  /-- `Settings.nominal` has type `Continuous fun t => U t 0`. -/
  nominal : Continuous fun t => U t 0
  /-- `Settings.derivative` has type `∀ v, Continuous fun t => W t v`. -/
  derivative : ∀ v, Continuous fun t => W t v

namespace Settings
variable (s : Settings E α T)

/-- `gate` in the companion construction. -/
def gate (t : T) : Gate E where
  space := α
  finite := inferInstance
  dec := inferInstance
  inhabited := inferInstance
  U := s.U t
  W := s.W t
  unitary := s.unitary t
  tangent := s.tangent t

/-- Abbreviation for `Bool → {x : Ket α // ‖x‖ = 1}`. -/
abbrev Inputs (α : Type) [Fintype α] := Bool → {x : Ket α // ‖x‖ = 1}

variable [FiniteDimensional ℝ E]

/-- `gain` is given by `(s.gate x.1).gain x.2`. -/
def gain (x : T × Inputs α) := (s.gate x.1).gain x.2

theorem gain_continuous : Continuous s.gain := by
  apply continuous_clm_apply.mpr
  intro v
  have ht : Continuous fun t => StopHull.Unitary.generator (s.U t 0) (s.W t v) := by
    unfold StopHull.Unitary.generator
    exact (continuous_const (y := Complex.I)).smul (s.nominal.star.mul (s.derivative v))
  have he (b : Bool) : Continuous fun x : T × Inputs α =>
      (star (x.2 b).val.ofLp ⬝ᵥ
        (StopHull.Unitary.generator (s.U x.1 0) (s.W x.1 v) *ᵥ (x.2 b).val.ofLp)).re := by
    have h := ht.comp (continuous_fst (Y := Inputs α))
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact (he false).sub (he true)

theorem compact [CompactSpace T] : IsCompact (responses (Set.range s.gate)) := by
  have he : responses (Set.range s.gate) = Set.range s.gain := by
    ext z
    constructor
    · rintro ⟨a,⟨t,rfl⟩,u,rfl⟩
      exact ⟨(t,u),rfl⟩
    · rintro ⟨⟨t,u⟩,rfl⟩
      exact ⟨_,⟨t,rfl⟩,u,rfl⟩
  rw [he]
  let : CompactSpace ↥{x : Ket α | ‖x‖ = 1} :=
    isCompact_iff_compactSpace.mp (by simpa [Metric.sphere] using isCompact_sphere (0 : Ket α) 1)
  exact isCompact_range s.gain_continuous

/-- `menu` in the companion construction. -/
def menu [CompactSpace T] [Nonempty T] : Menu E where
  choices := Set.range s.gate
  inhabited := Set.range_nonempty _
  compact := s.compact

end Settings

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
