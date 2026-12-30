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

public import Papers.quantum_learning_and_measurement.StopBridgeNoiseMean

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

variable {Q : Mat (D × D) → Y → ℝ}

/-- Fields of `Process` for the companion construction: `words`, `normalized`, `pure`, `minor`,
`read`. -/
structure Process (F : Mat D → Y → ℂ) (N : Y → ℕ) (Q : Mat (D × D) → Y → ℝ)
    (T : Y → ℝ) : Prop where
  /-- `Process.words` has type `Expansion F N`. -/
  words : Expansion F N
  /-- `Process.normalized` has type `∀ C, Channel C → Law (Q C)`. -/
  normalized : ∀ C, Channel C → Law (Q C)
  /-- `Process.pure` has type `∀ V, Vᴴ * V = 1 → Q (choiOp V) = squareLaw (F V)`. -/
  pure : ∀ V, Vᴴ * V = 1 → Q (choiOp V) = squareLaw (F V)
  /-- `Process.minor` has type `∀ C, Channel C → ∀ V, choiOp V ≤ C → ∀ y, ‖F V y‖^2 ≤ Q C y`. -/
  minor : ∀ C, Channel C → ∀ V, choiOp V ≤ C → ∀ y, ‖F V y‖^2 ≤ Q C y
  /-- `Process.read` has type `∀ y, T y ∈ Set.Icc (0:ℝ) 1`. -/
  read : ∀ y, T y ∈ Set.Icc (0:ℝ) 1

/-- `Promise` is given by `∀ C, Channel C → ε ≤ echoHalfDiamond C (choiOp 1) → accept (Q C) T ≤
η`. -/
def Promise (Q : Mat (D × D) → Y → ℝ) (T : Y → ℝ) (ε η : ℝ) :=
  ∀ C, Channel C → ε ≤ echoHalfDiamond C (choiOp 1) → accept (Q C) T ≤ η

namespace Process

variable (h : Process F N Q T)
include h

theorem test : PathTest F N T := by
  refine ⟨h.words.path ?_,h.read⟩
  intro V hv
  have hp := h.normalized _ (unitary_channel V hv)
  rw [h.pure V hv] at hp
  exact hp.total

theorem uses (hc : Promise Q T ε η) (V : Mat D) (hv : qualifies ε V) :
    pathAcceptance F T V ≤ η := by
  have hp := hc _ (unitary_channel _ hv.1) hv.2
  rwa [h.pure V hv.1] at hp

theorem charged (hc : Promise Q T ε η) (hw : Witness E) (he : ε ≤ 1)
    (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : η ≤ pathAcceptance F T 1) :
    binary (pathAcceptance F T 1) η ≤ log 9 * calls (F 1) N := by
  apply mean (E:=E) h.words h.test.target
  intro z hz
  obtain ⟨C,hC,hd,hm⟩ := hw.minor hz
  exact ⟨Q C,h.normalized C hC,h.minor C hC _ hm,
    decision_lower h.test.target (h.normalized C hC) h.read hr (hc C hC (he.trans hd)) ha⟩

theorem price (hc : Promise Q T ε η) (hw : Available D)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : η ≤ pathAcceptance F T 1) :
    (Fintype.card D:ℝ)/ε * binary (pathAcceptance F T 1) η ≤ 12*π * calls (F 1) N := by
  by_cases hh : ε ≤ 1/2 ∨ 3 ≤ Fintype.card D
  · have h1 := h.test.price ⟨hd,he,he',hh⟩ hr ha (h.uses hc)
    field_simp at h1 ⊢
    linarith
  push Not at hh
  have h2 : Fintype.card D = 2 := by omega
  obtain ⟨E,hE⟩ := hw h2
  refine (mul_le_mul_of_nonneg_left (h.charged hc hE he' hr ha) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (multiplier h2 hh.1) (calls_nonneg _ _)

end Process
end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
