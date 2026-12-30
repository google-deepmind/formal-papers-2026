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

public import Papers.quantum_learning_and_measurement.StopBridgeResourceDual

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


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
variable {A' : Mat (D × D) → Prop} {p : ℝ}

/-- `UnitFault` is given by `∃ V, qualifies ε V ∧ J = choiOp V`. -/
def UnitFault (D : Type) [Fintype D] [DecidableEq D] (ε : ℝ) (J : Mat (D × D)) :=
  ∃ V, qualifies ε V ∧ J = choiOp V

/-- `ChannelFault` is given by `Channel J ∧ ε ≤ echoHalfDiamond J (choiOp 1)`. -/
def ChannelFault (D : Type) [Fintype D] [DecidableEq D] (ε : ℝ) (J : Mat (D × D)) :=
  Channel J ∧ ε ≤ echoHalfDiamond J (choiOp 1)

/-- `IncludesLines` is given by `∀ V, qualifies ε V → A (choiOp V)`. -/
def IncludesLines (A : Mat (D × D) → Prop) (ε : ℝ) :=
  ∀ V, qualifies ε V → A (choiOp V)

/-- `Responds` is given by `∀ J, A J → accept (L.output J) T ≤ η`. -/
def Responds (L : Run D Y) (T : Y → ℝ) (A : Mat (D × D) → Prop) (η : ℝ) :=
  ∀ J, A J → accept (L.output J) T ≤ η

/-- Fields of `Standard` for the companion construction: `size`, `range`, `upper`, `unitary`,
`full`. -/
structure Standard (A : Mat (D × D) → Prop) (ε : ℝ) : Prop where
  /-- `Standard.size` has type `2 ≤ Fintype.card D`. -/
  size : 2 ≤ Fintype.card D
  /-- `Standard.range` has type `0 < ε`. -/
  range : 0 < ε
  /-- `Standard.upper` has type `ε ≤ 1`. -/
  upper : ε ≤ 1
  /-- `Standard.unitary` has type `IncludesLines A ε`. -/
  unitary : IncludesLines A ε
  /-- `Standard.full` has type `ordinary D ε ∨ ∀ J, ChannelFault D ε J → A J`. -/
  full : ordinary D ε ∨ ∀ J, ChannelFault D ε J → A J

theorem unit_includes : IncludesLines (UnitFault D ε) ε := fun V h => ⟨V,h,rfl⟩

theorem channel_includes : IncludesLines (ChannelFault D ε) ε :=
  fun _ h => ⟨unitary_channel _ h.1,h.2⟩

theorem Standard.channels (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1) :
    Standard (ChannelFault D ε) ε :=
  ⟨hd,he,he',channel_includes,Or.inr (fun _ h => h)⟩

theorem Standard.gates (ho : ordinary D ε) : Standard (UnitFault D ε) ε :=
  ⟨ho.1,ho.2.1,ho.2.2.1,unit_includes,Or.inl ho⟩

omit [Fintype D] [DecidableEq D] in
theorem Responds.mono (h : Responds L T A' η) (hp : η ≤ p) :
    Responds L T A' p := fun J hJ => (h J hJ).trans hp

theorem Responds.lines (h : Responds L T A' η) (hi : IncludesLines A' ε) :
    ∀ V, qualifies ε V → accept (L.output (choiOp V)) T ≤ η :=
  fun _ hv => h _ (hi _ hv)

theorem Responds.channels (h : Responds L T A' η) (hi : ∀ J, ChannelFault D ε J → A' J) :
    Noise.Promise L.output T ε η := fun _ hJ hd => h _ (hi _ ⟨hJ,hd⟩)

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
