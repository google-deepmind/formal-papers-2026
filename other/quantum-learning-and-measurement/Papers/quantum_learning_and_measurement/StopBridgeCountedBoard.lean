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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedIntegrate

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

open Loop


/-- Board in the companion construction. -/
structure Board (D : Type) [Fintype D] [DecidableEq D] where
  /-- `Board.index` has type `Type`. -/
  index : Type
  /-- `Board.cell` has type `index → Register`. -/
  cell : index → Register
  /-- `Board.history` has type `index → Type`. -/
  history : index → Type
  /-- `Board.port` has type `Type`. -/
  port : Type
  /-- `Board.extra` has type `port → Register`. -/
  extra : port → Register
  /-- `Board.fresh` has type `(Σ i, history i) → Bool`. -/
  fresh : (Σ i, history i) → Bool
  /-- `Board.before` has type `∀ h : Σ i, history i, Readout (cell h.1) (fun j => withDevice D
  (extra j))`. -/
  before : ∀ h : Σ i, history i, Readout (cell h.1) (fun j => withDevice D (extra j))
  /-- `Board.go` has type `∀ h, (before h).Event → Bool`. -/
  go : ∀ h, (before h).Event → Bool
  /-- `Board.payment` has type `∀ h, (before h).Event → ℝ`. -/
  payment : ∀ h, (before h).Event → ℝ
  /-- `Board.after` has type `∀ h x, Readout ((before h).output x) cell`. -/
  after : ∀ h x, Readout ((before h).output x) cell
  /-- `Board.next` has type `∀ h x y, history ((after h x).tag y)`. -/
  next : ∀ h x y, history ((after h x).tag y)

namespace Board

variable (M : Board D)

/-- Abbreviation for `Σ i, M.history i`. -/
abbrev History := Σ i, M.history i
/-- Abbreviation for `Mat (M.cell h.1).X`. -/
abbrev State (h : M.History) := Mat (M.cell h.1).X
/-- Abbreviation for `(M.before h).Event`. -/
abbrev Choice (h : M.History) := (M.before h).Event
/-- Abbreviation for `Mat (M.before h |>.output x).X`. -/
abbrev Output (h : M.History) (x : M.Choice h) := Mat (M.before h |>.output x).X
/-- Abbreviation for `(M.after h x).Event`. -/
abbrev Result (h : M.History) (x : M.Choice h) := (M.after h x).Event

/-- `step` is given by `⟨(M.after h x).tag y,M.next h x y⟩`. -/
def step (h : M.History) (x : M.Choice h) (y : M.Result h x) : M.History :=
  ⟨(M.after h x).tag y,M.next h x y⟩

/-- `loop` in the companion construction. -/
def loop : Loop D M.History where
  memory h := M.cell h.1
  fresh := M.fresh
  credit _ := 0
  choice h := (M.before h).events
  extra h x := M.extra ((M.before h).tag x)
  before h := (M.before h).operation
  go := M.go
  approve := M.payment
  record h x := (M.after h x).events
  step := M.step
  after h x := (M.after h x).operation

/-- Fields of `Proper` for the companion construction: `reward`, `ready`, `reset`. -/
structure Proper (M : Board D) : Prop where
  /-- `Proper.reward` in the companion construction. -/
  reward : ∀ h x, (M.before h).events.good x → M.go h x = false →
    M.payment h x ∈ Set.Icc (0:ℝ) 1
  /-- `Proper.ready` in the companion construction. -/
  ready : ∀ h x, (M.before h).events.good x → M.go h x = true →
    Nonempty (M.cell h.1).X ∧ Nonempty ((M.before h).output x).X
  /-- `Proper.reset` in the companion construction. -/
  reset : ∀ h x, (M.before h).events.good x → M.go h x = true →
    ∀ y, (M.after h x).events.good y → M.fresh (M.step h x y) = true →
      Fintype.card ((M.after h x).output y).X = 1

theorem Proper.core {M : Board D} (h : M.Proper) : M.loop.Core where
  before j := (M.before j).valid
  reward := h.reward
  ready := h.ready
  after j x _ _ := (M.after j x).valid
  reset := h.reset

end Board
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
