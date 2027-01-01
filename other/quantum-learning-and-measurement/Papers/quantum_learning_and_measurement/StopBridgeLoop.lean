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

public import Papers.quantum_learning_and_measurement.StopBridgeKernelWeight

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
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}

variable {H : Type}


/-- Loop in the companion construction. -/
structure Loop (D H : Type) [Fintype D] [DecidableEq D] where
  /-- `Loop.memory` has type `H → Register`. -/
  memory : H → Register
  /-- `Loop.fresh` has type `H → Bool`. -/
  fresh : H → Bool
  /-- `Loop.credit` has type `H → ℝ`. -/
  credit : H → ℝ
  /-- `Loop.choice` has type `H → Events`. -/
  choice : H → Events
  /-- `Loop.extra` has type `∀ h, (choice h).X → Register`. -/
  extra : ∀ h, (choice h).X → Register
  /-- `Loop.before` has type `∀ h, Instrument (memory h) (choice h) (fun x => withDevice D
  (extra h x))`. -/
  before : ∀ h, Instrument (memory h) (choice h) (fun x => withDevice D (extra h x))
  /-- `Loop.go` has type `∀ h, (choice h).X → Bool`. -/
  go : ∀ h, (choice h).X → Bool
  /-- `Loop.approve` has type `∀ h, (choice h).X → ℝ`. -/
  approve : ∀ h, (choice h).X → ℝ
  /-- `Loop.record` has type `∀ h, (choice h).X → Events`. -/
  record : ∀ h, (choice h).X → Events
  /-- `Loop.step` has type `∀ h x, (record h x).X → H`. -/
  step : ∀ h x, (record h x).X → H
  /-- `Loop.after` has type `∀ h x, Instrument (withDevice D (extra h x)) (record h x)`. -/
  after : ∀ h x, Instrument (withDevice D (extra h x)) (record h x)
    (fun y => memory (step h x y))

namespace Loop
variable (M : Loop D H)

/-- Abbreviation for `Mat (M.memory h).X`. -/
abbrev State (h : H) := Mat (M.memory h).X
/-- Abbreviation for `D × (M.extra h x).X`. -/
abbrev Output (h : H) (x : (M.choice h).X) := D × (M.extra h x).X
/-- Abbreviation for `∀ h, Reply D (M.memory h).X n`. -/
abbrev Strategy (n : ℕ) := ∀ h, Reply D (M.memory h).X n

/-- `fee` is given by `edge (M.memory h).X D (M.fresh h)`. -/
def fee (h : H) := edge (M.memory h).X D (M.fresh h)

/-- `balance` is given by `M.credit h - M.fee h`. -/
def balance (h : H) := M.credit h - M.fee h

/-- `observe` is given by `(M.after h x).run (fun y => R (M.step h x y))`. -/
def observe (R : M.Strategy n) (h : H) (x : (M.choice h).X) :
    Reply D (M.Output h x) n :=
  (M.after h x).run (fun y => R (M.step h x y))

/-- `initial` is given by `Reply.finish (if M.go h x then 0 else reward (M.approve h x) b)`. -/
def initial (b : Bool) (h : H) (x : (M.choice h).X) : Reply D (M.Output h x) 0 :=
  Reply.finish (if M.go h x then 0 else reward (M.approve h x) b)

/-- `choose` is given by `if M.go h x then Reply.next 1 (M.observe R h x) else Reply.finish
(reward (M.approve h x) b)`. -/
def choose (R : M.Strategy n) (b : Bool) (h : H) (x : (M.choice h).X) :
    Reply D (M.Output h x) (n+1) :=
  if M.go h x then Reply.next 1 (M.observe R h x)
  else Reply.finish (reward (M.approve h x) b)

/-- `truncated` in the companion construction. -/
def truncated (b : Bool) : ∀ n, M.Strategy n
  | 0 => fun h => (M.before h).run (M.initial b h)
  | n+1 => fun h => (M.before h).run (M.choose (truncated b n) b h)

/-- `action` in the companion construction. -/
def action (b : Bool) : ∀ n h, (x : (M.choice h).X) → Reply D (M.Output h x) n
  | 0 => M.initial b
  | n+1 => M.choose (M.truncated b n) b

theorem run_action (b : Bool) (n : ℕ) (h : H) :
    M.truncated b n h = (M.before h).run (M.action b n h) := by cases n <;> rfl

/-- `logbook` is given by `fun b => M.truncated b n h P (fun _ => J)`. -/
def logbook (h : H) (P : M.State h) (J : Mat (D × D)) (n : ℕ) : Ledger :=
  fun b => M.truncated b n h P (fun _ => J)

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
