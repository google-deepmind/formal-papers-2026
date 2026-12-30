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

public import Papers.quantum_learning_and_measurement.StopBridgeImageKernel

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

namespace Loop
variable {M : Loop D H} {h : H} {x : (M.choice h).X} {P : M.State h}


/-- Fields of `Entry` for the companion construction: `history`, `state`. -/
structure Entry (M : Loop D H) where
  /-- `Entry.history` has type `H`. -/
  history : H
  /-- `Entry.state` has type `M.State history`. -/
  state : M.State history

/-- Fields of `Packet` for the companion construction: `history`, `choice`, `state`. -/
structure Packet (M : Loop D H) where
  /-- `Packet.history` has type `H`. -/
  history : H
  /-- `Packet.choice` has type `(M.choice history).X`. -/
  choice : (M.choice history).X
  /-- `Packet.state` has type `Mat (M.Output history choice)`. -/
  state : Mat (M.Output history choice)

/-- `first` is given by `⟨e.history,x,(M.before e.history).part e.state x⟩`. -/
def first (e : Entry M) (x : (M.choice e.history).X) : Packet M :=
  ⟨e.history,x,(M.before e.history).part e.state x⟩

/-- `second` is given by `⟨M.step p.history p.choice y,(M.after p.history p.choice).part p.state
y⟩`. -/
def second (p : Packet M) (y : (M.record p.history p.choice).X) : Entry M :=
  ⟨M.step p.history p.choice y,(M.after p.history p.choice).part p.state y⟩

/-- `device` is given by `⟨p.history,p.choice,send J p.state⟩`. -/
def device (J : Mat (D × D)) (p : Packet M) : Packet M :=
  ⟨p.history,p.choice,send J p.state⟩

variable [MeasurableSpace (Entry M)] [MeasurableSpace (Packet M)]

/-- Fields of `Observable` for the companion construction: `before`, `after`, `send`, `go`,
`accept`, `trace`. -/
structure Observable (M : Loop D H) [MeasurableSpace (Entry M)] [MeasurableSpace (Packet M)] : Prop
    where
  /-- `Observable.before` has type `Transition (fun e : Entry M => M.choice e.history) first`.
  -/
  before : Transition (fun e : Entry M => M.choice e.history) first
  /-- `Observable.after` has type `Transition (fun p : Packet M => M.record p.history p.choice)
  second`. -/
  after : Transition (fun p : Packet M => M.record p.history p.choice) second
  /-- `Observable.send` has type `∀ J, Channel J → Measurable (device J (M := M))`. -/
  send : ∀ J, Channel J → Measurable (device J (M := M))
  /-- `Observable.go` has type `MeasurableSet {p : Packet M | M.go p.history p.choice = true}`.
  -/
  go : MeasurableSet {p : Packet M | M.go p.history p.choice = true}
  /-- `Observable.accept` has type `Measurable (fun p : Packet M => M.approve p.history
  p.choice)`. -/
  accept : Measurable (fun p : Packet M => M.approve p.history p.choice)
  /-- `Observable.trace` has type `Measurable (fun p : Packet M => p.state.trace.re)`. -/
  trace : Measurable (fun p : Packet M => p.state.trace.re)

/-- `score` is given by `ended p.state.trace.re (M.approve p.history p.choice) b`. -/
def score (b : Bool) (p : Packet M) := ended p.state.trace.re (M.approve p.history p.choice) b

theorem Observable.score (hs : Observable M) (b : Bool) :
    Measurable (Loop.score b (M := M)) := by
  have hr : Measurable (fun p : Packet M => reward (M.approve p.history p.choice) b) := by
    cases b
    · exact hs.accept.const_sub 1
    · exact hs.accept
  exact hs.trace.smul (hr.prodMk measurable_const)

/-- `eval` is given by `R e.history e.state K`. -/
def eval (R : M.Strategy n) (K : Fin n → Mat (D × D)) (e : Entry M) :=
  R e.history e.state K

/-- `evaluate` is given by `G p.history p.choice p.state K`. -/
def evaluate (G : ∀ h x, Reply D (M.Output h x) n) (K : Fin n → Mat (D × D))
    (p : Packet M) := G p.history p.choice p.state K

theorem Observable.input (hs : Observable M) (b : Bool) (K : Fin 0 → Mat (D × D)) :
    Measurable (evaluate (M.initial b) K) := by
  have he : evaluate (M.initial b) K = fun p : Packet M =>
      if M.go p.history p.choice then (0:ℝ × ℝ) else Loop.score b p := by
    funext p
    simp only [evaluate,initial,Reply.finish,Loop.score,ended]
    split <;> simp
  rw [he]
  exact Measurable.ite hs.go measurable_const (hs.score b)

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
