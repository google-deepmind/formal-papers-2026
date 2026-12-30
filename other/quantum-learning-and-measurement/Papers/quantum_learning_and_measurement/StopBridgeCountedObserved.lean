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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedBoard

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

namespace Board
variable {M : Board D} {h : M.History} {x : M.Choice h} {y : M.Result h x}
  {P : M.State h} {Q : M.Output h x}


/-- `encode` is given by `⟨e.history,x,(M.before e.history).transfer e.state x⟩`. -/
def encode (e : M.loop.Entry) (x : M.Choice e.history) : M.loop.Packet :=
  ⟨e.history,x,(M.before e.history).transfer e.state x⟩

/-- `decode` is given by `⟨M.step p.history p.choice y,(M.after p.history p.choice).transfer
p.state y⟩`. -/
def decode (p : M.loop.Packet) (y : M.Result p.history p.choice) : M.loop.Entry :=
  ⟨M.step p.history p.choice y,(M.after p.history p.choice).transfer p.state y⟩

theorem encode_eq : Loop.first (M:=M.loop) = encode (M:=M) := by
  funext e x
  exact congrArg (Loop.Packet.mk (M:=M.loop) e.history x)
    ((M.before e.history).transfer_eq e.state x)

theorem decode_eq : Loop.second (M:=M.loop) = decode (M:=M) := by
  funext p y
  exact congrArg (Loop.Entry.mk (M:=M.loop) (M.step p.history p.choice y))
    ((M.after p.history p.choice).transfer_eq p.state y)

/-- Fields of `Observed` for the companion construction: `input`, `output`, `channel`,
`continue_on`, `decision`, `trace`. -/
structure Observed (M : Board D) [MeasurableSpace M.loop.Entry]
    [MeasurableSpace M.loop.Packet] : Prop where
  /-- `Observed.input` has type `Transition (fun e : M.loop.Entry => (M.before
  e.history).events) (encode (M:=M))`. -/
  input : Transition (fun e : M.loop.Entry => (M.before e.history).events) (encode (M:=M))
  /-- `Observed.output` has type `Transition (fun p : M.loop.Packet => (M.after p.history
  p.choice).events) (decode (M:=M))`. -/
  output : Transition (fun p : M.loop.Packet => (M.after p.history p.choice).events) (decode (M:=M))
  /-- `Observed.channel` has type `∀ J, Channel J → Measurable (Loop.device J (M:=M.loop))`. -/
  channel : ∀ J, Channel J → Measurable (Loop.device J (M:=M.loop))
  /-- `Observed.continue_on` has type `MeasurableSet {p : M.loop.Packet | M.go p.history
  p.choice = true}`. -/
  continue_on : MeasurableSet {p : M.loop.Packet | M.go p.history p.choice = true}
  /-- `Observed.decision` has type `Measurable (fun p : M.loop.Packet => M.payment p.history
  p.choice)`. -/
  decision : Measurable (fun p : M.loop.Packet => M.payment p.history p.choice)
  /-- `Observed.trace` has type `Measurable (fun p : M.loop.Packet => p.state.trace.re)`. -/
  trace : Measurable (fun p : M.loop.Packet => p.state.trace.re)

variable [MeasurableSpace M.loop.Entry] [MeasurableSpace M.loop.Packet]

theorem Observed.observable (ho : M.Observed) : M.loop.Observable where
  before := by rw [encode_eq]; exact ho.input
  after := by rw [decode_eq]; exact ho.output
  send := ho.channel
  go := ho.continue_on
  accept := ho.decision
  trace := ho.trace

theorem Observed.measured (ho : M.Observed) : M.loop.Measured := ho.observable.measured

end Board
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
