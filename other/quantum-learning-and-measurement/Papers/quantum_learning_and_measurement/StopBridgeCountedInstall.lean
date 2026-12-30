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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedWiring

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

open Engine Engine.Machine Loop
namespace Transfer
variable {G : Graph D} {h : G.H} {x : (G.gate h).X} {P : Mat (G.slots h).cell.X}
  {U : Mat D} {b : Bool}

namespace Wiring
variable (W : Wiring G cap S)


/-- `board` in the companion construction. -/
def board (W : Wiring G cap S) : Board D where
  index := G.H
  cell := cells G
  history _ := Unit
  port := Ports G
  extra := extra G
  fresh h := (G.slots h.1).fresh
  before j := W.encode j.1
  go j i := (G.gate j.1).go i.1
  payment j i := (G.gate j.1).payment i.1
  after j i := W.decode j.1 i.1
  next _ _ _ := ()

/-- `up` is given by `⟨h,()⟩`. -/
def up (h : G.H) : W.board.History := ⟨h,()⟩

theorem down (j : W.board.History) : W.up j.1 = j := by
  rcases j with ⟨j,⟨⟩⟩
  rfl

theorem next (j : W.board.History) (i : W.board.Choice j) (hg : W.board.go j i = true)
    (y : W.board.Result j i) :
    ∃ z : (G.gate j.1).Y i.1, (W.board.step j i y).1 = (G.gate j.1).next i.1 z :=
  W.reaches (h:=j.1) (x:=i.1) hg y

theorem proper : W.board.Proper where
  reward j i _ hg := (W.good j.1).payment i.1 hg
  ready j i _ hg := (W.good j.1).ready i.1 hg
  reset j i _ hg y _ hf := by
    obtain ⟨z,hz⟩ := W.next j i hg y
    change (G.slots (W.board.step j i y).1).fresh = true at hf
    change Fintype.card (G.slots (W.board.step j i y).1).cell.X = 1
    rw [hz] at hf ⊢
    exact (Graph.legal W.good).core.reset j.1 i.1 trivial hg z trivial hf

end Wiring
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
