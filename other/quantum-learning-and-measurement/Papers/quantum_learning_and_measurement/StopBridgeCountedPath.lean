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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedEvaluate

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

variable {W} {j k : W.board.History} {cuts : List ℕ}


theorem calls (hc : W.board.loop.Calls j n) : G.process.Calls j.1 n := by
  induction hc with
  | zero => exact .zero _
  | @one j i hg => exact .one (x:=i.1) hg
  | @next j i hg y n _ ih =>
    obtain ⟨z,hz⟩ := W.next j i hg y
    exact .next (x:=i.1) hg z (Eq.mp (congrArg (fun r => G.process.Calls r n) hz) ih)

theorem ends (hn : G.process.Ends h n) : W.board.loop.Ends (W.up h) n :=
  fun _ hc => hn _ (calls hc)

theorem hit (hc : W.board.loop.Hit j k) : G.process.Hit j.1 k.1 := by
  induction hc with
  | start => exact .start
  | @step k i y _ hg ih =>
    obtain ⟨z,hz⟩ := W.next k i hg y
    exact Eq.mpr (congrArg (G.process.Hit j.1) hz) 
      (Hit.step (M:=G.process) (h:=k.1) (x:=i.1) (y:=z) ih hg)

theorem walk (hc : W.board.loop.Walk j cuts) : G.process.Walk j.1 cuts := by
  induction hc with
  | nil => exact .nil _
  | @last j i hg => exact .last (x:=i.1) hg
  | @next j i y cuts hg hf _ ih =>
    obtain ⟨z,hz⟩ := W.next j i hg y
    change (G.slots (W.board.step j i y).1).fresh = false at hf
    rw [hz] at hf
    exact Walk.next (M:=G.process) (h:=j.1) (x:=i.1) (y:=z) hg hf
      (Eq.mp (congrArg (fun r => G.process.Walk r cuts) hz) ih)

end Wiring
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
