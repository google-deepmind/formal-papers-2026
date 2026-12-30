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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedStep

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


/-- `Agrees` is given by `∀ h : G.H, ∀ P : Mat (G.slots h).cell.X, W.board.run b n (W.up h) P (fun
_ => J) = G.eval n h P J b`. -/
def Agrees (W : Wiring G cap S) (J : Mat (D × D)) (b : Bool) (n : ℕ) :=
  ∀ h : G.H, ∀ P : Mat (G.slots h).cell.X,
    W.board.run b n (W.up h) P (fun _ => J) = G.eval n h P J b

theorem initial (J : Mat (D × D)) (b : Bool) : W.Agrees J b 0 := by
  intro h P
  rw [Graph.first]
  refine W.input_fold h P (Board.zeroValue (M:=W.board) (h:=W.up h) b)
    (fun x R => G.initial h x R b) (fun x c R => initial_smul G h x c R b) ?_
  intro x R
  change (if (G.gate h).go x then 0 else _) = R.trace.re •
    ((if (G.gate h).go x then 0 else reward ((G.gate h).payment x) b),(0:ℝ))
  split
  · exact (smul_zero R.trace.re).symm
  rfl

theorem next_fold (ha : W.Agrees J b n) (hg : (G.gate h).go x = true)
    (R : Mat (D × ((G.gate h).extra x).X)) :
    Board.futureValue (W.board.run b n) (h:=W.up h) ⟨x,()⟩ R (fun _ => J) =
      ∑ z, G.eval n ((G.gate h).next x z) (push ((G.gate h).decode x z) R) J b := by
  let Q := fun j (B : Mat (cells G j).X) => G.eval n j B J b
  refine Eq.trans ?_ (W.output_fold hg R Q (fun _ _ _ => G.eval_smul _ _ _ _ _ _))
  exact congrArg (fun F => (W.decode h x).value F R)
    (funext fun y => funext fun P => ha ((W.decode h x).tag y) P)

theorem next_value (ha : W.Agrees J b n) (h : G.H) (x : (G.gate h).X)
    (R : Mat (D × ((G.gate h).extra x).X)) :
    Board.nextValue (W.board.run b n) (h:=W.up h) b ⟨x,()⟩ R (fun _ => J) =
      G.future n h x R J b := by
  rw [Graph.future]
  change (if (G.gate h).go x then
      Board.futureValue (W.board.run b n) (h:=W.up h) ⟨x,()⟩ (send J R) (fun _ => J) +
        R.trace.re • ((0,1):ℝ × ℝ)
    else R.trace.re • (reward ((G.gate h).payment x) b,(0:ℝ))) = _
  split <;> rename_i hg
  · rw [tick,Nat.cast_one]
    exact congrArg (· + R.trace.re • ((0,1):ℝ × ℝ)) (W.next_fold ha hg (send J R))
  rfl

theorem agrees (J : Mat (D × D)) (b : Bool) (n : ℕ) : W.Agrees J b n := by
  induction n with
  | zero => exact W.initial J b
  | succ n ih =>
    intro h P
    rw [Graph.step]
    exact W.input_fold h P
      (fun i R => Board.nextValue (W.board.run b n) (h:=W.up h) b i R (fun _ => J))
      (fun x R => G.future n h x R J b) (fun x c R => future_smul G h x c R J b n)
      (W.next_value ih h)

end Wiring
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
