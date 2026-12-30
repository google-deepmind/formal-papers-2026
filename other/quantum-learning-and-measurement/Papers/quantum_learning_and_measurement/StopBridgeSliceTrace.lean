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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceResponse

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
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}


namespace Program
variable (W : Program M b)
variable {j : Point H} {i : W.Input j}

variable {a a' : W.board.History} {cuts : List ℕ}

theorem ends (a : W.board.History) : W.board.loop.Ends a a.1.1 := by
  intro n hc
  induction hc with
  | zero => exact Nat.zero_le _
  | @one j i hg => exact W.use_pos (j:=j.1) (i:=i.1) hg
  | @next j i hg y n _ ih => exact (Nat.succ_le_succ ih).trans_eq (W.clock j i hg y)

theorem calls (hc : W.board.loop.Calls a n) : M.Calls a.1.2 n := by
  induction hc with
  | zero => exact .zero _
  | @one j i hg =>
    exact .one (x:=W.choose j.1 i.1) (W.use_active (j:=j.1) (i:=i.1) hg)
  | @next j i hg y n _ ih =>
    obtain ⟨z,_,he⟩ := W.next j i hg y
    exact .next (x:=W.choose j.1 i.1) (W.use_active (j:=j.1) (i:=i.1) hg) z
      (Eq.mp (congrArg (fun t : Point H => M.Calls t.2 n) he) ih)

theorem live (hc : W.board.loop.Hit a a') : M.Live a.1.2 a'.1.2 := by
  induction hc with
  | start => exact .start
  | @step j i y _ hg ih =>
    obtain ⟨z,hz,he⟩ := W.next j i hg y
    exact Eq.mpr (congrArg (fun t : Point H => M.Live a.1.2 t.2) he)
      (Live.step (M:=M) (h:=j.1.2) (x:=W.choose j.1 i.1) (y:=z) ih
        (W.choice_good j.1 i.1) (W.use_active (j:=j.1) (i:=i.1) hg) hz)

theorem stretch (hc : W.board.loop.Walk a cuts) : M.Stretch a.1.2 cuts := by
  induction hc with
  | nil => exact .nil _
  | @last j i hg =>
    exact .last (W.choice_good j.1 i.1) (W.use_active (j:=j.1) (i:=i.1) hg)
  | @next j i y cuts hg hf _ ih =>
    obtain ⟨z,hz,he⟩ := W.next j i hg y
    change M.fresh (W.board.step j i y).1.2 = false at hf
    rw [he] at hf
    exact Stretch.next (M:=M) (h:=j.1.2) (x:=W.choose j.1 i.1) (y:=z)
      (W.choice_good j.1 i.1) (W.use_active (j:=j.1) (i:=i.1) hg) hz hf
      (Eq.mp (congrArg (fun t : Point H => M.Stretch t.2 cuts) he) ih)

end Program
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
