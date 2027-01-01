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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceBoard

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

theorem input_recorded (j : Point H) (F : ∀ x, Reply D ((W.input j).output x).X n) :
    (W.input j).operation.Recorded F :=
  Atomic.recorded (X:=W.Input j) (B:=cells M j) (C:=joint M)
    (label:=W.port j) (W₀:=(W.front j.1 j.2).op) (W.front j.1 j.2).complete F

theorem output_recorded (j : Point H) (i : W.Input j) :
    ∀ F : ∀ y, Reply D ((W.output j i).output y).X n, (W.output j i).operation.Recorded F := by
  by_cases hg : W.active j i = true
  · rw [W.output_eq hg]
    exact Atomic.recorded (X:=(W.past j i hg).Key) (B:=joint M (W.port j i)) (C:=cells M)
      (label:=W.shift j i hg) (W₀:=(W.past j i hg).op) (W.past j i hg).complete
  rw [output,dite_eq_right hg]
  exact Atomic.erase_recorded (C:=cells M) (B:=joint M (W.port j i)) (0,W.base) W.basis

theorem measured : W.board.loop.Measured where
  before a n j := W.input_recorded j.1 (W.board.loop.action a n j)
  after a n j i _ _ := W.output_recorded j.1 i.1
    (fun y => W.board.loop.truncated a n (W.board.step j i y))

theorem lawful : W.board.Lawful := ⟨W.proper,W.measured⟩

theorem input_finite (j : Point H) : Finite (W.input j).Event :=
  inferInstanceAs (Finite (Σ _ : W.Input j, Unit))

theorem output_finite (j : Point H) (i : W.Input j) : Finite (W.output j i).Event := by
  by_cases hg : W.active j i = true
  · rw [W.output_eq hg]
    exact inferInstanceAs (Finite (Σ _ : (W.past j i hg).Key, Unit))
  rw [output,dite_eq_right hg]
  exact inferInstanceAs (Finite (Σ _ : (joint M (W.port j i)).X, Unit))

end Program
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
