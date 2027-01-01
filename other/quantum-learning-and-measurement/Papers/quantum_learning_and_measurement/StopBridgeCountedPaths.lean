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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedTest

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

namespace Trial
open Known
variable {T : Mat D} {A : Mat (D × D) → Prop} {R : Trial T} {l : Limit}
  {perfect : Bool} {w : Option ℕ}


/-- `By` is given by `R.board.loop.Ends R.root n`. -/
def By (R : Trial T) (n : ℕ) := R.board.loop.Ends R.root n

/-- `Literal` is given by `∀ h, R.board.loop.Hit R.root h → R.board.fresh h = true → ∀ cuts,
R.board.loop.Walk h cuts → l.Fits D cuts`. -/
def Literal (R : Trial T) (l : Limit) :=
  ∀ h, R.board.loop.Hit R.root h → R.board.fresh h = true →
    ∀ cuts, R.board.loop.Walk h cuts → l.Fits D cuts

/-- `Charged` is given by `∀ h, R.board.loop.Hit R.root h → R.board.fresh h = true → ∀ cuts,
R.board.loop.Walk h cuts → spend (level D) cuts ≤ S`. -/
def Charged (R : Trial T) (S : ℝ) :=
  ∀ h, R.board.loop.Hit R.root h → R.board.fresh h = true →
    ∀ cuts, R.board.loop.Walk h cuts → spend (level D) cuts ≤ S

/-- `Width` is given by `∀ h, R.board.loop.Hit R.root h → ∀ x, R.board.go h x = true →
R.board.loop.width h ≤ b`. -/
def Width (R : Trial T) (b : ℕ) :=
  ∀ h, R.board.loop.Hit R.root h → ∀ x, R.board.go h x = true → R.board.loop.width h ≤ b

theorem Literal.charged (ht : Tᴴ * T = 1) (hl : R.Literal l) :
    R.Charged (l.room D) :=
  Known.Test.Literal.charged (U:=R.test ht) hl

theorem By.miss (ht : Tᴴ * T = 1) (ha : Physical A) (hn : R.By n) :
    R.Correct A p η ↔ (R.record (choiOp T) n true).1 = p ∧
      ∀ J, A J → (R.record J n true).1 ≤ η := by
  have h₀ : (R.test ht).By n := hn
  rw [R.correct_iff ht ha,h₀.correct ht ha,R.record_eq ht (unitary_channel T ht)]
  refine and_congr Iff.rfl (forall_congr' fun J => forall_congr' fun hJ => ?_)
  rw [R.record_eq ht (ha _ hJ)]
  rfl

theorem By.capped (ht : Tᴴ * T = 1) (ha : Physical A) (hn : R.By n)
    (hl : R.Literal l) (hc : R.Correct A 1 η) : η ∈ Known.misses T A l n :=
  ⟨_,R.test ht,hl,hn,(R.correct_iff ht ha).mp hc⟩

theorem By.free (ht : Tᴴ * T = 1) (ha : Physical A) (hn : R.By n)
    (hw : ∀ b, w = some b → R.Width b) (hc : R.Correct A 1 η) :
    η ∈ Known.errors T A n w :=
  ⟨_,R.test ht,hw,hn,(R.correct_iff ht ha).mp hc⟩

theorem By.cost (ht : Tᴴ * T = 1) (hn : R.By n) :
    R.expected = ENNReal.ofReal ((R.record (choiOp T) n true).2) ∧
      R.expected ≤ ENNReal.ofReal n := by
  rw [R.expected_eq ht,R.record_eq ht (unitary_channel T ht)]
  exact Free.stopping (U:=R.test ht) ht hn

end Trial
end Board
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
