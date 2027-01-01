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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceProgram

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

/-- Abbreviation for `Σ h, (M.choice h).X`. -/
abbrev Ports (M : Loop D H) := Σ h, (M.choice h).X

/-- `extra` is given by `M.extra a.1 a.2`. -/
def extra (M : Loop D H) (a : Ports M) := M.extra a.1 a.2

/-- `joint` is given by `withDevice D (extra M a)`. -/
def joint (M : Loop D H) (a : Ports M) := withDevice D (extra M a)

/-- `port` is given by `⟨j.2,W.choose j i⟩`. -/
def port (j : Point H) (i : W.Input j) : Ports M := ⟨j.2,W.choose j i⟩

instance inputLabels (j : Point H) : Fintype (W.Input j) := (W.front j.1 j.2).labels

/-- `input` is given by `Atomic.read (X:=W.Input j) (B:=cells M j) (C:=joint M) (W.port j)
(W.front j.1 j.2).op (W.front j.1 j.2).complete`. -/
def input (j : Point H) : Readout (cells M j) (joint M) :=
  Atomic.read (X:=W.Input j) (B:=cells M j) (C:=joint M)
    (W.port j) (W.front j.1 j.2).op (W.front j.1 j.2).complete

/-- `past` is given by `W.back (j.1 - 1) j.2 (W.choose j i) (W.choice_good j i) hg`. -/
def past (j : Point H) (i : W.Input j) (hg : W.active j i = true) :=
  W.back (j.1 - 1) j.2 (W.choose j i) (W.choice_good j i) hg

/-- `toPoint` is given by `(j.1 - 1,M.step j.2 (W.choose j i) y)`. -/
def toPoint (j : Point H) (i : W.Input j) (y : (M.record j.2 (W.choose j i)).X) :
    Point H := (j.1 - 1,M.step j.2 (W.choose j i) y)

/-- `shift` is given by `W.toPoint j i ((W.past j i hg).slot z)`. -/
def shift (j : Point H) (i : W.Input j) (hg : W.active j i = true)
    (z : (W.past j i hg).Key) : Point H := W.toPoint j i ((W.past j i hg).slot z)

/-- `expose` is given by `Atomic.read (X:=(W.past j i hg).Key) (B:=joint M (W.port j i)) (C:=cells
M) (W.shift j i hg) (W.past j i hg).op (W.past j i hg).complete`. -/
def expose (j : Point H) (i : W.Input j) (hg : W.active j i = true) :
    Readout (joint M (W.port j i)) (cells M) :=
  Atomic.read (X:=(W.past j i hg).Key) (B:=joint M (W.port j i)) (C:=cells M)
    (W.shift j i hg) (W.past j i hg).op (W.past j i hg).complete

/-- `output` is given by `if hg : W.active j i = true then W.expose j i hg else Atomic.erase
(C:=cells M) _ (0,W.base) W.basis`. -/
def output (j : Point H) (i : W.Input j) : Readout (joint M (W.port j i)) (cells M) :=
  if hg : W.active j i = true then W.expose j i hg
  else Atomic.erase (C:=cells M) _ (0,W.base) W.basis

theorem output_eq (hg : W.active j i = true) : W.output j i = W.expose j i hg :=
  dite_eq_left hg

theorem reaches (hg : W.active j i = true) :
    ∀ y : (W.output j i).Event,
      ∃ z : (W.past j i hg).Key, (W.output j i).tag y = W.shift j i hg z := by
  rw [W.output_eq hg]
  exact fun y => ⟨y.1,rfl⟩

end Program
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
