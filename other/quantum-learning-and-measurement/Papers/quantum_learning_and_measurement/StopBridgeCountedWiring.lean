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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedRotate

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


/-- Fields of `Wiring` for the companion construction: `good`, `idle`, `basis`. -/
structure Wiring (G : Graph D) (cap : ℕ) (S : ℝ) where
  /-- `Wiring.good` has type `G.Good cap S`. -/
  good : G.Good cap S
  /-- `Wiring.idle` has type `G.H`. -/
  idle : G.H
  /-- `Wiring.basis` has type `(G.slots idle).cell.X`. -/
  basis : (G.slots idle).cell.X

/-- `cells` is given by `(G.slots h).cell`. -/
def cells (G : Graph D) (h : G.H) := (G.slots h).cell

/-- Abbreviation for `Σ h, (G.gate h).X`. -/
abbrev Ports (G : Graph D) := Σ h, (G.gate h).X

/-- `extra` is given by `(G.gate j.1).extra j.2`. -/
def extra (G : Graph D) (j : Ports G) := (G.gate j.1).extra j.2

/-- `joint` is given by `withDevice D (extra G j)`. -/
def joint (G : Graph D) (j : Ports G) := withDevice D (extra G j)

namespace Wiring
variable (W : Wiring G cap S)

/-- `encode` is given by `Atomic.read (X:=(G.gate h).X) (B:=cells G h) (C:=joint G) (fun x =>
⟨h,x⟩) (G.gate h).encode (W.good h).encode`. -/
def encode (W : Wiring G cap S) (h : G.H) : Readout (cells G h) (joint G) :=
  Atomic.read (X:=(G.gate h).X) (B:=cells G h) (C:=joint G) (fun x => ⟨h,x⟩)
    (G.gate h).encode (W.good h).encode

/-- `active` is given by `Atomic.read (X:=(G.gate h).Y x) (B:=joint G ⟨h,x⟩) (C:=cells G) ((G.gate
h).next x) ((G.gate h).decode x) ((W.good h).decode x hg)`. -/
def active (W : Wiring G cap S) (h : G.H) (x : (G.gate h).X)
    (hg : (G.gate h).go x = true) : Readout (joint G ⟨h,x⟩) (cells G) :=
  Atomic.read (X:=(G.gate h).Y x) (B:=joint G ⟨h,x⟩) (C:=cells G) ((G.gate h).next x)
    ((G.gate h).decode x) ((W.good h).decode x hg)

/-- `decode` is given by `if hg : (G.gate h).go x = true then W.active h x hg else Atomic.erase
(C:=cells G) _ W.idle W.basis`. -/
def decode (W : Wiring G cap S) (h : G.H) (x : (G.gate h).X) :
    Readout (joint G ⟨h,x⟩) (cells G) :=
  if hg : (G.gate h).go x = true then W.active h x hg
  else Atomic.erase (C:=cells G) _ W.idle W.basis

theorem on_call (hg : (G.gate h).go x = true) :
    W.decode h x = W.active h x hg :=
  dite_eq_left hg

theorem reaches (hg : (G.gate h).go x = true) :
    ∀ y : (W.decode h x).Event,
      ∃ z : (G.gate h).Y x, (W.decode h x).tag y = (G.gate h).next x z := by
  rw [W.on_call hg]
  exact fun y => ⟨y.1,rfl⟩

end Wiring
end Transfer
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
