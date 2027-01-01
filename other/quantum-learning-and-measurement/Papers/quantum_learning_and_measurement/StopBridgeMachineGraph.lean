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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineCount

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



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Machine
open Sequential
variable {X₁ : Type} [Fintype X₁] {B₁ : Register} {C₁ : X₁ → Register}
  {V₁ : ∀ x : X₁, Matrix (C₁ x).X B₁.X ℂ}


/-- Fields of `Meter` for the companion construction: `cell`, `fresh`, `credit`. -/
structure Meter where
  /-- `Meter.cell` has type `Register`. -/
  cell : Register
  /-- `Meter.fresh` has type `Bool`. -/
  fresh : Bool
  /-- `Meter.credit` has type `ℝ`. -/
  credit : ℝ

/-- `Meter.fee` is given by `edge r.cell.X D r.fresh`. -/
def Meter.fee (r : Meter) (D : Type) [Fintype D] := edge r.cell.X D r.fresh

/-- `Meter.left` is given by `r.credit - r.fee D`. -/
def Meter.left (r : Meter) (D : Type) [Fintype D] := r.credit - r.fee D

/-- `Meter.fits` is given by `if r.fresh then Fintype.card r.cell.X = 1 ∧ r.credit ≤ S else
r.credit ≤ s`. -/
def Meter.fits (r : Meter) (S s : ℝ) :=
  if r.fresh then Fintype.card r.cell.X = 1 ∧ r.credit ≤ S else r.credit ≤ s

/-- Gate in the companion construction. -/
structure Gate (D H : Type) [Fintype D] [DecidableEq D]
    (r : Meter) (slots : H → Meter) where
  /-- `Gate.X` has type `Type`. -/
  X : Type
  /-- `Gate.labels` has type `Fintype X`. -/
  labels : Fintype X
  /-- `Gate.extra` has type `X → Register`. -/
  extra : X → Register
  /-- `Gate.encode` has type `∀ x, Matrix (D × (extra x).X) r.cell.X ℂ`. -/
  encode : ∀ x, Matrix (D × (extra x).X) r.cell.X ℂ
  /-- `Gate.go` has type `X → Bool`. -/
  go : X → Bool
  /-- `Gate.payment` has type `X → ℝ`. -/
  payment : X → ℝ
  /-- `Gate.Y` has type `X → Type`. -/
  Y : X → Type
  /-- `Gate.outcomes` has type `∀ x, Fintype (Y x)`. -/
  outcomes : ∀ x, Fintype (Y x)
  /-- `Gate.next` has type `∀ x, Y x → H`. -/
  next : ∀ x, Y x → H
  /-- `Gate.decode` has type `∀ x y, Matrix (slots (next x y)).cell.X (D × (extra x).X) ℂ`. -/
  decode : ∀ x y, Matrix (slots (next x y)).cell.X (D × (extra x).X) ℂ

attribute [instance] Gate.labels Gate.outcomes

/-- Fields of `Gate.Good` for the companion construction: `credit`, `encode`, `payment`, `ready`,
`allowed`, `decode`, `update`. -/
structure Gate.Good {D H : Type} [Fintype D] [DecidableEq D]
    {r : Meter} {slots : H → Meter} (g : Gate D H r slots) (cap : ℕ) (S : ℝ) : Prop where
  /-- `Gate.Good.credit` has type `0 ≤ r.credit`. -/
  credit : 0 ≤ r.credit
  /-- `Gate.Good.encode` has type `Complete g.encode`. -/
  encode : Complete g.encode
  /-- `Gate.Good.payment` has type `∀ x, g.go x = false → g.payment x ∈ Set.Icc (0:ℝ) 1`. -/
  payment : ∀ x, g.go x = false → g.payment x ∈ Set.Icc (0:ℝ) 1
  /-- `Gate.Good.ready` has type `∀ x, g.go x = true → Nonempty r.cell.X ∧ Nonempty (D ×
  (g.extra x).X)`. -/
  ready : ∀ x, g.go x = true → Nonempty r.cell.X ∧ Nonempty (D × (g.extra x).X)
  /-- `Gate.Good.allowed` in the companion construction. -/
  allowed : ∀ x, g.go x = true → (r.fresh = true ∨ 2 ≤ Fintype.card r.cell.X) ∧
    r.fee D ≤ cap ∧ 0 ≤ r.left D
  /-- `Gate.Good.decode` has type `∀ x, g.go x = true → Complete (g.decode x)`. -/
  decode : ∀ x, g.go x = true → Complete (g.decode x)
  /-- `Gate.Good.update` has type `∀ x, g.go x = true → ∀ y, (slots (g.next x y)).fits S (r.left
  D)`. -/
  update : ∀ x, g.go x = true → ∀ y, (slots (g.next x y)).fits S (r.left D)

/-- Fields of `Graph` for the companion construction: `H`, `finite`, `slots`, `gate`. -/
structure Graph (D : Type) [Fintype D] [DecidableEq D] where
  /-- `Graph.H` has type `Type`. -/
  H : Type
  /-- `Graph.finite` has type `Fintype H`. -/
  finite : Fintype H
  /-- `Graph.slots` has type `H → Meter`. -/
  slots : H → Meter
  /-- `Graph.gate` has type `∀ h, Gate D H (slots h) slots`. -/
  gate : ∀ h, Gate D H (slots h) slots

attribute [instance] Graph.finite

namespace Graph

/-- `Good` is given by `∀ h, (M.gate h).Good cap S`. -/
def Good (M : Graph D) (cap : ℕ) (S : ℝ) := ∀ h, (M.gate h).Good cap S

/-- `process` in the companion construction. -/
def process (M : Graph D) : Loop D M.H where
  memory h := (M.slots h).cell
  fresh h := (M.slots h).fresh
  credit h := (M.slots h).credit
  choice h := events (M.gate h).X
  extra h := (M.gate h).extra
  before h := instrument (M.slots h).cell (M.gate h).X
    (fun x => withDevice D ((M.gate h).extra x)) (M.gate h).encode
  go h := (M.gate h).go
  approve h := (M.gate h).payment
  record h x := @events ((M.gate h).Y x) ((M.gate h).outcomes x)
  step h := (M.gate h).next
  after h x := @instrument (withDevice D ((M.gate h).extra x)) ((M.gate h).Y x)
    ((M.gate h).outcomes x) (fun y => (M.slots ((M.gate h).next x y)).cell) ((M.gate h).decode x)

theorem legal {M : Graph D} (h : M.Good cap S) : M.process.Legal cap S where
  credit i := (h i).credit
  before i := instrument_valid (X₁:=(M.gate i).X)
    (C₁:=fun x => withDevice D ((M.gate i).extra x)) (V₁:=(M.gate i).encode)
    (B₁:=(M.slots i).cell) (h i).encode
  reward i x _ hx := (h i).payment x hx
  ready i x _ hx := (h i).ready x hx
  allowed i x _ hx := (h i).allowed x hx
  after i x _ hx := @instrument_valid ((M.gate i).Y x) ((M.gate i).outcomes x)
    (withDevice D ((M.gate i).extra x))
    (fun y => (M.slots ((M.gate i).next x y)).cell) ((M.gate i).decode x)
    ((h i).decode x hx)
  update i x _ hx y _ := (h i).update x hx y

theorem measured (M : Graph D) : M.process.Measured where
  before _ _ i := instrument_recorded (X₁:=(M.gate i).X)
    (C₁:=fun x => withDevice D ((M.gate i).extra x)) (V₁:=(M.gate i).encode)
    (B₁:=(M.slots i).cell) _
  after _ _ i x _ _ := by
    let _ : Fintype ((M.gate i).Y x) := (M.gate i).outcomes x
    exact instrument_recorded (X₁:=(M.gate i).Y x)
      (C₁:=fun y => (M.slots ((M.gate i).next x y)).cell) (V₁:=(M.gate i).decode x)
      (B₁:=withDevice D ((M.gate i).extra x)) _

end Graph
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
