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

public import Papers.quantum_learning_and_measurement.StopBridgePrefixStops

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

open Matrix UnitaryMemory QuantumLearning.CombFactor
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
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}


/-- Fields of `Register` for the companion construction: `X`, `finite`, `decide`. -/
structure Register where
  /-- `Register.X` has type `Type`. -/
  X : Type
  /-- `Register.finite` has type `Fintype X`. -/
  finite : Fintype X
  /-- `Register.decide` has type `DecidableEq X`. -/
  decide : DecidableEq X

attribute [instance] Register.finite Register.decide

/-- `withDevice` is given by `⟨D × E.X,inferInstance,inferInstance⟩`. -/
def withDevice (D : Type) [Fintype D] [DecidableEq D] (E : Register) : Register :=
  ⟨D × E.X,inferInstance,inferInstance⟩

/-- Fields of `Events` for the companion construction: `X`, `measurable`, `mass`, `finite`,
`accepted`, `full`. -/
structure Events where
  /-- `Events.X` has type `Type`. -/
  X : Type
  /-- `Events.measurable` has type `MeasurableSpace X`. -/
  measurable : MeasurableSpace X
  /-- `Events.mass` has type `Measure X`. -/
  mass : Measure X
  /-- `Events.finite` has type `IsFiniteMeasure mass`. -/
  finite : IsFiniteMeasure mass
  /-- The set of accepted outcomes. -/
  accepted : Set X
  /-- Almost every outcome is accepted. -/
  full : ∀ᵐ x ∂mass, x ∈ accepted

/-- The given outcome belongs to the accepted set. -/
def Events.good (E : Events) (x : E.X) : Prop := x ∈ E.accepted

attribute [instance] Events.measurable Events.finite

/-- Fields of `Instrument` for the companion construction: `rank`, `finite`, `factors`. -/
structure Instrument (B : Register) (Y : Events) (C : Y.X → Register) where
  /-- `Instrument.rank` has type `Y.X → Type`. -/
  rank : Y.X → Type
  /-- `Instrument.finite` has type `∀ x, Fintype (rank x)`. -/
  finite : ∀ x, Fintype (rank x)
  /-- `Instrument.factors` has type `∀ x, rank x → Matrix (C x).X B.X ℂ`. -/
  factors : ∀ x, rank x → Matrix (C x).X B.X ℂ

attribute [instance] Instrument.finite

namespace Instrument

variable {B : Register} {Y : Events} {C : Y.X → Register} (M : Instrument B Y C)

/-- Fields of `Valid` for the companion construction: `integrable`, `total`. -/
structure Valid : Prop where
  /-- `Valid.integrable` has type `Integrable (fun x => effect (M.factors x)) Y.mass`. -/
  integrable : Integrable (fun x => effect (M.factors x)) Y.mass
  /-- `Valid.total` has type `(∫ x, effect (M.factors x) ∂Y.mass) = 1`. -/
  total : (∫ x, effect (M.factors x) ∂Y.mass) = 1

/-- `run` is given by `Reply.average Y.mass M.factors G`. -/
def run (G : ∀ x, Reply D (C x).X n) : Reply D B.X n :=
  Reply.average Y.mass M.factors G

/-- `Recorded` is given by `Reply.Recorded Y.mass M.factors G`. -/
def Recorded (G : ∀ x, Reply D (C x).X n) : Prop := Reply.Recorded Y.mass M.factors G

variable {M} {G : ∀ x, Reply D (C x).X n}

theorem Valid.keep (h : M.Valid) (hs : 0 ≤ s) (hm : M.Recorded G)
    (hf : ∀ x, Y.good x → Reduced cap S fresh s (G x)) :
    Reduced cap S fresh s (M.run G) :=
  .average hs hm Y.full h.integrable h.total hf

theorem Valid.prepare (h : M.Valid) (hs : 0 ≤ s) (hm : M.Recorded G)
    (hf : ∀ x, Y.good x → Prepare.Works cap S fresh s (M.factors x) (G x)) :
    Reduced cap S fresh s (M.run G) :=
  Prepare.Works.average hs hm Y.full h.integrable h.total hf

end Instrument
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
