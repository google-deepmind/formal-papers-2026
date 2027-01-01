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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineStop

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

variable {H₀ H₁ : Type} {r₁ : Meter} {slots₀ : H₀ → Meter} {g₁ : Gate D H₀ r₁ slots₀}
  {M₀ : Graph D} {h₀ : M₀.H} {V₀ : Value D}


/-- Fields of `Deck` for the companion construction: `I`, `finite`, `M`, `h`, `V`. -/
structure Deck (D B : Type) [Fintype D] [DecidableEq D] where
  /-- `Deck.I` has type `Type`. -/
  I : Type
  /-- `Deck.finite` has type `Fintype I`. -/
  finite : Fintype I
  /-- `Deck.M` has type `I → Graph D`. -/
  M : I → Graph D
  /-- `Deck.h` has type `∀ i, (M i).H`. -/
  h : ∀ i, (M i).H
  /-- `Deck.V` has type `∀ i, Matrix ((M i).slots (h i)).cell.X B ℂ`. -/
  V : ∀ i, Matrix ((M i).slots (h i)).cell.X B ℂ

attribute [instance] Deck.finite

/-- `Meter.bounds` is given by `if f then r.fresh = true ∧ r.credit ≤ max S s else r.fits S s`. -/
def Meter.bounds (r : Meter) (S : ℝ) (f : Bool) (s : ℝ) :=
  if f then r.fresh = true ∧ r.credit ≤ max S s else r.fits S s

/-- Fields of `Deck.Policy` for the companion construction: `valid`, `encode`, `budget`. -/
structure Deck.Policy (U : Deck D B) (cap : ℕ) (S : ℝ) (f : Bool) (s : ℝ) : Prop where
  /-- `Deck.Policy.valid` has type `∀ i, (U.M i).Good cap S`. -/
  valid : ∀ i, (U.M i).Good cap S
  /-- `Deck.Policy.encode` has type `Complete U.V`. -/
  encode : Complete U.V
  /-- `Deck.Policy.budget` has type `∀ i, ((U.M i).slots (U.h i)).bounds S f s`. -/
  budget : ∀ i, ((U.M i).slots (U.h i)).bounds S f s

/-- `Deck.Reports` is given by `∀ m, n ≤ m → ∀ P : Mat B, P.PosSemidef → ∀ J, Channel J → ∀ b, (∑
i, (U.M i).eval m (U.h i) (push (U.V i) P) J b) = v P J b`. -/
def Deck.Reports (U : Deck D B) (n : ℕ) (v : Response D B) :=
  ∀ m, n ≤ m → ∀ P : Mat B, P.PosSemidef → ∀ J, Channel J → ∀ b,
    (∑ i, (U.M i).eval m (U.h i) (push (U.V i) P) J b) = v P J b

/-- `Panel` is given by `∃ U : Deck D B, U.Policy cap S f s ∧ U.Reports n v`. -/
def Panel (cap : ℕ) (S : ℝ) (f : Bool) (s : ℝ) (n : ℕ) (v : Response D B) :=
  ∃ U : Deck D B, U.Policy cap S f s ∧ U.Reports n v

theorem Panel.congr (hv : Panel cap S fresh s n P₁)
    (he : ∀ P J, Channel J → ∀ b, P₁ P J b = P₂ P J b) :
    Panel cap S fresh s n P₂ := by
  obtain ⟨U,hu,hh⟩ := hv
  exact ⟨U,hu,fun m hm P hp J hj b => (hh m hm P hp J hj b).trans (he P J hj b)⟩

/-- `empty` in the companion construction. -/
def empty (D B : Type) [Fintype D] [DecidableEq D] : Deck D B where
  I := Empty
  finite := inferInstance
  M := Empty.elim
  h i := nomatch i
  V i := nomatch i

theorem Panel.vacant (hb : IsEmpty B) :
    Panel cap S fresh s n (0:Response D B) := by
  refine ⟨empty D B,⟨(fun i => nomatch i),Subsingleton.elim _ _,(fun i => nomatch i)⟩,?_⟩
  intro m _ P _ J _ b
  have : IsEmpty (empty D B).I := inferInstanceAs (IsEmpty Empty)
  exact sum_of_isEmpty _

end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
