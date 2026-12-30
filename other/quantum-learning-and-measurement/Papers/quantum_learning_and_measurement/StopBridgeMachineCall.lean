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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineBranch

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


variable {U : Deck D B} {U₁ : Deck D (D × E)} {U₂ : ∀ i, Deck D (L' i)}
  {v₃ : ∀ i, Response D (L' i)} {P₃ : Response D (D × E)}

/-- `opening` is given by `⟨register B,f,s⟩`. -/
def opening (B : Type) [Fintype B] [DecidableEq B] (f : Bool) (s : ℝ) : Meter :=
  ⟨register B,f,s⟩

theorem opening_bounds (B : Type) [Fintype B] [DecidableEq B] (f : Bool) (s S : ℝ) :
    (opening B f s).bounds S f s := by
  cases f <;> simp [opening,Meter.bounds,Meter.fits]

/-- `call` in the companion construction. -/
def call (f : Bool) (s : ℝ) (W : Matrix (D × E) B ℂ) (U : Deck D (D × E)) :
    Gate D (Graph.union U.M).H (opening B f s) (Graph.union U.M).slots where
  X := Unit
  labels := inferInstance
  extra _ := register E
  encode _ := W
  go _ := true
  payment _ := 0
  Y _ := U.I
  outcomes _ := inferInstance
  next _ i := ⟨i,U.h i⟩
  decode _ i := U.V i

theorem call_good (hb : Nonempty B) (he : Nonempty (D × E))
    (hf : fresh = true ∨ 2 ≤ Fintype.card B) (hk : edge B D fresh ≤ cap)
    (hs : 0 ≤ s - edge B D fresh) (hw : Wᴴ * W = 1)
    (hu : U₁.Policy cap S false (s - edge B D fresh)) : (call fresh s W U₁).Good cap S where
  credit := (Nat.cast_nonneg (edge B D fresh)).trans (sub_nonneg.mp hs)
  encode := by
    change (∑ _ : Unit, Wᴴ * W) = 1
    simpa using hw
  payment _ h := Bool.false_ne_true h.symm |>.elim
  ready _ _ := ⟨hb,he⟩
  allowed _ _ := ⟨hf,hk,hs⟩
  decode _ _ := hu.encode
  update _ _ i := hu.budget i

/-- `singleton` in the companion construction. -/
def singleton (f : Bool) (s : ℝ) (W : Matrix (D × E) B ℂ) (U : Deck D (D × E)) :
    Deck D B where
  I := Unit
  finite := inferInstance
  M _ := (Graph.union U.M).attach (call f s W U)
  h _ := none
  V _ := (1:Mat B)

theorem singleton_good (hu : ∀ i, (U₁.M i).Good cap S)
    (hg : (call fresh s W U₁).Good cap S) :
    (singleton fresh s W U₁).Policy cap S fresh s where
  valid _ := (Graph.union_good hu).attach hg
  encode := by
    change (∑ _ : Unit, (1:Mat B)ᴴ * 1) = 1
    simp
  budget _ := opening_bounds B fresh s S

end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
