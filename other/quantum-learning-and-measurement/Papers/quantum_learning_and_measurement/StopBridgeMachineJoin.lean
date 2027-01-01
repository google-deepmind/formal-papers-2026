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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineQuery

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

omit [∀ i, DecidableEq (L' i)] in
theorem complete_vec (hV : Complete V) (ha : weight u₀ = 1) :
    Complete (fun i => V i * u₀) := by
  have he : ∑ i, (V i)ᴴ * V i = 1 := hV
  rw [Complete]
  calc
    _ = u₀ᴴ * (∑ i, (V i)ᴴ * V i) * u₀ := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [he,Matrix.mul_one,columns_complete ha]

/-- `Deck.root` is given by `(U.M i).gate (U.h i)`. -/
def Deck.root (U : Deck D B) (i : U.I) := (U.M i).gate (U.h i)

/-- `Deck.join` in the companion construction. -/
def Deck.join (U : Deck D B) (S : ℝ) (a : Col B) :
    Gate D (Graph.union U.M).H (blank S) (Graph.union U.M).slots where
  X := Σ i, (U.root i).X
  labels := inferInstance
  extra z := (U.root z.1).extra z.2
  encode z := (U.root z.1).encode z.2 * U.V z.1 * a
  go z := (U.root z.1).go z.2
  payment z := (U.root z.1).payment z.2
  Y z := (U.root z.1).Y z.2
  outcomes z := (U.root z.1).outcomes z.2
  next z y := ⟨z.1,(U.root z.1).next z.2 y⟩
  decode z y := (U.root z.1).decode z.2 y

omit [Fintype B] in
theorem Deck.Policy.init_good (hu : U.Policy cap S true S) (i : U.I) :
    (U.root i).Good cap S := hu.valid i (U.h i)

omit [Fintype B] in
theorem Deck.Policy.init_credit (hu : U.Policy cap S true S) (i : U.I) :
    ((U.M i).slots (U.h i)).left D ≤ (blank S).left D := by
  have he : ((U.M i).slots (U.h i)).fresh = true ∧
      ((U.M i).slots (U.h i)).credit ≤ max S S := hu.budget i
  simpa [Meter.left,Meter.fee,blank,edge,he.1] using he.2

omit [Fintype B] in
theorem Deck.Policy.init_complete (hu : U.Policy cap S true S) :
    Complete (fun z : Σ i, (U.root i).X => (U.root z.1).encode z.2 * U.V z.1) :=
  complete_compose (R:=fun i => (U.root i).encode) hu.encode (fun i => (hu.init_good i).encode)

end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
