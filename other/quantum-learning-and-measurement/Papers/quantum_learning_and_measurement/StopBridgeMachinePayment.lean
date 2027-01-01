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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineJoin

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

theorem Meter.fits_mono (h : r₁.fits S s) (hs : s ≤ t) : r₁.fits S t := by
  unfold fits at h ⊢
  split
  · rename_i hx
    rwa [ite_eq_left hx] at h
  rename_i hx
  rw [ite_eq_right hx] at h
  exact h.trans hs

theorem Deck.Policy.join_good (hu : U.Policy cap S true S) (hs : 0 ≤ S)
    (ha : weight u₀ = 1) : (U.join S u₀).Good cap S where
  credit := hs
  encode := complete_vec hu.init_complete ha
  payment z h := (hu.init_good z.1).payment z.2 h
  ready z h := ⟨inferInstanceAs (Nonempty Unit),((hu.init_good z.1).ready z.2 h).2⟩
  allowed z _ := by
    refine ⟨Or.inl rfl,?_,?_⟩
    · exact Nat.zero_le _
    simpa [Meter.left,Meter.fee,blank,edge] using hs
  decode z h := (hu.init_good z.1).decode z.2 h
  update z h y := Meter.fits_mono ((hu.init_good z.1).update z.2 h y) (hu.init_credit z.1)

omit [DecidableEq B] in
theorem Deck.join_entry (U : Deck D B) (S : ℝ) (a : Col B) (n : ℕ) (i : U.I)
    (x : (U.root i).X) (Q : Mat (D × ((U.root i).extra x).X))
    (J : Mat (D × D)) (b : Bool) :
    (Graph.union U.M).entry (U.join S a) n ⟨i,x⟩ Q J b =
      (U.M i).entry (U.root i) n x Q J b := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Graph.entry]
    by_cases hx : (U.root i).go x = true
    · have hy : (U.join S a).go ⟨i,x⟩ = true := hx
      rw [ite_eq_left hy,ite_eq_left hx]
      exact congrArg (· + Q.trace.re • tick 1)
        (sum_congr rfl fun y _ => Graph.union_eval U.M i n ((U.root i).next x y)
          (push ((U.root i).decode x y) (send J Q)) J b)
    have hy : ¬ (U.join S a).go ⟨i,x⟩ = true := hx
    rw [ite_eq_right hy,ite_eq_right hx]
    rfl

end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
