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

public import Papers.quantum_learning_and_measurement.StopBridgeMachinePayment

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

omit [DecidableEq B] in
theorem Deck.join_eval (U : Deck D B) (S : ℝ) (a : Col B) (n : ℕ)
    (J : Mat (D × D)) (b : Bool) :
    ((Graph.union U.M).attach (U.join S a)).eval n none (project (1:Col Unit)) J b =
      (∑ i, (U.M i).eval n (U.h i) (push (U.V i) (project a)) J b) := by
  refine ((Graph.union U.M).attach_eq (U.join S a) n (project (1:Col Unit)) J b).trans ?_
  change (∑ z : Σ i, (U.root i).X, (Graph.union U.M).entry (U.join S a) n z
    (push ((U.root z.1).encode z.2 * U.V z.1 * a) (project (1:Col Unit))) J b) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ ((U.M i).eval_eq n (U.h i) _ J b).symm
  refine sum_congr rfl fun x _ => ?_
  refine (U.join_entry S a n i x _ J b).trans ?_
  have he : push a (project (1:Col Unit)) = project a := by simp [push,project]
  have hg := push_mul ((U.root i).encode x * U.V i) a (project (1:Col Unit))
  rw [he,push_mul ((U.root i).encode x) (U.V i)] at hg
  exact congrArg (fun Q => (U.M i).entry (U.root i) n x Q J b) hg

theorem Panel.beginBlock (hs : 0 ≤ S) (ha : weight u₀ = 1)
    (h : Panel cap S true S n P₁) : Ticket cap S n (P₁ (project u₀)) := by
  obtain ⟨U,hU,hh⟩ := h
  refine ⟨Graph.union U.M,U.join S u₀,Graph.union_good hU.valid,hU.join_good hs ha,?_⟩
  intro m hm J hj b
  exact (U.join_eval S u₀ m J b).trans (hh m hm _ (Finite.outer_pos u₀) J hj b)

/-- `system` in the companion construction. -/
def system (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (cap : ℕ) (S : ℝ) :
    System D cap S where
  completeSet n := {v | Ticket cap S n v}
  openBlocks f s n := {v | Panel cap S f s n v}
  close := Ticket.close
  same := Ticket.same
  congr := Panel.congr
  beginBlock := Panel.beginBlock
  vacant _ := Panel.vacant
  read _ := Panel.read
  branch _ := Panel.branch
  call := Panel.call

theorem implement [Nonempty D] (h : Realized cap S n P₀ C₀) :
    Ticket cap S n (System.target P₀ C₀) := (system D cap S).realized h

end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
