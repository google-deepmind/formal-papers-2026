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

public import Papers.quantum_learning_and_measurement.StopBridgePrefixSum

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
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}
variable {f : ℕ → Ledger}

/-- Fields of `Stream` for the companion construction: `book`, `valid`, `halt`. -/
structure Stream (D : Type) [Fintype D] [DecidableEq D] where
  /-- `Stream.book` has type `Mat (D × D) → ℕ → Ledger`. -/
  book : Mat (D × D) → ℕ → Ledger
  /-- `Stream.valid` has type `∀ J, Channel J → Coherent (book J)`. -/
  valid : ∀ J, Channel J → Coherent (book J)
  /-- `Stream.halt` has type `Tendsto (done (book (choiOp 1))) atTop (𝓝 1)`. -/
  halt : Tendsto (done (book (choiOp 1))) atTop (𝓝 1)

namespace Stream

variable (T : Stream D)

/-- `law` in the companion construction. -/
def law : Stops D where
  mass J := ending (T.book J)
  pass J := permitted (T.book J)
  nonneg J hj := (T.valid J hj).nonnegative
  included J hj := (T.valid J hj).included
  summable J hj := (T.valid J hj).summable
  subprob J hj := (T.valid J hj).subprob
  certain := (T.valid _ (unitary_channel _ (by simp))).certain T.halt

theorem approval (n : ℕ) (J : Mat (D × D)) :
    T.law.approved n J = (T.book J n true).1 :=
  sum_delta (fun i => (T.book J i true).1) n

theorem charge (n : ℕ) (hj : Channel J) :
    T.law.charge n J = (T.book J n true).2 := (T.valid _ hj).sum_cost n

theorem rejection (hj : Channel J) :
    Tendsto (fun n => (T.book J n false).1) atTop (𝓝 (T.law.rejection J)) :=
  (T.valid _ hj).reject_limit

theorem reliable {A : Mat (D × D) → Prop} (hp : Physical A)
    (hr : ∀ J, A J → ∃ p, 1 - η ≤ p ∧ Tendsto (fun n => (T.book J n false).1) atTop (𝓝 p)) :
    T.law.Reliable A η := by
  intro J hj
  obtain ⟨p,he,ht⟩ := hr J hj
  exact he.trans_eq (tendsto_nhds_unique ht (T.rejection (hp _ hj)))

theorem sequential (h : ∀ n, ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
    (P : Mat B) (R : Reply D B n), Reduced cap S true S R ∧ P.PosSemidef ∧ P.trace = 1 ∧
      ∀ J, Channel J → R P (fun _ => J) = T.book J n true) (hS : 0 ≤ S) :
    T.law.Sequential cap S := by
  intro n
  obtain ⟨B,ib,db,P,R,hr,hp,ht,he⟩ := h n
  exact hr.emits hS hp ht (fun J hj => by rw [T.approval,T.charge _ hj,he _ hj])

end Stream
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
