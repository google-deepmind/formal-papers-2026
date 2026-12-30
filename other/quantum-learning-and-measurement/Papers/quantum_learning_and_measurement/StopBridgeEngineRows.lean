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

public import Papers.quantum_learning_and_measurement.StopBridgeEngineAdaptive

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



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}


/-- `rows` is given by `Matrix.of fun _ i => M y i`. -/
def rows (M : Matrix Y B ℂ) (y : Y) : Matrix Unit B ℂ :=
  Matrix.of fun _ i => M y i

omit [Fintype B] in
theorem rows_complete (hm : M'ᴴ * M' = 1) : Complete (rows M') := by
  rw [Complete,← hm]
  ext i j : 1
  simp [Matrix.sum_apply,Matrix.mul_apply,rows]

omit [DecidableEq B] [Fintype Y] in
theorem trace_row (M : Matrix Y B ℂ) (P : Mat B) (y : Y) :
    (push (rows M y) P).trace = push M P y y := by
  simp [trace,diag_apply,push,rows,Matrix.mul_apply]

omit [DecidableEq E] [DecidableEq C] [DecidableEq B] [Fintype C] in
theorem push_mul (U : Matrix C B ℂ) (V : Matrix B E ℂ) (P : Mat E) :
    push (U*V) P = push U (push V P) := by
  simp only [push,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq B] in
theorem columns_complete (h : weight u₀ = 1) : u₀ᴴ * u₀ = 1 := by
  ext ⟨⟩ ⟨⟩ : 1
  rw [one_apply_eq]
  exact (pair_self _).trans (by simp [h])

omit [DecidableEq B] [Fintype B] in
theorem push_column (a : Col B) (X : Mat Unit) :
    push a X = X.trace • project a := by
  ext i j : 1
  simp [push,Matrix.mul_apply,trace,diag_apply,project]
  ring

variable {W' : ∀ i, Y' i → Type} [∀ i z, Fintype (W' i z)]
  {R : ∀ i z, Matrix (W' i z) (L' i) ℂ}

omit [Fintype B] in
theorem complete_compose (hv : Complete V) (hr : ∀ i, Complete (R i)) :
    Complete (fun z : Σ i, Y' i => R z.1 z.2 * V z.1) := by
  rw [Complete,Fintype.sum_sigma]
  refine Eq.trans ?_ hv
  refine sum_congr rfl fun i _ => ?_
  have hh : ∑ z, (R i z)ᴴ * R i z = 1 := hr i
  calc
    _ = (V i)ᴴ * (∑ z, (R i z)ᴴ * R i z) * V i := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      refine sum_congr rfl fun z _ => ?_
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hh,Matrix.mul_one]

end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
