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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedHomogeneous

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

namespace Atomic
variable {Y Z : Type} [Fintype Y] [Fintype Z]
  [DecidableEq Y] [DecidableEq Z]

variable {X : Type} [Fintype X] {label : X → I}
  {W₀ : ∀ x, Matrix (C (label x)).X B.X ℂ}


theorem erase_complete (B : Register) (i : I) (u : (C i).X) :
    Complete (fun j : B.X => Matrix.single u j (1:ℂ)) := by
  simp only [Complete,Matrix.conjTranspose_single,Matrix.single_mul_single_same,star_one,
    one_mul,Matrix.sum_single_one]

/-- `erase` is given by `read (fun _ : B.X => i) (fun j => Matrix.single u j (1:ℂ))
(erase_complete B i u)`. -/
def erase (B : Register) (i : I) (u : (C i).X) : Readout B C :=
  read (fun _ : B.X => i) (fun j => Matrix.single u j (1:ℂ)) (erase_complete B i u)

theorem erase_recorded (i : I) (u : (C i).X)
    (G : ∀ x, Reply D ((erase B i u).output x).X n) :
    (erase B i u).operation.Recorded G :=
  recorded (C:=C) (B:=B) (label:=fun _ : B.X => i)
    (W₀:=fun j => Matrix.single u j (1:ℂ)) (erase_complete B i u) G

theorem rotate_complete {R : Mat Y} (hr : Rᴴ * R = 1)
    {L : X → Type} [∀ x, Fintype (L x)] {V : ∀ x, Matrix (L x) Y ℂ} (hv : Complete V) :
    Complete (fun x => V x * R) := by
  rw [Complete] at hv ⊢
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [← Finset.mul_sum,show (∑ x, (V x)ᴴ * (V x * R)) =
      (∑ x, (V x)ᴴ * V x) * R by rw [Finset.sum_mul]; simp only [Matrix.mul_assoc],
    hv,Matrix.one_mul,hr]

end Atomic
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
