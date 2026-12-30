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

public import Papers.quantum_learning_and_measurement.StopBridgeFlagDecode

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

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}


/-- `advance` is given by `Operation.pass (readout r V (resets D i)) (send J (push (prepare r V)
ρ))`. -/
def advance (r : Ket D) (V : Matrix D A ℂ) (i : A) (J : Mat (D × D)) (ρ : Mat (Lab A)) :=
  Operation.pass (readout r V (resets D i)) (send J (push (prepare r V) ρ))

theorem advance_eq (K : I → Mat D) (r : Ket D) (V : Matrix D A ℂ) (i : A) :
    advance r V i (∑ j, choiOp (K j)) = oneCall K r V (resets D i) := by
  funext ρ
  unfold advance readout
  rw [send_flag,decode_after_wire]
  rfl

/-- `runPrice` is given by `n * Q`. -/
def runPrice (Q : ℝ) (n : ℕ) : ℝ := n * Q

theorem runPrice_nonneg (h : 0 ≤ Q) (n : ℕ) : 0 ≤ runPrice Q n :=
  mul_nonneg (Nat.cast_nonneg _) h

theorem runPrice_pay (hq : 0 ≤ Q) (n : ℕ) {d : ℝ} (hd : d ≤ Q) :
    0 ≤ runPrice Q (n+1) - d ∧ runPrice Q n ≤ runPrice Q (n+1) - d := by
  have hh : runPrice Q n ≤ runPrice Q (n+1) - d := by
    simp only [runPrice,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith
  exact ⟨(runPrice_nonneg hq n).trans hh,hh⟩

theorem lab_levels (A : Type) [Fintype A] : Fintype.card (Lab A) = Fintype.card A + 1 := by
  simp [Lab,add_comm]

omit [DecidableEq D] [DecidableEq A] in
theorem lab_cut [Nonempty A] (hk : Fintype.card A = k) :
    2 ≤ Fintype.card (Lab A) ∧ edge (Lab A) D false ≤ k ∧ fee (Lab A) false = bits (k+1) := by
  have h := Fintype.card_pos (α := A)
  rw [lab_levels,edge,fee,lab_levels]
  simp only [Bool.false_eq_true,ite_false]
  exact ⟨by omega,by omega,by rw [hk]⟩

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
