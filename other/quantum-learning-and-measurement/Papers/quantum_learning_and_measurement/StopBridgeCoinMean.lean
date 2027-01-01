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

public import Papers.quantum_learning_and_measurement.StopBridgeCoinWire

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

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}

variable {perfect : Bool}

namespace Coin
variable {R₀ : Run D X} {T₀ : X → ℝ}


/-- `decision` is given by `test s t u.1 u.2`. -/
def decision (s : X → ℝ) (t : Y → ℝ) (u : Σ i, index X Y i) := test s t u.1 u.2

omit [Fintype X] [Fintype Y] in
theorem admissible (hs : ∀ x, T₀ x ∈ Set.Icc (0 : ℝ) 1) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) :
    ∀ u, decision T₀ T u ∈ Set.Icc (0:ℝ) 1 := by
  rintro ⟨i,u⟩
  cases i
  · exact hs u
  · exact ht u

omit [Fintype X] [Fintype Y] [Fintype D] [DecidableEq D] in
theorem length (hx : ∀ x, R₀.length x ≤ n) (hy : ∀ y, U.length y ≤ n) (p : ℝ) :
    ∀ u, (mix p R₀ U).length u ≤ n := by
  rintro ⟨i,u⟩
  cases i
  · exact (Nat.zero_add _).trans_le (hx u)
  · exact (Nat.zero_add _).trans_le (hy u)

omit [Fintype D] [DecidableEq D] in
theorem acceptance (hp : p ∈ Set.Icc (0 : ℝ) 1) (J : Mat (D × D)) :
    accept ((mix p R₀ U).output J) (decision T₀ T) =
      p * accept (U.output J) T + (1-p) * accept (R₀.output J) T₀ := by
  rw [accept,accept,accept,Fintype.sum_sigma,Fintype.sum_bool,Finset.mul_sum,Finset.mul_sum]
  simp only [mix,Run.thenDo,path,distribution hp,decision,choose,test,↓reduceIte,
    Bool.false_eq_true,mul_assoc]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem mean (hp : p ∈ Set.Icc (0 : ℝ) 1) (J : Mat (D × D)) :
    costOn (mix p R₀ U) J = p * costOn U J + (1-p) * costOn R₀ J := by
  rw [costOn,costOn,costOn,Fintype.sum_sigma,Fintype.sum_bool,Finset.mul_sum,Finset.mul_sum]
  simp only [mix,Run.thenDo,path,distribution hp,choose,↓reduceIte,Bool.false_eq_true,mul_assoc]
  change (∑ y : Y, p * (U.output J y * ((0 + U.length y : ℕ):ℝ))) +
    (∑ x : X, (1-p) * (R₀.output J x * ((0 + R₀.length x : ℕ):ℝ))) = _
  simp only [Nat.zero_add]

end Coin
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
