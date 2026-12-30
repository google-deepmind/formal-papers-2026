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

public import Papers.quantum_learning_and_measurement.StopBridgeTreeWords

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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
variable {F : Flow D B Y} {S' : ℝ} {fresh : Bool} {cap : ℕ}

/-- `amplification` is given by `exp (3*S/(dim D*R))`. -/
def amplification (D : Type) [Fintype D] (R S : ℝ) := exp (3*S/(dim D*R))

/-- `price` is given by `(1+R) * ‖z-1‖^2 / dim D`. -/
def price (D : Type) [Fintype D] (R : ℝ) (z : ℂ) := (1+R) * ‖z-1‖^2 / dim D

/-- `reserve` is given by `1 + 3*S/dim D`. -/
def reserve (D : Type) [Fintype D] (S : ℝ) := 1 + 3*S/dim D

/-- `blockRate` is given by `3*exp 1 * (1+S/dim D) / dim D`. -/
def blockRate (D : Type) [Fintype D] (S : ℝ) := 3*exp 1 * (1+S/dim D) / dim D

omit [DecidableEq B] [DecidableEq D] in
theorem gamma_edge [Nonempty D] (hb : 2 ≤ Fintype.card B) :
    gamma B D ≤ 3 * edge B D false / dim D := by
  have hd := dim_pos (n:=D)
  have hb' : 2 ≤ dim B := by unfold dim;exact_mod_cast hb
  rw [edge,ite_eq_right (by decide),Nat.cast_min,Nat.cast_sub (by omega),Nat.cast_one]
  change min 1 ((dim B+1)/(dim D+1)) ≤ 3*min (dim B-1) (dim D)/dim D
  rcases le_total (dim B-1) (dim D) with h | h
  · rw [min_eq_left h]
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') hd.le]
  · rw [min_eq_right h]
    refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hd]
    linarith

theorem amplification_pos (D : Type) [Fintype D] (R S : ℝ) : 0 < amplification D R S :=
  exp_pos _

theorem amplification_one (D : Type) [Fintype D] (hR : 0 < R) (hS : 0 ≤ S) :
    1 ≤ amplification D R S := by
  rw [amplification,one_le_exp_iff]
  unfold dim
  positivity

theorem price_nonneg (D : Type) [Fintype D] (hR : 0 < R) (z : ℂ) : 0 ≤ price D R z := by
  unfold price dim
  positivity

theorem reserve_pos (D : Type) [Fintype D] (hS : 0 ≤ S) : 0 < reserve D S := by
  unfold reserve dim
  positivity

theorem blockRate_nonneg (D : Type) [Fintype D] (hS : 0 ≤ S) : 0 ≤ blockRate D S := by
  unfold blockRate dim
  positivity

theorem amplification_mul (D : Type) [Fintype D] (R S c : ℝ) :
    amplification D R (S-c) * amplification D R c = amplification D R S := by
  rw [amplification,amplification,amplification,← exp_add]
  congr 1
  ring

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
