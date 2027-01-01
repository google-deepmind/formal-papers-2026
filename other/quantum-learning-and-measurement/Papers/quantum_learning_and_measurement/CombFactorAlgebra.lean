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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Causal factorization of a single quantum turn

Port histories are ordered newest first. A factor has one row per history
and one column per possible value of the device's private memory. The
latest output can be traced out by moving it to the column index.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix Kronecker

variable {A B D H I R S : Type}

/-- Send an input wire through unchanged and act on the second wire. -/
def carry (A : Type) [DecidableEq A] (M : Matrix H R ℂ) :
    Matrix (A × H) (A × R) ℂ := (1 : Matrix A A ℂ) ⊗ₖ M

theorem carry_mul (A : Type) [Fintype A] [DecidableEq A] [Fintype R]
    (M : Matrix H R ℂ) (N : Matrix R S ℂ) :
    carry A M * carry A N = carry A (M * N) := by
  rw [carry, carry, carry, ← mul_kronecker_mul, Matrix.one_mul]

theorem carry_adjoint (A : Type) [DecidableEq A] (M : Matrix H R ℂ) :
    (carry A M)ᴴ = carry A Mᴴ := by
  rw [carry, carry, conjTranspose_kronecker, conjTranspose_one]

theorem carry_one (A H : Type) [DecidableEq A] [DecidableEq H] :
    carry A (1 : Matrix H H ℂ) = 1 := one_kronecker_one

/-- Move the newest output from the history into the environment. -/
def regroup (V : Matrix (B × I) D ℂ) : Matrix I (B × D) ℂ :=
  of fun i bd => V (bd.1, i) bd.2

/-- Move the output index from the environment back to the history. -/
def ungroup (W : Matrix I (B × D) ℂ) : Matrix (B × I) D ℂ :=
  of fun bi d => W bi.2 (bi.1, d)

theorem regroup_ungroup (W : Matrix I (B × D) ℂ) : regroup (ungroup W) = W := rfl
theorem ungroup_regroup (V : Matrix (B × I) D ℂ) : ungroup (regroup V) = V := rfl

/-- Partial trace on the newest output register. -/
def traceOut [Fintype B] (J : Matrix (B × I) (B × I) ℂ) : Matrix I I ℂ :=
  of fun i j => ∑ b, J (b, i) (b, j)

theorem regroup_gram [Fintype B] [Fintype D] (V : Matrix (B × I) D ℂ) :
    regroup V * (regroup V)ᴴ = traceOut (V * Vᴴ) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- The columns of the update matrix are orthonormal. -/
def Isometric [Fintype B] [DecidableEq A] (U : Matrix B A ℂ) : Prop :=
  Uᴴ * U = 1

theorem isometric_transpose [Fintype B] [DecidableEq A] (M : Matrix A B ℂ) :
    Isometric Mᵀ ↔ M * Mᴴ = 1 := by
  unfold Isometric
  rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
    transpose_eq_one]

section Turn
variable [Fintype A] [DecidableEq A]

/-- Memory update, with domain new input times old memory, codomain
current output times new memory. The history is never fed to the device. -/
def turn [Fintype H] [DecidableEq H] (W : Matrix H H ℂ)
    (V : Matrix (B × A × H) D ℂ) : Matrix (B × D) (A × H) ℂ :=
  (carry A W⁻¹ * regroup V)ᵀ

/-- Compose the old purified response with the local memory update. -/
def assemble [Fintype R] (W : Matrix H R ℂ) (U : Matrix (B × D) (A × R) ℂ) :
    Matrix (B × A × H) D ℂ := ungroup (carry A W * Uᵀ)

theorem assemble_apply [Fintype R] (W : Matrix H R ℂ)
    (U : Matrix (B × D) (A × R) ℂ) (b : B) (a : A) (h : H) (d : D) :
    assemble W U (b, a, h) d = ∑ r, W h r * U (b, d) (a, r) := by
  simp only [assemble, ungroup, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    carry, kronecker_apply, Matrix.one_apply, transpose_apply]
  simp

theorem assemble_turn [Fintype H] [DecidableEq H] (W : Matrix H H ℂ)
    (V : Matrix (B × A × H) D ℂ) (hw : IsUnit W.det) :
    assemble W (turn W V) = V := by
  rw [assemble, turn, transpose_transpose, ← Matrix.mul_assoc, carry_mul,
    mul_nonsing_inv W hw, carry_one, Matrix.one_mul, ungroup_regroup]

theorem turn_isometric [Fintype H] [DecidableEq H] [Fintype B] [Fintype D]
    (W : Matrix H H ℂ) (V : Matrix (B × A × H) D ℂ) (hw : IsUnit W.det)
    (hcausal : traceOut (V * Vᴴ) = carry A (W * Wᴴ)) :
    Isometric (turn W V) := by
  rw [turn, isometric_transpose, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (regroup V), regroup_gram, hcausal, carry_adjoint,
    ← Matrix.mul_assoc, carry_mul, carry_mul, ← Matrix.mul_assoc,
    nonsing_inv_mul W hw, Matrix.one_mul, ← conjTranspose_mul, nonsing_inv_mul W hw,
    conjTranspose_one, carry_one]

/-- Conversely, an arbitrary isometric update has the deterministic
partial trace, even for rectangular or singular incoming factors. -/
theorem assemble_causal [Fintype R] [DecidableEq R]
    [Fintype B] [Fintype D] (W : Matrix H R ℂ) (U : Matrix (B × D) (A × R) ℂ)
    (hU : Isometric U) :
    traceOut (assemble W U * (assemble W U)ᴴ) = carry A (W * Wᴴ) := by
  have hu : Uᵀ * Uᵀᴴ = 1 := (isometric_transpose Uᵀ).mp (by
    rw [transpose_transpose]
    exact hU)
  rw [← regroup_gram, assemble, regroup_ungroup, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul, carry_adjoint, carry_mul]

end Turn
end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
