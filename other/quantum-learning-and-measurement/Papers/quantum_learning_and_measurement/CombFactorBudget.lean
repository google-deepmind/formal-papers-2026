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

public import Papers.quantum_learning_and_measurement.CombFactorExposure
public import Papers.quantum_learning_and_measurement.CombFactorCharge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Telescoping the energy for entangled inputs

The matrix potential is a sum over the spectator register. The tester
isometry and the regrouping of output wires preserve that sum exactly.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {A B E : Type} [Fintype A] [Fintype B]

variable [Fintype E]

/-- `arrayPotential` is given by `y * (overlap (X - Y) (X - Y)).re - (y/2) * (overlap X X).re`. -/
def arrayPotential (y : ℝ) (X Y : Matrix A E ℂ) : ℝ :=
  y * (overlap (X - Y) (X - Y)).re - (y/2) * (overlap X X).re

theorem overlap_re (X : Matrix A E ℂ) :
    (overlap X X).re = ∑ i, ‖ketColumn X i‖^2 := by
  rw [← column_norms, Complex.ofReal_re]

theorem overlap_nonneg (X : Matrix A E ℂ) : 0 ≤ (overlap X X).re := by
  rw [overlap_re]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

theorem arrayPotential_sum (y : ℝ) (X Y : Matrix A E ℂ) :
    arrayPotential y X Y = ∑ i, potential y (ketColumn X i) (ketColumn Y i) := by
  have he : ∀ i, ketColumn (X - Y) i = ketColumn X i - ketColumn Y i := fun _ => rfl
  simp only [arrayPotential, overlap_re, he, Finset.mul_sum, ← sum_sub_distrib, potential]

theorem arrayPotential_transpose (y : ℝ) (X Y : Matrix A E ℂ) :
    arrayPotential y Xᵀ Yᵀ = arrayPotential y X Y := by
  rw [arrayPotential, ← transpose_sub, overlap_transpose, overlap_transpose, arrayPotential]

theorem arrayPotential_ungroup (y : ℝ) (X Y : Matrix A (B × E) ℂ) :
    arrayPotential y (ungroup X) (ungroup Y) = arrayPotential y X Y := by
  have he : ungroup X - ungroup Y = ungroup (X-Y) := rfl
  rw [arrayPotential, he, overlap_ungroup, overlap_ungroup, arrayPotential]

variable {G R D : Type} [Fintype G] [Fintype R] [Fintype D]

omit [Fintype B] [Fintype D] in
theorem arrayPotential_incoming [DecidableEq G] (y : ℝ) (X Y : Matrix G R ℂ)
    (T : Matrix (A × E) G ℂ) (ht : Isometric T) :
    arrayPotential y (incoming T X) (incoming T Y) = arrayPotential y X Y := by
  have he : incoming T X - incoming T Y = incoming T (X-Y) := by
    rw [incoming, incoming, incoming, Matrix.mul_sub]
    rfl
  rw [arrayPotential, he, overlap_incoming T ht, overlap_incoming T ht, arrayPotential]

theorem Update.Valid.iterate [DecidableEq A] {u : Update A B} (h : u.Valid)
    (X Y : Matrix A E ℂ) {y : ℝ} (hy : 0 < y) :
    arrayPotential y (u.active y * X) (u.rest * Y) ≤
      arrayPotential y X Y + ∑ i, u.charge (ketColumn Y i) := by
  rw [arrayPotential_sum, arrayPotential_sum, ← sum_add_distrib]
  exact sum_le_sum (fun i _ => h.estimate (ketColumn X i) (ketColumn Y i) y hy)

theorem interaction_budget [DecidableEq A] [DecidableEq R] [DecidableEq G]
    {u : Update (A × R) (B × D)} (h : u.Valid)
    (T : Matrix (A × E) G ℂ) (ht : Isometric T) (X Y : Matrix G R ℂ) {y : ℝ} (hy : 0 < y) :
    arrayPotential y (interact (u.active y) T X) (interact u.rest T Y) ≤
      arrayPotential y X Y + ∑ i, u.charge (ketColumn (incoming T Y) i) := by
  rw [interact, interact, arrayPotential_ungroup, arrayPotential_transpose,
    ← arrayPotential_incoming y X Y T ht]
  exact h.iterate _ _ hy

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
