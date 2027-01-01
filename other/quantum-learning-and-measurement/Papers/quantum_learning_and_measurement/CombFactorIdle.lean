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

public import Papers.quantum_learning_and_measurement.CombFactorCascade

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Leaving a spectator register untouched

Input and output coordinates may be permuted. The spectator index is
carried unchanged by the transfer, and the charges sum over its columns.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {A B E : Type} [Fintype A] [Fintype B]

open scoped Kronecker
variable {I O F : Type}

/-- `columnSlice` is given by `WithLp.toLp 2 fun a => x (i.symm (f,a))`. -/
def columnSlice (i : I ≃ F × A) (x : Ket I) (f : F) : Ket A :=
  WithLp.toLp 2 fun a => x (i.symm (f,a))

/-- `withIdle` is given by `(carry F M).submatrix o i`. -/
def withIdle [DecidableEq F] (i : I ≃ F × A) (o : O ≃ F × B) (M : Matrix B A ℂ) :
    Matrix O I ℂ := (carry F M).submatrix o i

variable [Fintype I] [Fintype O] [Fintype F]

theorem slice_norm (i : I ≃ F × A) (x : Ket I) :
    ‖x‖^2 = ∑ f, ‖columnSlice i x f‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp i.symm, Fintype.sum_prod_type]
  simp only [columnSlice, EuclideanSpace.norm_sq_eq]

theorem potential_slice (i : I ≃ F × A) (x r : Ket I) (y : ℝ) :
    potential y x r = ∑ f, potential y (columnSlice i x f) (columnSlice i r f) := by
  have he (f : F) : columnSlice i (x-r) f = columnSlice i x f - columnSlice i r f := rfl
  rw [potential, slice_norm i, slice_norm i, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
  simp only [he, potential]

variable [DecidableEq F]

omit [Fintype B] [Fintype O] in
omit [Fintype F] in
theorem act_withIdle [Finite F] (i : I ≃ F × A) (o : O ≃ F × B) (M : Matrix B A ℂ) (v : Ket I) (f :
    F) :
    columnSlice o (act (withIdle i o M) v) f = act M (columnSlice i v f) := by
  let _ := Fintype.ofFinite F
  apply PiLp.ext
  intro b
  change ((withIdle i o M) *ᵥ v.ofLp) (o.symm (f,b)) =
    (M *ᵥ (columnSlice i v f).ofLp) b
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp i.symm, Fintype.sum_prod_type]
  simp [withIdle, carry, Matrix.one_apply, Matrix.mulVec,
    dotProduct, columnSlice]

/-- `Update.idle` in leaving a spectator register untouched. -/
def Update.idle (u : Update A B) (i : I ≃ F × A) (o : O ≃ F × B) : Update I O where
  active z := withIdle i o (u.active z)
  rest := withIdle i o u.rest
  charge v := ∑ f, u.charge (columnSlice i v f)

variable [DecidableEq A] [DecidableEq I]

omit [Fintype A] [Fintype I] in
omit [Fintype F] in
theorem Isometric.withIdle [Finite F] {M : Matrix B A ℂ} (h : Isometric M) (i : I ≃ F × A) (o : O ≃
    F × B) :
    Isometric (CombFactor.withIdle i o M) := by
  let _ := Fintype.ofFinite F
  rw [Isometric, CombFactor.withIdle, conjTranspose_submatrix, submatrix_mul_equiv,
    carry_adjoint, carry_mul, h, carry_one, submatrix_one_equiv]

theorem Update.Valid.idle {u : Update A B} (h : u.Valid)
    (i : I ≃ F × A) (o : O ≃ F × B) :
    (u.idle i o).Valid := by
  have hh (a : O) (b : I) :
      Radial (fun z => (u.idle i o).active z a b) ((u.idle i o).rest a b) := by
    simp only [Update.idle, withIdle, submatrix_apply, carry]
    exact (Radial.const _).mul ⟨h.regular _ _, h.radial _ _⟩
  refine ⟨fun a b => (hh a b).regular, fun a b => (hh a b).limit,
    fun x => (h.isometry x).withIdle i o, h.reference.withIdle i o, ?_⟩
  intro x r y hy
  rw [potential_slice o, potential_slice i]
  simp only [Update.idle, act_withIdle, ← sum_add_distrib]
  exact sum_le_sum (fun _ _ => h.estimate _ _ _ hy)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
