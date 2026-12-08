/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.General20.Tensor
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

namespace Papers.pisot.Pisot.General20

open Matrix Polynomial
open scoped BigOperators

variable {ι τ L : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field L]

theorem tensor_eigenvalue_of_diagonalization
    (M P : Matrix ι ι L) (hp : IsUnit P) (z : ι → L) (hmp : M * P = P * diagonal z)
    (v : (τ → ι) → L) (hv : v ≠ 0) (s : L)
    (he : (tensorMatrix M).mulVec v = s • v) :
    ∃ t : τ → ι, s = ∏ a, z (t a) := by
  classical
  obtain ⟨u,hu⟩ := hp
  let Q : Matrix ι ι L := ↑(u⁻¹)
  have hqp : Q * P = 1 := by rw [← hu]; exact u.inv_mul
  have hpq : P * Q = 1 := by rw [← hu]; exact u.mul_inv
  let T := fun A : Matrix ι ι L ↦ tensorMatrix (τ := τ) A
  have hq : Q * M = diagonal z * Q := calc
    Q * M = Q * (M * P) * Q := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ P Q, hpq, Matrix.mul_one]
    _ = diagonal z * Q := by rw [hmp, ← Matrix.mul_assoc Q, hqp, Matrix.one_mul]
  have hqm : T Q * T M = diagonal (fun i : τ → ι ↦ ∏ a, z (i a)) * T Q := by
    dsimp [T]
    rw [← tensorMatrix_mul, hq, tensorMatrix_mul, tensorMatrix_diagonal]
  let w := (T Q).mulVec v
  have hw : w ≠ 0 := by
    intro hw
    apply hv
    have h : (T P).mulVec w = v := by
      dsimp [w,T]
      rw [Matrix.mulVec_mulVec, ← tensorMatrix_mul, hpq, tensorMatrix_one, Matrix.one_mulVec]
    rw [← h, hw, Matrix.mulVec_zero]
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hw
  refine ⟨t, ?_⟩
  have hdiag : (diagonal (fun i : τ → ι ↦ ∏ a, z (i a))).mulVec w = s • w := by
    change (diagonal _).mulVec ((T Q).mulVec v) = s • (T Q).mulVec v
    rw [Matrix.mulVec_mulVec, ← hqm, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]
  have ht' := congrFun hdiag t
  change _ = s * w t at ht'
  have hprod : (∏ a, z (t a)) * w t = s * w t := by
    simpa [Matrix.mulVec_diagonal] using ht'
  exact (mul_right_cancel₀ ht hprod).symm

/-- For a rational matrix with irreducible characteristic polynomial, a tensor
eigenvalue is a product of characteristic roots, with repetitions allowed. -/
theorem tensor_eigenvalue_of_irreducible [CharZero L] [IsAlgClosed L]
    (M : Matrix ι ι ℚ) (hirr : Irreducible M.charpoly)
    (v : (τ → ι) → L) (hv : v ≠ 0) (s : L)
    (he : (tensorMatrix (M.map (algebraMap ℚ L))).mulVec v = s • v) :
    ∃ z : τ → L, (∀ a, aeval (z a) M.charpoly = 0) ∧ s = ∏ a, z a := by
  classical
  let roots := M.charpoly.rootSet L
  have hcard : Fintype.card roots = Fintype.card ι :=
    (Polynomial.card_rootSet_eq_natDegree hirr.separable
      (IsAlgClosed.splits (M.charpoly.map (algebraMap ℚ L)))).trans
      (Matrix.charpoly_natDegree_eq_dim M)
  let e : ι ≃ roots := Fintype.equivOfCardEq hcard.symm
  let z (i : ι) : L := (e i).val
  have hz (i : ι) : aeval (z i) M.charpoly = 0 :=
    aeval_eq_zero_of_mem_rootSet (e i).property
  let A := M.map (algebraMap ℚ L)
  have hh (i : ι) : Module.End.HasEigenvalue A.mulVecLin (z i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    dsimp [A]
    rw [Matrix.charpoly_map]
    change Polynomial.eval (z i) (M.charpoly.map (algebraMap ℚ L)) = 0
    rw [Polynomial.eval_map_algebraMap, hz]
  choose b hb using fun i ↦ (hh i).exists_hasEigenvector
  have hind : LinearIndependent L b :=
    Module.End.eigenvectors_linearIndependent' A.mulVecLin z
      (Subtype.val_injective.comp e.injective) b hb
  let P : Matrix ι ι L := Matrix.of fun i j ↦ b j i
  have hp : IsUnit P := Matrix.mulVec_injective_iff_isUnit.mp
    (Matrix.mulVec_injective_iff.mpr hind)
  have hm : A * P = P * diagonal z := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (Module.End.mem_eigenspace_iff.mp (hb j).1) i
    simpa only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (z j)] using h
  obtain ⟨t, ht⟩ := tensor_eigenvalue_of_diagonalization A P hp z hm v hv s he
  exact ⟨fun a ↦ z (t a), fun a ↦ hz (t a), ht⟩

end Papers.pisot.Pisot.General20
