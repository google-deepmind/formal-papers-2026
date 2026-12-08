/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.General20.Tensor
public import Papers.pisot.Pisot.AlgebraPrimitive
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

public section

namespace Papers.pisot.Pisot.General20

open Matrix
open scoped BigOperators

variable {ι τ R F : Type*} [Fintype ι] [Nonempty ι] [Fintype τ] [DecidableEq τ]
  [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Field F] [Algebra R F] [IsFractionRing R F]

/-- Pointwise application of a ring endomorphism followed by a matrix. -/
@[expose] def semilinearMatrix {m : Type*} [Fintype m] (α : R →+* R) (J : Matrix m m R)
    (B : m → R) : m → R := J.mulVec (fun j ↦ α (B j))

/-- Independent polynomial columns whose substituted columns return to their
fraction-field span supply an integral eigenvector in their tensor power. -/
theorem stable_columns_tensor_eigenline (α : R →+* R) (hα : Function.Injective α)
    (J : Matrix ι ι R) (B : Matrix ι τ R)
    (hind : LinearIndependent F (B.map (algebraMap R F)).col)
    (hclosed : ∀ a, ((J * B.map α).map (algebraMap R F)).col a ∈
      Submodule.span F (Set.range (B.map (algebraMap R F)).col)) :
    ∃ (Q : (τ → ι) → R) (c : R), Q ≠ 0 ∧
      ∀ i, semilinearMatrix α (tensorMatrix J) Q i = c * Q i := by
  classical
  let φ := algebraMap R F
  let BF := B.map φ
  let SF := (J * B.map α).map φ
  have hm (a : τ) : SF.col a ∈ LinearMap.range BF.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact hclosed a
  choose coefficients hcoeff using hm
  let H : Matrix τ τ F := Matrix.of fun i j ↦ coefficients j i
  have him : SF = BF * H := by
    ext i j
    exact (congrFun (hcoeff j) i).symm
  let P := minorArray B
  have hp : P ≠ 0 := by
    intro h
    apply minorArray_ne_zero_of_columns BF hind
    funext i
    change minorArray (B.map φ) i = 0
    rw [minorArray_map, show minorArray B i = 0 from congrFun h i, map_zero]
  let T := semilinearMatrix α (tensorMatrix (τ := τ) J)
  have hmP : minorArray (J * B.map α) = T P := by
    rw [minorArray_mul_left]
    apply congrArg (tensorMatrix J).mulVec
    funext i
    exact minorArray_map α B i
  have he (i : τ → ι) : φ (T P i) = H.det * φ (P i) := by
    calc
      φ (T P i) = minorArray SF i := by
        exact (congrArg φ (congrFun hmP i).symm).trans (minorArray_map φ _ i).symm
      _ = H.det * φ (P i) := by
        rw [him, minorArray_mul_right]
        exact congrArg (fun y ↦ H.det * y) (minorArray_map φ B i)
  have hs (d : R) (X : (τ → ι) → R) (i : τ → ι) :
      T (fun j ↦ d * X j) i = α d * T X i := by
    change (∑ j, tensorMatrix J i j * α (d * X j)) = α d * ∑ j, tensorMatrix J i j * α (X j)
    simp only [map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨_,Q,c,_,hQ,_,_,heq⟩ :=
    Algebra.primitive_semilinear_eigenvector α hα T hs P hp H.det he
  exact ⟨Q,c,hQ,heq⟩

end Papers.pisot.Pisot.General20
