/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
   Registered source snapshot at caiusfolkerts/cubical_lower_bound,
   99eebcc7ea45b1bc2638160db1100941a4ff77a9.
-/

public import Papers.arxiv_2612_40165.Rigidity.GenericRank

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Explicit polynomial certificates for simultaneous generic rank

The witnesses are nonzero polynomials. Every parameter choice outside
their zero sets satisfies all requested rank conditions, giving the
precise algebraic meaning of "for generic parameters".
-/

namespace Cubical

open Matrix

/-- A polynomial matrix that has one injective specialization has a
nonzero Gram-determinant polynomial. -/
theorem gramPolynomial_ne_zero
    {σ R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C (MvPolynomial σ ℝ))
    (hA : ∃ x : σ → ℝ, Function.Injective (evalMatrix A x).mulVec) :
    (Aᵀ * A).det ≠ 0 := by
  intro hzero
  obtain ⟨x, hx⟩ := hA
  have hne := (gram_det_ne_zero_iff (evalMatrix A x)).mpr hx
  rw [← eval_gram_det, hzero, map_zero] at hne
  exact hne rfl

/-- A single nonzero polynomial certifies every rank condition in two
finite families, without identifying their row or column index types. -/
theorem simultaneous_injective_certificate_pair
    {σ J K : Type*} [Finite J] [Finite K]
    {R C : J → Type*} {S D : K → Type*}
    [∀ j, Finite (R j)] [∀ j, Fintype (C j)]
    [∀ k, Finite (S k)] [∀ k, Fintype (D k)]
    (A : ∀ j, Matrix (R j) (C j) (MvPolynomial σ ℝ))
    (B : ∀ k, Matrix (S k) (D k) (MvPolynomial σ ℝ))
    (hA : ∀ j, ∃ x : σ → ℝ, Function.Injective (evalMatrix (A j) x).mulVec)
    (hB : ∀ k, ∃ x : σ → ℝ, Function.Injective (evalMatrix (B k) x).mulVec) :
    ∃ P : MvPolynomial σ ℝ, P ≠ 0 ∧ ∀ x : σ → ℝ, MvPolynomial.eval x P ≠ 0 →
      (∀ j, Function.Injective (evalMatrix (A j) x).mulVec) ∧
      (∀ k, Function.Injective (evalMatrix (B k) x).mulVec) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let : Fintype K := Fintype.ofFinite K
  let : ∀ j, Fintype (R j) := fun j => Fintype.ofFinite (R j)
  let : ∀ k, Fintype (S k) := fun k => Fintype.ofFinite (S k)
  let P := (∏ j, ((A j)ᵀ * A j).det) * (∏ k, ((B k)ᵀ * B k).det)
  have hP : P ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ => gramPolynomial_ne_zero (A j) (hA j))
    (Finset.prod_ne_zero_iff.mpr fun k _ => gramPolynomial_ne_zero (B k) (hB k))
  refine ⟨P, hP, ?_⟩
  intro x hx
  change MvPolynomial.eval x
    ((∏ j, ((A j)ᵀ * A j).det) * (∏ k, ((B k)ᵀ * B k).det)) ≠ 0 at hx
  rw [map_mul, mul_ne_zero_iff, map_prod, map_prod] at hx
  constructor
  · intro j
    apply (gram_det_ne_zero_iff _).mp
    rw [← eval_gram_det]
    exact Finset.prod_ne_zero_iff.mp hx.1 j (Finset.mem_univ j)
  · intro k
    apply (gram_det_ne_zero_iff _).mp
    rw [← eval_gram_det]
    exact Finset.prod_ne_zero_iff.mp hx.2 k (Finset.mem_univ k)

end Cubical

end Papers.arxiv_2612_40165
