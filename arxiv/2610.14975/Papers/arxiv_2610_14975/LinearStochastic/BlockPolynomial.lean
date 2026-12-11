module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.AlgebraCoordinates
import Mathlib.Algebra.MvPolynomial.Eval

namespace Papers.arxiv_2610_14975

public section


/-! Every literal recursively constructed matrix entry is a polynomial in
exactly the original finite coefficient entries. Evaluation yields the actual
paper matrices, including the final ordered Fin-indexed flattening. -/
noncomputable section
namespace LinearStochastic.BlockPolynomial
open scoped _root_.BigOperators
open MvPolynomial Coordinates
variable {n r m : ℕ} {σ : Type*}

/-- The pair of polynomial block matrices at recursion depth k, starting with the transposed
control drift and the transposed control diffusion blocks. -/
@[expose]
def pair (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ))
    (B : Matrix (Fin n) (Fin r) (MvPolynomial σ ℝ))
    (C : Fin m → Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ))
    (D : Fin m → Matrix (Fin n) (Fin r) (MvPolynomial σ ℝ)) :
    (k : ℕ) → Matrix (RowIndex r m k) (Fin n) (MvPolynomial σ ℝ) ×
      Matrix (RowIndex r m k) (AuxIndex n m k) (MvPolynomial σ ℝ)
  | 0 => (B.transpose, fun i j => D j.1 j.2 i)
  | k+1 =>
    let p := pair A B C D k
    (Matrix.fromRows B.transpose (Matrix.fromRows 0 (p.1*A.transpose)),
      Matrix.fromRows
        (Matrix.fromCols (fun i j => D j.1 j.2 i) (Matrix.fromCols 0 0))
        (Matrix.fromRows
          (Matrix.fromCols ((1 : Matrix (Fin m) (Fin m) (MvPolynomial σ ℝ)).kronecker p.1)
            (Matrix.fromCols ((1 : Matrix (Fin m) (Fin m) (MvPolynomial σ ℝ)).kronecker p.2) 0))
          (Matrix.fromCols (p.1*(show Matrix (Fin n) (Fin m × Fin n) (MvPolynomial σ ℝ) from fun i j
              => C j.1 j.2 i)) (Matrix.fromCols 0 p.2))))

theorem eval_pair (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ))
    (B : Matrix (Fin n) (Fin r) (MvPolynomial σ ℝ))
    (C : Fin m → Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ))
    (D : Fin m → Matrix (Fin n) (Fin r) (MvPolynomial σ ℝ)) (v : σ → ℝ) (k : ℕ) :
    ((pair A B C D k).1.map (eval v),(pair A B C D k).2.map (eval v)) =
      matrixPair (A.map (eval v)) (B.map (eval v))
        (fun i => (C i).map (eval v)) (fun i => (D i).map (eval v)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hK := congrArg Prod.fst ih
    have hN := congrArg Prod.snd ih
    apply Prod.ext
    · ext i j
      rcases i with i | (⟨c,i⟩ | i)
      · rfl
      · change eval v 0 = 0
        exact map_zero _
      · change eval v (∑ a, (pair A B C D k).1 i a * A j a) =
            ∑ a, (matrixPair _ _ _ _ k).1 i a * eval v (A j a)
        rw [map_sum]
        simp only [map_mul]
        exact Finset.sum_congr rfl (fun a _ =>
          congrArg (fun z : ℝ => z * eval v (A j a)) (congrFun (congrFun hK i) a))
    · have hk (i j) : eval v ((pair A B C D k).1 i j) =
          (matrixPair (A.map (eval v)) (B.map (eval v))
            (fun l => (C l).map (eval v)) (fun l => (D l).map (eval v)) k).1 i j :=
        congrFun (congrFun hK i) j
      have hn (i j) : eval v ((pair A B C D k).2 i j) =
          (matrixPair (A.map (eval v)) (B.map (eval v))
            (fun l => (C l).map (eval v)) (fun l => (D l).map (eval v)) k).2 i j :=
        congrFun (congrFun hN i) j
      ext i j
      rcases i with i | (⟨c, i⟩ | i) <;> rcases j with ⟨d, j⟩ | (⟨d, j⟩ | j)
      · rfl
      · change eval v 0 = 0
        exact map_zero _
      · change eval v 0 = 0
        exact map_zero _
      · change eval v ((1 : Matrix (Fin m) (Fin m) (MvPolynomial σ ℝ)) c d *
          (pair A B C D k).1 i j) = (1 : Matrix (Fin m) (Fin m) ℝ) c d * _
        rw [map_mul, hk]
        by_cases h : c = d <;> simp [Matrix.one_apply, h]
      · change eval v ((1 : Matrix (Fin m) (Fin m) (MvPolynomial σ ℝ)) c d *
          (pair A B C D k).2 i j) = (1 : Matrix (Fin m) (Fin m) ℝ) c d * _
        rw [map_mul, hn]
        by_cases h : c = d <;> simp [Matrix.one_apply, h]
      · change eval v 0 = 0
        exact map_zero _
      · change eval v (∑ a, (pair A B C D k).1 i a * C d j a) =
            ∑ a, (matrixPair _ _ _ _ k).1 i a * eval v (C d j a)
        rw [map_sum]
        simp only [map_mul, hk]
      · change eval v 0 = 0
        exact map_zero _
      · exact hn i j

/-- Indices for the entries of the drift matrices A and B and of the diffusion matrices C and D
in each noise channel. -/
@[expose]
def CoeffIndex (n r m : ℕ) :=
  ((Fin n × Fin n) ⊕ (Fin n × Fin r)) ⊕
    (Fin m × ((Fin n × Fin n) ⊕ (Fin n × Fin r)))

instance : Fintype (CoeffIndex n r m) := inferInstanceAs (Fintype
  (((Fin n × Fin n) ⊕ (Fin n × Fin r)) ⊕
    (Fin m × ((Fin n × Fin n) ⊕ (Fin n × Fin r)))))

/-- The assignment of the given real matrix entries to their coefficient indices. -/
@[expose]
def values (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (C : Fin m → Matrix (Fin n) (Fin n) ℝ) (D : Fin m → Matrix (Fin n) (Fin r) ℝ) :
    CoeffIndex n r m → ℝ
  | .inl (.inl (i,j)) => A i j
  | .inl (.inr (i,j)) => B i j
  | .inr (a,.inl (i,j)) => C a i j
  | .inr (a,.inr (i,j)) => D a i j

/-- The depth-k block matrix pair with a separate polynomial variable for each coefficient
entry. -/
@[expose]
def universal (n r m k : ℕ) := pair
  (fun i j => X (.inl (.inl (i,j)) : CoeffIndex n r m))
  (fun i j => X (.inl (.inr (i,j)) : CoeffIndex n r m))
  (fun a i j => X (.inr (a,.inl (i,j)) : CoeffIndex n r m))
  (fun a i j => X (.inr (a,.inr (i,j)) : CoeffIndex n r m)) k

/-- A single polynomial matrix pair, chosen before all real coefficients,
evaluates to exactly the actual recursive pair. No coefficient inverse occurs. -/
theorem universal_eval (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (C : Fin m → Matrix (Fin n) (Fin n) ℝ) (D : Fin m → Matrix (Fin n) (Fin r) ℝ) (k : ℕ) :
    ((universal n r m k).1.map (eval (values A B C D)),
      (universal n r m k).2.map (eval (values A B C D))) = matrixPair A B C D k := by
  have hh := eval_pair (fun i j => X (.inl (.inl (i,j)) : CoeffIndex n r m))
      (fun i j => X (.inl (.inr (i,j)) : CoeffIndex n r m))
      (fun a i j => X (.inr (a,.inl (i,j)) : CoeffIndex n r m))
      (fun a i j => X (.inr (a,.inr (i,j)) : CoeffIndex n r m)) (values A B C D) k
  apply Eq.trans hh
  congr 1 <;> funext i j <;> first
    | exact MvPolynomial.eval_X _
    | funext l; exact MvPolynomial.eval_X _

/-- Exact finite block entries have fixed coefficient polynomials, even at
rank deficient or zero coefficients. -/
theorem finite_entries_polynomial (k : ℕ) :
    (∀ i j, ∃ p : MvPolynomial (CoeffIndex n r m) ℝ, ∀ A B C D,
      eval (values A B C D) p = (finitePair A B C D k).1 i j) ∧
    (∀ i j, ∃ p : MvPolynomial (CoeffIndex n r m) ℝ, ∀ A B C D,
      eval (values A B C D) p = (finitePair A B C D k).2 i j) := by
  constructor
  · intro i j
    refine ⟨(universal n r m k).1 ((rowIndexEquivFin r m k).symm i) j,?_⟩
    intro A B C D
    exact congrFun (congrFun (congrArg Prod.fst (universal_eval A B C D k)) _) _
  · intro i j
    refine ⟨(universal n r m k).2 ((rowIndexEquivFin r m k).symm i)
      ((auxIndexEquivFin n m k).symm j),?_⟩
    intro A B C D
    exact congrFun (congrFun (congrArg Prod.snd (universal_eval A B C D k)) _) _

end LinearStochastic.BlockPolynomial

end
end
end Papers.arxiv_2610_14975
