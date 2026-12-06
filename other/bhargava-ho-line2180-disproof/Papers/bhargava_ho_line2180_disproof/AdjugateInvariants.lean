module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.bhargava_ho_line2180_disproof.BhargavaHoLine2180Disproof

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# The `6 × 6` Adjugate Matrix, Integral Invariants `a_4` and `4 a_2`, and `GL_3 × GL_3` Equivariance

This module develops the literal `6 × 6` adjugate coefficient matrix `adj6x6 M` of a symmetric
triple `M = (M_0, M_1, M_2) ∈ V(R) = R^3 ⊗ Sym_2(R^3)`, defines the integral invariants
`a4Int M := -(adj6x6 M).det` and `fourA2Int M`, and proves:

1. Exact `GL_3 × GL_3` matrix factorization
   `adj6x6 (sl3Act g1 g2 M) = leftSym6 g2 * adj6x6 M * rightSym6 g1` with
   `(leftSym6 g2).det = g2.det ^ 8` and `(rightSym6 g1).det = g1.det ^ 4`.
2. Exact relative invariance of `a4Int` and `fourA2Int` over every commutative ring `R`.
3. Exact universal polynomial identities `invI6 M = -6 * fourA2Int M` and
   `3456 * a4Int M = 2 * (invI6 M) ^ 2 - 3 * aronholdS (cubicCoeffs M)` over every commutative
   ring `R`, proved via the 9-monomial normal form `N_5(t, x, y, z, w)` and real orthogonal
   simultaneous diagonalization on an open box in `ℝ^18`.
4. Immediate certification over `ℤ` and `ℚ`: `invA4 M = ((-(adj6x6 M).det : ℤ) : ℚ)` and
   `4 * invA2 M = ((fourA2Int M : ℤ) : ℚ)` for all symmetric integral triples `M`.
-/

public section

namespace Papers.bhargava_ho_line2180_disproof

open scoped BigOperators Matrix

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

private lemma forall_fin6 {P : Fin 6 → Prop} :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
   fun ⟨h0, h1, h2, h3, h4, h5⟩ i => match i with
     | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5⟩

private lemma forall_fin10 {P : Fin 10 → Prop} :
    (∀ i : Fin 10, P i) ↔
      P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ i => match i with
     | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4
     | 5 => h5 | 6 => h6 | 7 => h7 | 8 => h8 | 9 => h9⟩

/-! ### Section 1: Core Definitions (`adj6x6`, `leftSym6`, `rightSym6`, `a4Int`, `fourA2Int`) -/

/-- Entrywise map on `MatTriple`. -/
@[expose] def mapTriple {R S : Type*} (f : R → S) (M : MatTriple R) : MatTriple S :=
  fun i => (M i).map f

/-- Vector of the 6 quadratic monomials `(x^2, y^2, z^2, xy, xz, yz)`. -/
@[expose] def quadVec {R : Type*} [CommRing R] (x y z : R) : Fin 6 → R :=
  ![x ^ 2, y ^ 2, z ^ 2, x * y, x * z, y * z]

/-- Symmetric `3 × 3` matrix reconstructed from a 6-vector `[v0, v1, v2, v3, v4, v5]` as
`[[v0, v3, v4], [v3, v1, v5], [v4, v5, v2]]`. -/
@[expose] def symMatOfVec6 {R : Type*} (v : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  ![![v 0, v 3, v 4], ![v 3, v 1, v 5], ![v 4, v 5, v 2]]

/-- The 6 upper-triangular entries `[A 0 0, A 1 1, A 2 2, A 0 1, A 0 2, A 1 2]` of a `3 × 3`
matrix. -/
@[expose] def vec6OfSymMat {R : Type*} (A : Matrix (Fin 3) (Fin 3) R) : Fin 6 → R :=
  ![A 0 0, A 1 1, A 2 2, A 0 1, A 0 2, A 1 2]

/-- Coefficients of `(u0 x + u1 y + u2 z) * (v0 x + v1 y + v2 z)` in basis
`(x^2, y^2, z^2, xy, xz, yz)`. -/
@[expose] def mulLinQuad {R : Type*} [CommRing R] (u v : Fin 3 → R) : Fin 6 → R :=
  ![u 0 * v 0, u 1 * v 1, u 2 * v 2,
    u 0 * v 1 + u 1 * v 0, u 0 * v 2 + u 2 * v 0, u 1 * v 2 + u 2 * v 1]

/-- The `6 × 6` adjugate coefficient matrix `adj6x6 M` expressing the 6 independent entries of
`adj(x M_0 + y M_1 + z M_2)` in the monomial basis `(x^2, y^2, z^2, xy, xz, yz)`. -/
@[expose] def adj6x6 {R : Type*} [CommRing R] (M : MatTriple R) : Matrix (Fin 6) (Fin 6) R :=
  let S (r c : Fin 3) : Fin 3 → R := fun k => M k r c
  ![mulLinQuad (S 1 1) (S 2 2) - mulLinQuad (S 1 2) (S 1 2),
    mulLinQuad (S 0 0) (S 2 2) - mulLinQuad (S 0 2) (S 0 2),
    mulLinQuad (S 0 0) (S 1 1) - mulLinQuad (S 0 1) (S 0 1),
    mulLinQuad (S 0 2) (S 1 2) - mulLinQuad (S 0 1) (S 2 2),
    mulLinQuad (S 0 1) (S 1 2) - mulLinQuad (S 1 1) (S 0 2),
    mulLinQuad (S 0 1) (S 0 2) - mulLinQuad (S 0 0) (S 1 2)]

/-- The `6 × 6` symmetric-square action matrix `sym2Mat g` satisfying
`symMatOfVec6 (sym2Mat g *ᵥ v) = gᵀ * symMatOfVec6 v * g`. -/
@[expose] def sym2Mat {R : Type*} [CommRing R] (g : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 6) (Fin 6) R :=
  let col (r : Fin 3) : Fin 3 → R := fun i => g i r
  ![mulLinQuad (col 0) (col 0),
    mulLinQuad (col 1) (col 1),
    mulLinQuad (col 2) (col 2),
    mulLinQuad (col 0) (col 1),
    mulLinQuad (col 0) (col 2),
    mulLinQuad (col 1) (col 2)]

/-- Right `6 × 6` equivariance factor `rightSym6 g1 = sym2Mat g1`. -/
@[expose] def rightSym6 {R : Type*} [CommRing R] (g1 : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 6) (Fin 6) R :=
  sym2Mat g1

/-- Left `6 × 6` equivariance factor `leftSym6 g2 = sym2Mat g2.adjugate`. -/
@[expose] def leftSym6 {R : Type*} [CommRing R] (g2 : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 6) (Fin 6) R :=
  sym2Mat g2.adjugate

/-- Integral degree-12 invariant `a4Int M := -(adj6x6 M).det` over any commutative ring `R`. -/
@[expose] def a4Int {R : Type*} [CommRing R] (M : MatTriple R) : R :=
  -(adj6x6 M).det

/-- Bilinear polarization `adj(X + Y) - adj(X) - adj(Y)` of the `3 × 3` adjugate. -/
@[expose] def adjPolar {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  (X + Y).adjugate - X.adjugate - Y.adjugate

/-- Integral degree-6 invariant `fourA2Int M` (equal to `4 * invA2 M` on symmetric triples)
defined over every commutative ring `R` via the 6-term adjugate trace contraction. -/
@[expose] def fourA2Int {R : Type*} [CommRing R] (M : MatTriple R) : R :=
  s3Sum fun c d f =>
    (M 0 * adjPolar (M 1) (M c) * M d * adjPolar (M 2) (M f)).trace

/-! ### Section 2: Basic Properties, Polarization, and `GL_3 × GL_3` Matrix Factorization -/

theorem symMatOfVec6_transpose {R : Type*} (v : Fin 6 → R) :
    (symMatOfVec6 v).transpose = symMatOfVec6 v := by
  ext i j; revert i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals rfl

theorem vec6OfSymMat_symMatOfVec6 {R : Type*} (v : Fin 6 → R) :
    vec6OfSymMat (symMatOfVec6 v) = v := by
  ext i; revert i; simp only [forall_fin6]; repeat' apply And.intro
  all_goals rfl

theorem symMatOfVec6_vec6OfSymMat {R : Type*} {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A.transpose = A) : symMatOfVec6 (vec6OfSymMat A) = A := by
  ext i j
  have h10 : A 1 0 = A 0 1 := by simpa using congrFun (congrFun hA 0) 1
  have h20 : A 2 0 = A 0 2 := by simpa using congrFun (congrFun hA 0) 2
  have h21 : A 2 1 = A 1 2 := by simpa using congrFun (congrFun hA 1) 2
  revert i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals simp [symMatOfVec6, vec6OfSymMat, h10, h20, h21]

theorem symMatOfVec6_injective {R : Type*} : Function.Injective (@symMatOfVec6 R) := by
  intro u v h
  simpa [vec6OfSymMat_symMatOfVec6] using congrArg vec6OfSymMat h

theorem symMatOfVec6_sym2Mat_mulVec {R : Type*} [CommRing R]
    (g : Matrix (Fin 3) (Fin 3) R) (v : Fin 6 → R) :
    symMatOfVec6 (sym2Mat g *ᵥ v) = g.transpose * symMatOfVec6 v * g := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  revert i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals
    simp only [symMatOfVec6, sym2Mat, mulLinQuad, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Fin.sum_univ_three, Matrix.cons_val]
    ring

theorem sym2Mat_mulVec_quadVec {R : Type*} [CommRing R]
    (g : Matrix (Fin 3) (Fin 3) R) (x y z : R) :
    sym2Mat g *ᵥ quadVec x y z =
      quadVec (g 0 0 * x + g 1 0 * y + g 2 0 * z)
              (g 0 1 * x + g 1 1 * y + g 2 1 * z)
              (g 0 2 * x + g 1 2 * y + g 2 2 * z) := by
  ext i; revert i; simp only [forall_fin6]; repeat' apply And.intro
  all_goals
    simp only [sym2Mat, mulLinQuad, quadVec, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Matrix.cons_val]
    ring

theorem sym2Mat_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) :
    sym2Mat (A * B) = sym2Mat B * sym2Mat A := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply symMatOfVec6_injective
  rw [← Matrix.mulVec_mulVec, symMatOfVec6_sym2Mat_mulVec, symMatOfVec6_sym2Mat_mulVec,
    symMatOfVec6_sym2Mat_mulVec, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem sym2Mat_one {R : Type*} [CommRing R] :
    sym2Mat (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply symMatOfVec6_injective
  rw [symMatOfVec6_sym2Mat_mulVec, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mulVec]

theorem adj6x6_mulVec_quadVec {R : Type*} [CommRing R] {M : MatTriple R} (hM : IsSymTriple M)
    (x y z : R) :
    adj6x6 M *ᵥ quadVec x y z = vec6OfSymMat (x • M 0 + y • M 1 + z • M 2).adjugate := by
  have h10 : ∀ k : Fin 3, M k 1 0 = M k 0 1 := fun k => by
    simpa using congrFun (congrFun (hM k) 0) 1
  have h20 : ∀ k : Fin 3, M k 2 0 = M k 0 2 := fun k => by
    simpa using congrFun (congrFun (hM k) 0) 2
  have h21 : ∀ k : Fin 3, M k 2 1 = M k 1 2 := fun k => by
    simpa using congrFun (congrFun (hM k) 1) 2
  ext i
  rw [Matrix.adjugate_fin_three]
  revert i; simp only [forall_fin6]; repeat' apply And.intro
  all_goals
    simp only [adj6x6, mulLinQuad, quadVec, vec6OfSymMat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.cons_val, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Pi.sub_apply, smul_eq_mul, h10, h20, h21]
    ring

private lemma matrix6_eq_of_mulVec_quadVec {R : Type*} [CommRing R]
    {A B : Matrix (Fin 6) (Fin 6) R}
    (h : ∀ x y z : R, A *ᵥ quadVec x y z = B *ᵥ quadVec x y z) : A = B := by
  have h0 : quadVec (1 : R) 0 0 = Pi.single 0 1 := by ext i; fin_cases i <;> simp [quadVec]
  have h1 : quadVec (0 : R) 1 0 = Pi.single 1 1 := by ext i; fin_cases i <;> simp [quadVec]
  have h2 : quadVec (0 : R) 0 1 = Pi.single 2 1 := by ext i; fin_cases i <;> simp [quadVec]
  have h3 : quadVec (1 : R) 1 0 - quadVec 1 0 0 - quadVec 0 1 0 = Pi.single 3 1 := by
    ext i; fin_cases i <;> simp [quadVec]
  have h4 : quadVec (1 : R) 0 1 - quadVec 1 0 0 - quadVec 0 0 1 = Pi.single 4 1 := by
    ext i; fin_cases i <;> simp [quadVec]
  have h5 : quadVec (0 : R) 1 1 - quadVec 0 1 0 - quadVec 0 0 1 = Pi.single 5 1 := by
    ext i; fin_cases i <;> simp [quadVec]
  apply Matrix.ext_of_mulVec_single
  intro j; revert j; simp only [forall_fin6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0]; exact h 1 0 0
  · rw [← h1]; exact h 0 1 0
  · rw [← h2]; exact h 0 0 1
  · rw [← h3]; simp only [Matrix.mulVec_sub, h]
  · rw [← h4]; simp only [Matrix.mulVec_sub, h]
  · rw [← h5]; simp only [Matrix.mulVec_sub, h]

/-- Exact `GL_3 × GL_3` matrix factorization of `adj6x6`:
`adj6x6 ((g1, g2) · M) = leftSym6 g2 * adj6x6 M * rightSym6 g1`. -/
theorem adj6x6_sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    {M : MatTriple R} (hM : IsSymTriple M) :
    adj6x6 (sl3Act g1 g2 M) = leftSym6 g2 * adj6x6 M * rightSym6 g1 := by
  apply matrix6_eq_of_mulVec_quadVec
  intro x y z
  have hM' : IsSymTriple (sl3Act g1 g2 M) := isSymTriple_sl3Act g1 g2 hM
  rw [adj6x6_mulVec_quadVec hM', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set x' := g1 0 0 * x + g1 1 0 * y + g1 2 0 * z
  set y' := g1 0 1 * x + g1 1 1 * y + g1 2 1 * z
  set z' := g1 0 2 * x + g1 1 2 * y + g1 2 2 * z
  have hR : rightSym6 g1 *ᵥ quadVec x y z = quadVec x' y' z' :=
    sym2Mat_mulVec_quadVec g1 x y z
  rw [hR, adj6x6_mulVec_quadVec hM]
  set S := x' • M 0 + y' • M 1 + z' • M 2
  have hS_sym : S.transpose = S := by
    simp only [S, Matrix.transpose_add, Matrix.transpose_smul, hM 0, hM 1, hM 2]
  have hcomb : x • sl3Act g1 g2 M 0 + y • sl3Act g1 g2 M 1 + z • sl3Act g1 g2 M 2 =
      g2 * S * g2.transpose := by
    ext r c
    simp only [S, sl3Act, x', y', z', Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  apply symMatOfVec6_injective
  have hadj_sym :
      (g2 * S * g2.transpose).adjugate.transpose = (g2 * S * g2.transpose).adjugate := by
    rw [Matrix.adjugate_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS_sym, Matrix.mul_assoc]
  have hSadj_sym : S.adjugate.transpose = S.adjugate := by
    rw [Matrix.adjugate_transpose, hS_sym]
  rw [hcomb, symMatOfVec6_vec6OfSymMat hadj_sym, leftSym6, symMatOfVec6_sym2Mat_mulVec,
    symMatOfVec6_vec6OfSymMat hSadj_sym, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    Matrix.adjugate_transpose, Matrix.mul_assoc]

/-! ### Section 3: Box-Vanishing Engine for `MvPolynomial` and Determinants of `leftSym6` -/

private lemma mvPolynomial_eq_zero_of_box {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (c : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hvan : ∀ v : Fin n → ℝ, (∀ i, |v i - c i| < ε) → MvPolynomial.aeval v P = 0) :
    P = 0 := by
  induction n with
  | zero =>
    have h0 : MvPolynomial.aeval c P = 0 := hvan c (fun i => Fin.elim0 i)
    have hconst := MvPolynomial.eq_C_of_isEmpty P
    rw [hconst, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
    rw [hconst, h0, map_zero]
  | succ n ih =>
    let Q := MvPolynomial.finSuccEquiv ℝ n P
    suffices hQ : ∀ k, Q.coeff k = 0 by
      have hQ0 : Q = 0 := by
        by_contra hne
        exact Polynomial.leadingCoeff_ne_zero.mpr hne (hQ Q.natDegree)
      exact (MvPolynomial.finSuccEquiv ℝ n).map_eq_zero_iff.mp hQ0
    intro k
    refine ih (Q.coeff k) (fun i => c i.succ) ?_
    intro v hv
    let q : Polynomial ℝ := Q.map (MvPolynomial.aeval v).toRingHom
    have hq_roots : ∀ t : ℝ, |t - c 0| < ε → q.eval t = 0 := by
      intro t ht
      let w : Fin (n + 1) → ℝ := Fin.cons t v
      have hw : ∀ i : Fin (n + 1), |w i - c i| < ε := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [w] using ht
        · intro j; simpa [w] using hv j
      have hvw := hvan w hw
      have heval : MvPolynomial.aeval w P = q.eval t := by
        simpa [q, Q, w, Polynomial.eval_map] using (MvPolynomial.eval_eq_eval_mv_eval' v t P)
      exact heval.symm.trans hvw
    have hq_zero : q = 0 := by
      by_contra hq_ne
      have hinf : Set.Infinite (Set.Ioo (c 0 - ε) (c 0 + ε)) := Set.Ioo_infinite (by linarith)
      have hsub : Set.Ioo (c 0 - ε) (c 0 + ε) ⊆ {t : ℝ | q.IsRoot t} := fun t ht =>
        hq_roots t (abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact (hinf.mono hsub) (q.roots.toFinset.finite_toSet.subset fun t ht =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr ht))
    simpa [q] using congrArg (fun p : Polynomial ℝ => p.coeff k) hq_zero

private lemma mvPolynomial_int_eq_zero_of_box {n : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (c : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hvan : ∀ v : Fin n → ℝ, (∀ i, |v i - c i| < ε) → MvPolynomial.aeval v P = 0) :
    P = 0 := by
  have hmap : MvPolynomial.map (algebraMap ℤ ℝ) P = 0 := by
    apply mvPolynomial_eq_zero_of_box _ c ε hε
    intro v hv
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hvan v hv
  exact MvPolynomial.map_injective (algebraMap ℤ ℝ) Int.cast_injective (by simpa using hmap)

private def sym2Order : Equiv.Perm (Fin 6) where
  toFun := ![0, 3, 1, 4, 5, 2]
  invFun := ![0, 2, 5, 1, 3, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma det_sym2Mat_of_upper {R : Type*} [CommRing R] (U : Matrix (Fin 3) (Fin 3) R)
    (h10 : U 1 0 = 0) (h20 : U 2 0 = 0) (h21 : U 2 1 = 0) :
    (sym2Mat U).det = U.det ^ 4 := by
  let P := (sym2Mat U).submatrix sym2Order sym2Order
  have hdetP : P.det = (sym2Mat U).det := Matrix.det_submatrix_equiv_self sym2Order (sym2Mat U)
  have htri : P.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    revert i j; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      intro hij
      first
        | exact absurd hij (by decide)
        | (simp only [P, Matrix.submatrix_apply]
           simp only [sym2Order, Equiv.coe_fn_mk, sym2Mat, mulLinQuad, Matrix.cons_val,
             h10, h20, h21]
           ring)
  rw [← hdetP, Matrix.det_of_isLowerTriangular P htri, Fin.prod_univ_six, Matrix.det_fin_three]
  simp only [P, Matrix.submatrix_apply]
  simp only [sym2Order, Equiv.coe_fn_mk, sym2Mat, mulLinQuad, Matrix.cons_val, h10, h20, h21]
  ring

private lemma det_sym2Mat_of_lower {R : Type*} [CommRing R] (L : Matrix (Fin 3) (Fin 3) R)
    (h01 : L 0 1 = 0) (h02 : L 0 2 = 0) (h12 : L 1 2 = 0) :
    (sym2Mat L).det = L.det ^ 4 := by
  let P := (sym2Mat L).submatrix sym2Order sym2Order
  have hdetP : P.det = (sym2Mat L).det := Matrix.det_submatrix_equiv_self sym2Order (sym2Mat L)
  have htri : P.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    revert i j; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      intro hij
      first
        | exact absurd hij (by decide)
        | (simp only [P, Matrix.submatrix_apply]
           simp only [sym2Order, Equiv.coe_fn_mk, sym2Mat, mulLinQuad, Matrix.cons_val,
             h01, h02, h12]
           ring)
  rw [← hdetP, Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_six, Matrix.det_fin_three]
  simp only [P, Matrix.submatrix_apply]
  simp only [sym2Order, Equiv.coe_fn_mk, sym2Mat, mulLinQuad, Matrix.cons_val, h01, h02, h12]
  ring

private lemma det_sym2Mat_real_of_lu (g : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 : g 0 0 ≠ 0) (h1 : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0) :
    (sym2Mat g).det = g.det ^ 4 := by
  let l10 := g 1 0 / g 0 0
  let l20 := g 2 0 / g 0 0
  let u11 := g 1 1 - l10 * g 0 1
  have hu11 : u11 ≠ 0 := by
    intro h; apply h1
    have hrew : g 0 0 * u11 = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
      simp only [u11, l10]; field_simp [h0]
    rw [← hrew, h, mul_zero]
  let l21 := (g 2 1 - l20 * g 0 1) / u11
  let L : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![l10, 1, 0], ![l20, l21, 1]]
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![g 0 0, g 0 1, g 0 2],
      ![0, u11, g 1 2 - l10 * g 0 2],
      ![0, 0, g 2 2 - l20 * g 0 2 - l21 * (g 1 2 - l10 * g 0 2)]]
  have hg : g = L * U := by
    ext i j; revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      dsimp only [L, U, l10, l20, u11, l21]
      simp only [Matrix.cons_val]
      field_simp [h0, hu11]
      ring
  rw [hg, sym2Mat_mul, Matrix.det_mul, Matrix.det_mul,
    det_sym2Mat_of_upper U rfl rfl rfl, det_sym2Mat_of_lower L rfl rfl rfl]
  ring

private def mat3OfVec9 {R : Type*} (v : Fin 9 → R) : Matrix (Fin 3) (Fin 3) R :=
  ![![v 0, v 1, v 2], ![v 3, v 4, v 5], ![v 6, v 7, v 8]]

private def vec9OfMat3 {R : Type*} (g : Matrix (Fin 3) (Fin 3) R) : Fin 9 → R :=
  ![g 0 0, g 0 1, g 0 2, g 1 0, g 1 1, g 1 2, g 2 0, g 2 1, g 2 2]

private lemma map_sym2Mat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Matrix (Fin 3) (Fin 3) R) : (sym2Mat g).map f = sym2Mat (g.map f) := by
  ext i j
  rw [Matrix.map_apply]
  revert i j; simp only [forall_fin6]; repeat' apply And.intro
  all_goals simp [sym2Mat, mulLinQuad]

/-- Exact determinant formula `(sym2Mat g).det = g.det ^ 4` over any commutative ring `R`. -/
theorem det_sym2Mat {R : Type*} [CommRing R] (g : Matrix (Fin 3) (Fin 3) R) :
    (sym2Mat g).det = g.det ^ 4 := by
  let Xmat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 9) ℤ) :=
    mat3OfVec9 fun i => MvPolynomial.X i
  let P : MvPolynomial (Fin 9) ℤ := (sym2Mat Xmat).det - Xmat.det ^ 4
  have hP : P = 0 := by
    apply mvPolynomial_int_eq_zero_of_box P ![1, 0, 0, 0, 1, 0, 0, 0, 1] (1 / 4) (by norm_num)
    intro v hv
    have hmap : Xmat.map (MvPolynomial.aeval v).toRingHom = mat3OfVec9 v := by
      ext i j; rw [Matrix.map_apply]
      revert i j; simp only [forall_fin3]; repeat' apply And.intro
      all_goals simp [Xmat, mat3OfVec9]
    have h00 : |(mat3OfVec9 v) 0 0 - 1| < 1 / 4 := by simpa [mat3OfVec9] using hv 0
    have h01 : |(mat3OfVec9 v) 0 1 - 0| < 1 / 4 := by simpa [mat3OfVec9] using hv 1
    have h10 : |(mat3OfVec9 v) 1 0 - 0| < 1 / 4 := by simpa [mat3OfVec9] using hv 3
    have h11 : |(mat3OfVec9 v) 1 1 - 1| < 1 / 4 := by simpa [mat3OfVec9] using hv 4
    have h0_ne : (mat3OfVec9 v) 0 0 ≠ 0 := by linarith [(abs_lt.mp h00).1]
    have h1_ne : (mat3OfVec9 v) 0 0 * (mat3OfVec9 v) 1 1 -
        (mat3OfVec9 v) 0 1 * (mat3OfVec9 v) 1 0 ≠ 0 := by
      have ha0 : 3 / 4 < (mat3OfVec9 v) 0 0 := by linarith [(abs_lt.mp h00).1]
      have ha1 : 3 / 4 < (mat3OfVec9 v) 1 1 := by linarith [(abs_lt.mp h11).1]
      have hb0 : |(mat3OfVec9 v) 0 1| < 1 / 4 := by simpa using h01
      have hb1 : |(mat3OfVec9 v) 1 0| < 1 / 4 := by simpa using h10
      have hprod1 : 9 / 16 < (mat3OfVec9 v) 0 0 * (mat3OfVec9 v) 1 1 := by nlinarith
      have hprod2 : (mat3OfVec9 v) 0 1 * (mat3OfVec9 v) 1 0 < 1 / 16 := by
        have := mul_lt_mul'' hb0 hb1 (abs_nonneg _) (abs_nonneg _)
        rw [← abs_mul] at this; linarith [(abs_lt.mp this).2]
      linarith
    have hdet := det_sym2Mat_real_of_lu (mat3OfVec9 v) h0_ne h1_ne
    have hEval :
        MvPolynomial.aeval v P = (sym2Mat (mat3OfVec9 v)).det - (mat3OfVec9 v).det ^ 4 := by
      change (MvPolynomial.aeval v).toRingHom ((sym2Mat Xmat).det - Xmat.det ^ 4) = _
      rw [map_sub, map_pow, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, map_sym2Mat, hmap]
    rw [hEval, hdet, sub_self]
  have hspec : (MvPolynomial.aeval (vec9OfMat3 g)).toRingHom P = 0 := by rw [hP, map_zero]
  have hmapR : Xmat.map (MvPolynomial.aeval (vec9OfMat3 g)).toRingHom = g := by
    ext i j; rw [Matrix.map_apply]
    revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp [Xmat, mat3OfVec9, vec9OfMat3]
  have hEvalR : (MvPolynomial.aeval (vec9OfMat3 g)).toRingHom P = (sym2Mat g).det - g.det ^ 4 := by
    simp only [P, map_sub, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, map_sym2Mat, hmapR]
  rw [hEvalR] at hspec
  exact sub_eq_zero.mp hspec

/-- Exact determinant `(rightSym6 g1).det = g1.det ^ 4` over any commutative ring `R`. -/
theorem det_rightSym6 {R : Type*} [CommRing R] (g1 : Matrix (Fin 3) (Fin 3) R) :
    (rightSym6 g1).det = g1.det ^ 4 :=
  det_sym2Mat g1

/-- Exact determinant `(leftSym6 g2).det = g2.det ^ 8` over any commutative ring `R`. -/
theorem det_leftSym6 {R : Type*} [CommRing R] (g2 : Matrix (Fin 3) (Fin 3) R) :
    (leftSym6 g2).det = g2.det ^ 8 := by
  rw [leftSym6, det_sym2Mat, Matrix.det_adjugate]
  simp only [Fintype.card_fin]
  ring

/-- Full `GL_3 × GL_3` relative invariance of `a4Int` over every commutative ring `R`:
`a4Int ((g1, g2) · M) = det(g1)^4 * det(g2)^8 * a4Int M`. -/
theorem a4Int_sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    {M : MatTriple R} (hM : IsSymTriple M) :
    a4Int (sl3Act g1 g2 M) = g1.det ^ 4 * g2.det ^ 8 * a4Int M := by
  simp only [a4Int, adj6x6_sl3Act g1 g2 hM, Matrix.det_mul, det_leftSym6, det_rightSym6]
  ring

/-! ### Section 4: `GL_3 × GL_3` Relative Invariance of `fourA2Int` -/

private lemma s3Sum_sum' {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (F : ι → Fin 3 → Fin 3 → Fin 3 → R) :
    s3Sum (fun a b c => ∑ i ∈ s, F i a b c) = ∑ i ∈ s, s3Sum (F i) := by
  simp only [s3Sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma s3Sum_mul_left' {R : Type*} [CommRing R] (C : R)
    (f : Fin 3 → Fin 3 → Fin 3 → R) :
    s3Sum (fun a b c => C * f a b c) = C * s3Sum f := by simp only [s3Sum]; ring

private lemma adjPolar_symm {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    adjPolar X Y = adjPolar Y X := by
  rw [adjPolar, adjPolar, add_comm X Y, sub_sub, add_comm X.adjugate Y.adjugate, ← sub_sub]

private lemma adjPolar_transpose {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    (adjPolar X Y).transpose = adjPolar X.transpose Y.transpose := by
  simp only [adjPolar, Matrix.transpose_sub, Matrix.transpose_add, Matrix.adjugate_transpose]

private lemma adjPolar_add_left {R : Type*} [CommRing R] (X1 X2 Y : Matrix (Fin 3) (Fin 3) R) :
    adjPolar (X1 + X2) Y = adjPolar X1 Y + adjPolar X2 Y := by
  ext i j; simp only [adjPolar, Matrix.adjugate_fin_three]
  revert i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val]; ring

private lemma adjPolar_smul_left {R : Type*} [CommRing R] (a : R) (X Y : Matrix (Fin 3) (Fin 3) R) :
    adjPolar (a • X) Y = a • adjPolar X Y := by
  ext i j; simp only [adjPolar, Matrix.adjugate_fin_three]
  revert i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val, smul_eq_mul]; ring

private lemma adjPolar_sum_left {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin 3) (Fin 3) R) (Y : Matrix (Fin 3) (Fin 3) R) :
    adjPolar (∑ i ∈ s, F i) Y = ∑ i ∈ s, adjPolar (F i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjPolar]
  | insert a s ha ih => rw [Finset.sum_insert ha, adjPolar_add_left, ih, Finset.sum_insert ha]

private lemma adjPolar_sum_right {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (X : Matrix (Fin 3) (Fin 3) R) (F : ι → Matrix (Fin 3) (Fin 3) R) :
    adjPolar X (∑ i ∈ s, F i) = ∑ i ∈ s, adjPolar X (F i) := by
  rw [adjPolar_symm, adjPolar_sum_left]; exact Finset.sum_congr rfl fun i _ => adjPolar_symm _ _

private lemma adjPolar_smul_right {R : Type*} [CommRing R] (a : R)
    (X Y : Matrix (Fin 3) (Fin 3) R) : adjPolar X (a • Y) = a • adjPolar X Y := by
  rw [adjPolar_symm, adjPolar_smul_left, adjPolar_symm]

private lemma adjPolar_conj {R : Type*} [CommRing R] (g X Y : Matrix (Fin 3) (Fin 3) R) :
    adjPolar (g * X * g.transpose) (g * Y * g.transpose) =
      g.transpose.adjugate * adjPolar X Y * g.adjugate := by
  have hadd : g * X * g.transpose + g * Y * g.transpose = g * (X + Y) * g.transpose := by
    rw [Matrix.mul_add, Matrix.add_mul]
  rw [adjPolar, adjPolar, hadd, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

private def polarDet {R : Type*} [CommRing R] (A B C : Matrix (Fin 3) (Fin 3) R) : R :=
  (A + B + C).det - (A + B).det - (A + C).det - (B + C).det + A.det + B.det + C.det

private lemma mul_adjPolar_cramer {R : Type*} [CommRing R] (A B C : Matrix (Fin 3) (Fin 3) R) :
    A * adjPolar B C + B * adjPolar C A + C * adjPolar A B = polarDet A B C • 1 := by
  have hcomb :
      (A + B + C) * (A + B + C).adjugate - (A + B) * (A + B).adjugate -
      (A + C) * (A + C).adjugate - (B + C) * (B + C).adjugate +
      A * A.adjugate + B * B.adjugate + C * C.adjugate = polarDet A B C • 1 := by
    rw [Matrix.mul_adjugate, Matrix.mul_adjugate, Matrix.mul_adjugate, Matrix.mul_adjugate,
      Matrix.mul_adjugate, Matrix.mul_adjugate, Matrix.mul_adjugate]
    simp only [polarDet, sub_smul, add_smul]
  have hlin : (A + B + C).adjugate =
      (A + B).adjugate + (A + C).adjugate + (B + C).adjugate -
      A.adjugate - B.adjugate - C.adjugate := by
    have := adjPolar_add_left A B C
    simp only [adjPolar] at this
    ext i j
    have hij := congrFun (congrFun this i) j
    simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linear_combination hij
  rw [← hcomb, hlin]
  simp only [adjPolar, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, add_comm C A]
  abel

private lemma trace_mul_adjPolar_comm {R : Type*} [CommRing R]
    (A B C : Matrix (Fin 3) (Fin 3) R) : (A * adjPolar B C).trace = (C * adjPolar B A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, adjPolar, Matrix.adjugate_fin_three,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val]
  ring

private def innerTrace {R : Type*} [CommRing R] (M : MatTriple R) (a b e : Fin 3) : R :=
  s3Sum fun c d f => (M a * adjPolar (M b) (M c) * M d * adjPolar (M e) (M f)).trace

private lemma trace_four_sym {R : Type*} [CommRing R]
    {A B C D : Matrix (Fin 3) (Fin 3) R}
    (hA : A.transpose = A) (hB : B.transpose = B) (hC : C.transpose = C) (hD : D.transpose = D) :
    (A * B * C * D).trace = (A * D * C * B).trace := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    hA, hB, hC, hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm (D * C * B) A]
  simp only [Matrix.mul_assoc]

private lemma trace_four_swap_ac {R : Type*} [CommRing R]
    {A B C D : Matrix (Fin 3) (Fin 3) R}
    (hA : A.transpose = A) (hB : B.transpose = B) (hC : C.transpose = C) (hD : D.transpose = D) :
    (A * B * (C * D)).trace = (C * B * (A * D)).trace := by
  calc (A * B * (C * D)).trace
      = (A * B * C * D).trace := by simp only [Matrix.mul_assoc]
    _ = (A * D * C * B).trace := trace_four_sym hA hB hC hD
    _ = (C * B * (A * D)).trace := by
        rw [Matrix.trace_mul_comm (A * D * C) B, ← Matrix.mul_assoc B,
          Matrix.trace_mul_comm (B * (A * D)) C]
        simp only [Matrix.mul_assoc]

private lemma innerTrace_swap_be {R : Type*} [CommRing R] {M : MatTriple R} (hM : IsSymTriple M)
    (a b e : Fin 3) : innerTrace M a e b = -innerTrace M a b e := by
  have hpt : ∀ c d f : Fin 3,
      (M a * adjPolar (M e) (M c) * M d * adjPolar (M b) (M f)).trace =
      (M a * adjPolar (M b) (M f) * M d * adjPolar (M e) (M c)).trace := fun c d f =>
    trace_four_sym (hM a) (by rw [adjPolar_transpose, hM, hM]) (hM d)
      (by rw [adjPolar_transpose, hM, hM])
  simp only [innerTrace, s3Sum]
  rw [hpt 0 1 2, hpt 0 2 1, hpt 1 0 2, hpt 1 2 0, hpt 2 0 1, hpt 2 1 0]
  ring

private lemma innerTrace_swap_ab {R : Type*} [CommRing R] {M : MatTriple R} (hM : IsSymTriple M)
    (a b e : Fin 3) : innerTrace M b a e = -innerTrace M a b e := by
  have hsum : innerTrace M a b e + innerTrace M b a e = 0 := by
    have h0 : s3Sum (fun c d f =>
        ((M a * adjPolar (M b) (M c) + M b * adjPolar (M c) (M a) + M c * adjPolar (M a) (M b)) *
          (M d * adjPolar (M e) (M f))).trace) =
        s3Sum (fun c d f => (polarDet (M a) (M b) (M c) • (1 : Matrix (Fin 3) (Fin 3) R) *
          (M d * adjPolar (M e) (M f))).trace) := by
      congr 1; funext c d f; rw [mul_adjPolar_cramer]
    have hrhs : s3Sum (fun c d f =>
        (polarDet (M a) (M b) (M c) • (1 : Matrix (Fin 3) (Fin 3) R) *
          (M d * adjPolar (M e) (M f))).trace) = 0 := by
      have h00 : ∀ c d f,
          (polarDet (M a) (M b) (M c) • (1 : Matrix (Fin 3) (Fin 3) R) *
            (M d * adjPolar (M e) (M f))).trace =
          polarDet (M a) (M b) (M c) * (M d * adjPolar (M e) (M f)).trace := fun c d f => by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      simp_rw [h00]; simp only [s3Sum]
      rw [trace_mul_adjPolar_comm (M 1) (M e) (M 2),
        trace_mul_adjPolar_comm (M 0) (M e) (M 2),
        trace_mul_adjPolar_comm (M 0) (M e) (M 1)]
      ring
    have hthird : s3Sum (fun c d f =>
        (M c * adjPolar (M a) (M b) * (M d * adjPolar (M e) (M f))).trace) = 0 := by
      have hsym : ∀ c d f : Fin 3,
          (M c * adjPolar (M a) (M b) * (M d * adjPolar (M e) (M f))).trace =
          (M d * adjPolar (M a) (M b) * (M c * adjPolar (M e) (M f))).trace := fun c d f =>
        trace_four_swap_ac (hM c) (by rw [adjPolar_transpose, hM, hM]) (hM d)
          (by rw [adjPolar_transpose, hM, hM])
      simp only [s3Sum]
      rw [hsym 1 0 2, hsym 2 0 1, hsym 2 1 0]
      ring
    have hlhs : s3Sum (fun c d f =>
        ((M a * adjPolar (M b) (M c) + M b * adjPolar (M c) (M a) + M c * adjPolar (M a) (M b)) *
          (M d * adjPolar (M e) (M f))).trace) =
        innerTrace M a b e + innerTrace M b a e +
        s3Sum (fun c d f =>
          (M c * adjPolar (M a) (M b) * (M d * adjPolar (M e) (M f))).trace) := by
      have hpt : ∀ c d f : Fin 3,
          ((M a * adjPolar (M b) (M c) + M b * adjPolar (M c) (M a) + M c * adjPolar (M a) (M b)) *
            (M d * adjPolar (M e) (M f))).trace =
          (M a * adjPolar (M b) (M c) * M d * adjPolar (M e) (M f)).trace +
          (M b * adjPolar (M a) (M c) * M d * adjPolar (M e) (M f)).trace +
          (M c * adjPolar (M a) (M b) * (M d * adjPolar (M e) (M f))).trace := by
        intro c d f
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
          adjPolar_symm (M c) (M a)]
        simp only [Matrix.mul_assoc]
      simp_rw [hpt]; simp only [innerTrace, s3Sum]; ring
    rw [hlhs, hthird, add_zero, hrhs] at h0
    exact h0
  exact eq_neg_of_add_eq_zero_right hsum

private def fullTrace6 {R : Type*} [CommRing R] (M : MatTriple R) : R :=
  s3Sum fun a b e => innerTrace M a b e

private lemma fullTrace6_eq_six_fourA2Int {R : Type*} [CommRing R] {M : MatTriple R}
    (hM : IsSymTriple M) : fullTrace6 M = 6 * fourA2Int M := by
  have h021 : innerTrace M 0 2 1 = -innerTrace M 0 1 2 := innerTrace_swap_be hM 0 1 2
  have h102 : innerTrace M 1 0 2 = -innerTrace M 0 1 2 := innerTrace_swap_ab hM 0 1 2
  have h120 : innerTrace M 1 2 0 = innerTrace M 0 1 2 := by
    rw [innerTrace_swap_be hM 1 0 2, h102, neg_neg]
  have h201 : innerTrace M 2 0 1 = innerTrace M 0 1 2 := by
    rw [innerTrace_swap_ab hM 0 2 1, h021, neg_neg]
  have h210 : innerTrace M 2 1 0 = -innerTrace M 0 1 2 := by
    rw [innerTrace_swap_be hM 2 0 1, h201]
  change innerTrace M 0 1 2 - innerTrace M 0 2 1 - innerTrace M 1 0 2 +
    innerTrace M 1 2 0 + innerTrace M 2 0 1 - innerTrace M 2 1 0 = 6 * innerTrace M 0 1 2
  rw [h021, h102, h120, h201, h210]
  ring

private lemma fullTrace6_g2 {R : Type*} [CommRing R] (g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) :
    fullTrace6 (fun i => g2 * M i * g2.transpose) = g2.det ^ 4 * fullTrace6 M := by
  have hterm : ∀ a b c d e f : Fin 3,
      ((g2 * M a * g2.transpose) *
        adjPolar (g2 * M b * g2.transpose) (g2 * M c * g2.transpose) *
        (g2 * M d * g2.transpose) *
        adjPolar (g2 * M e * g2.transpose) (g2 * M f * g2.transpose)).trace =
      g2.det ^ 4 * (M a * adjPolar (M b) (M c) * M d * adjPolar (M e) (M f)).trace := by
    intro a b c d e f
    rw [adjPolar_conj, adjPolar_conj]
    have ht1 : g2.transpose * g2.transpose.adjugate = g2.det • 1 := by
      rw [Matrix.mul_adjugate, Matrix.det_transpose]
    have ht2 : g2.adjugate * g2 = g2.det • 1 := Matrix.adjugate_mul g2
    have hmul :
        (g2 * M a * g2.transpose) * (g2.transpose.adjugate * adjPolar (M b) (M c) * g2.adjugate) *
          (g2 * M d * g2.transpose) * (g2.transpose.adjugate * adjPolar (M e) (M f) * g2.adjugate) =
        g2.det ^ 3 • (g2 * (M a * adjPolar (M b) (M c) * M d * adjPolar (M e) (M f)) *
          g2.adjugate) := by
      calc
        (g2 * M a * g2.transpose) * (g2.transpose.adjugate * adjPolar (M b) (M c) * g2.adjugate) *
            (g2 * M d * g2.transpose) *
            (g2.transpose.adjugate * adjPolar (M e) (M f) * g2.adjugate)
          = g2 * M a * (g2.transpose * g2.transpose.adjugate) * adjPolar (M b) (M c) *
              (g2.adjugate * g2) * M d * (g2.transpose * g2.transpose.adjugate) *
              adjPolar (M e) (M f) * g2.adjugate := by simp only [Matrix.mul_assoc]
        _ = g2 * M a * (g2.det • 1) * adjPolar (M b) (M c) * (g2.det • 1) * M d *
              (g2.det • 1) * adjPolar (M e) (M f) * g2.adjugate := by rw [ht1, ht2]
        _ = g2.det ^ 3 • (g2 * (M a * adjPolar (M b) (M c) * M d * adjPolar (M e) (M f)) *
              g2.adjugate) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
              Matrix.mul_assoc]
            congr 1; ring
    rw [hmul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  simp only [fullTrace6, innerTrace]
  simp_rw [hterm, s3Sum_mul_left']

private lemma s3Sum_mul3_matrix' {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (f : Fin 3 → Fin 3 → Fin 3 → R) :
    s3Sum (fun a b c =>
      ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3, A a r0 * A b r1 * A c r2 * f r0 r1 r2) =
      A.det * s3Sum f := by
  have hcol : ∀ r0 r1 r2 : Fin 3,
      s3Sum (fun a b c => A a r0 * A b r1 * A c r2) =
        (![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
           ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
           ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] r0 r1 r2 : R) * A.det := by
    simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp only [s3Sum, Matrix.cons_val, Matrix.det_fin_three]; ring
  have hmulR : ∀ (g : Fin 3 → Fin 3 → Fin 3 → R) (C : R),
      s3Sum (fun a b c => g a b c * C) = s3Sum g * C := fun _ _ => by simp only [s3Sum]; ring
  simp_rw [s3Sum_sum', hmulR, hcol]
  simp only [Fin.sum_univ_three, Matrix.cons_val, s3Sum]
  ring

private lemma fullTrace6_g1 {R : Type*} [CommRing R] (g1 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) :
    fullTrace6 (fun i => ∑ r : Fin 3, g1 i r • M r) = g1.det ^ 2 * fullTrace6 M := by
  have hlin6 : ∀ (u0 u1 u2 v0 v1 v2 : Fin 3 → R),
      ((∑ r0, u0 r0 • M r0) *
        adjPolar (∑ r1, u1 r1 • M r1) (∑ s0, v0 s0 • M s0) *
        (∑ s1, v1 s1 • M s1) *
        adjPolar (∑ r2, u2 r2 • M r2) (∑ s2, v2 s2 • M s2)).trace =
      ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3, u0 r0 * u1 r1 * u2 r2 *
        ∑ s0 : Fin 3, ∑ s1 : Fin 3, ∑ s2 : Fin 3, v0 s0 * v1 s1 * v2 s2 *
          (M r0 * adjPolar (M r1) (M s0) * M s1 * adjPolar (M r2) (M s2)).trace := by
    intro u0 u1 u2 v0 v1 v2
    have h1 : ∀ (B : Matrix (Fin 3) (Fin 3) R),
        ((∑ r0, u0 r0 • M r0) * B).trace = ∑ r0, u0 r0 * (M r0 * B).trace := by
      intro B; rw [Matrix.sum_mul, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun r0 _ => by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h2 : ∀ (A B : Matrix (Fin 3) (Fin 3) R),
        (A * adjPolar (∑ r1, u1 r1 • M r1) (∑ s0, v0 s0 • M s0) * B).trace =
        ∑ r1, u1 r1 * ∑ s0, v0 s0 * (A * adjPolar (M r1) (M s0) * B).trace := by
      intro A B
      rw [adjPolar_sum_left, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [adjPolar_smul_left, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [adjPolar_sum_right, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun s0 _ => by
        rw [adjPolar_smul_right, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h3 : ∀ (A : Matrix (Fin 3) (Fin 3) R),
        (A * (∑ s1, v1 s1 • M s1) * adjPolar (∑ r2, u2 r2 • M r2) (∑ s2, v2 s2 • M s2)).trace =
        ∑ r2, u2 r2 * ∑ s1, v1 s1 * ∑ s2, v2 s2 *
          (A * M s1 * adjPolar (M r2) (M s2)).trace := by
      intro A
      rw [adjPolar_sum_left, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      rw [adjPolar_smul_left, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
      rw [adjPolar_sum_right, Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun s2 _ => by
        rw [adjPolar_smul_right, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    simp_rw [← Matrix.mul_assoc, Matrix.mul_assoc (M r0 * _), h2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    simp_rw [← Matrix.mul_assoc, h3]
    simp only [Finset.mul_sum]
    trans (∑ s0 : Fin 3, ∑ r2 : Fin 3, ∑ s1 : Fin 3, ∑ s2 : Fin 3,
      u0 r0 * u1 r1 * u2 r2 * (v0 s0 * v1 s1 * v2 s2 *
        (M r0 * adjPolar (M r1) (M s0) * M s1 * adjPolar (M r2) (M s2)).trace))
    · refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun r2 _ =>
        Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => by ring
    · rw [Finset.sum_comm]
  have hstep : ∀ a b e : Fin 3,
      innerTrace (fun i => ∑ r : Fin 3, g1 i r • M r) a b e =
      g1.det * ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
        g1 a r0 * g1 b r1 * g1 e r2 * innerTrace M r0 r1 r2 := by
    intro a b e
    simp only [innerTrace]
    simp_rw [hlin6 (g1 a) (g1 b) (g1 e)]
    rw [s3Sum_sum' Finset.univ, Finset.mul_sum]; refine Finset.sum_congr rfl fun r0 _ => ?_
    rw [s3Sum_sum' Finset.univ, Finset.mul_sum]; refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [s3Sum_sum' Finset.univ, Finset.mul_sum]; refine Finset.sum_congr rfl fun r2 _ => ?_
    rw [s3Sum_mul_left', s3Sum_mul3_matrix']; ring
  simp only [fullTrace6]; simp_rw [hstep, s3Sum_mul_left', s3Sum_mul3_matrix']; ring

private theorem fullTrace6_sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) :
    fullTrace6 (sl3Act g1 g2 M) = g1.det ^ 2 * g2.det ^ 4 * fullTrace6 M := by
  have h := fullTrace6_g1 g1 (fun i => g2 * M i * g2.transpose)
  rw [fullTrace6_g2, ← mul_assoc] at h
  exact h

/-! ### Section 5: Real Orthogonal Diagonalization to `N_5(t, x, y, z, w)` and Exact Identities -/

private def normalFormN5 {R : Type*} [CommRing R] (t x y z w : R) : MatTriple R :=
  ![ ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
     ![![0, 0, 0], ![0, 1, 0], ![0, 0, t]],
     ![![0, x, y], ![x, 0, z], ![y, z, w]] ]

private lemma isSymTriple_normalFormN5 {R : Type*} [CommRing R] (t x y z w : R) :
    IsSymTriple (normalFormN5 t x y z w) := by
  intro i; ext r c; revert i r c; simp only [forall_fin3]; repeat' apply And.intro
  all_goals rfl

private lemma a4Int_normalFormN5 {R : Type*} [CommRing R] (t x y z w : R) :
    a4Int (normalFormN5 t x y z w) =
      t * (1 - t) * (y ^ 2 * z ^ 2 - x * y * z * w - x ^ 2 * y ^ 2 +
        t * x ^ 2 * y ^ 2 - t * x ^ 2 * z ^ 2) := by
  let colPerm : Equiv.Perm (Fin 6) :=
    { toFun := ![0, 1, 3, 2, 4, 5], invFun := ![0, 1, 3, 2, 4, 5]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hsign : (Equiv.Perm.sign colPerm : ℤ) = -1 := by decide
  let M6 := adj6x6 (normalFormN5 t x y z w)
  let B := M6.submatrix id colPerm
  have hdetB : B.det = -M6.det := by
    rw [show B = M6.submatrix id colPerm from rfl, Matrix.det_permute', hsign]
    simp
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
    { toFun := fun s => match s with | Sum.inl i => ![0, 1, 2] i | Sum.inr i => ![3, 4, 5] i
      invFun := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2]
      left_inv := by
        intro s; cases s with | inl i => fin_cases i <;> rfl | inr i => fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  let Bsum := B.submatrix e e
  have hdetBsum : Bsum.det = B.det := Matrix.det_submatrix_equiv_self e B
  let B11 : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j => B (e (Sum.inl i)) (e (Sum.inl j))
  let B12 : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j => B (e (Sum.inl i)) (e (Sum.inr j))
  let B22 : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j => B (e (Sum.inr i)) (e (Sum.inr j))
  have hBsum_eq : Bsum = Matrix.fromBlocks B11 B12 0 B22 := by
    ext i j
    cases i with
    | inl i => cases j with | inl j => rfl | inr j => rfl
    | inr i =>
      cases j with
      | inr j => rfl
      | inl j =>
        change B (e (Sum.inr i)) (e (Sum.inl j)) = 0
        revert i j; simp only [forall_fin3]; repeat' apply And.intro
        all_goals
          simp only [B, Matrix.submatrix_apply, id_eq, e, colPerm, Equiv.coe_fn_mk, Matrix.cons_val]
          simp only [M6, adj6x6, normalFormN5, mulLinQuad, Pi.sub_apply, Matrix.cons_val]
          ring
  have hdet_prod : B.det = B11.det * B22.det := by
    rw [← hdetBsum, hBsum_eq, Matrix.det_fromBlocks_zero₂₁]
  have hB11 : B11.det = -t * (1 - t) := by
    rw [Matrix.det_fin_three]
    simp only [B11, Matrix.of_apply, B, Matrix.submatrix_apply, id_eq, e, colPerm,
      Equiv.coe_fn_mk, Matrix.cons_val]
    simp only [M6, adj6x6, normalFormN5, mulLinQuad, Pi.sub_apply, Matrix.cons_val]; ring
  have hB22 : B22.det = -(y ^ 2 * z ^ 2 - x * y * z * w - x ^ 2 * y ^ 2 +
      t * x ^ 2 * y ^ 2 - t * x ^ 2 * z ^ 2) := by
    rw [Matrix.det_fin_three]
    simp only [B22, Matrix.of_apply, B, Matrix.submatrix_apply, id_eq, e, colPerm,
      Equiv.coe_fn_mk, Matrix.cons_val]
    simp only [M6, adj6x6, normalFormN5, mulLinQuad, Pi.sub_apply, Matrix.cons_val]; ring
  rw [a4Int]; change -M6.det = _; rw [← hdetB, hdet_prod, hB11, hB22]; ring

private lemma fourA2Int_normalFormN5 {R : Type*} [CommRing R] (t x y z w : R) :
    fourA2Int (normalFormN5 t x y z w) =
      w ^ 2 + 4 * (1 - t) * y ^ 2 + 4 * t * z ^ 2 + 4 * t * (t - 1) * x ^ 2 := by
  let N := normalFormN5 t x y z w
  have hB10 : adjPolar (N 1) (N 0) = ![![t + 1, 0, 0], ![0, t, 0], ![0, 0, 1]] := by
    ext i j; simp only [adjPolar, Matrix.sub_apply, Matrix.adjugate_fin_three, Matrix.add_apply,
      Matrix.of_apply]; revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp only [N, normalFormN5, Matrix.cons_val]; ring
  have hB11 : adjPolar (N 1) (N 1) = ![![2 * t, 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
    ext i j; simp only [adjPolar, Matrix.sub_apply, Matrix.adjugate_fin_three, Matrix.add_apply,
      Matrix.of_apply]; revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp only [N, normalFormN5, Matrix.cons_val]; ring
  have hB12 : adjPolar (N 1) (N 2) = ![![w, -t * x, -y], ![-t * x, 0, 0], ![-y, 0, 0]] := by
    ext i j; simp only [adjPolar, Matrix.sub_apply, Matrix.adjugate_fin_three, Matrix.add_apply,
      Matrix.of_apply]; revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp only [N, normalFormN5, Matrix.cons_val]; ring
  have hB20 : adjPolar (N 2) (N 0) = ![![w, -x, -y], ![-x, w, -z], ![-y, -z, 0]] := by
    ext i j; simp only [adjPolar, Matrix.sub_apply, Matrix.adjugate_fin_three, Matrix.add_apply,
      Matrix.of_apply]; revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp only [N, normalFormN5, Matrix.cons_val]; ring
  have hB21 : adjPolar (N 2) (N 1) = adjPolar (N 1) (N 2) := adjPolar_symm _ _
  have hB22 : adjPolar (N 2) (N 2) =
      ![![-2 * z ^ 2, 2 * y * z - 2 * x * w, 2 * x * z],
        ![2 * y * z - 2 * x * w, -2 * y ^ 2, 2 * x * y],
        ![2 * x * z, 2 * x * y, -2 * x ^ 2]] := by
    ext i j; simp only [adjPolar, Matrix.sub_apply, Matrix.adjugate_fin_three, Matrix.add_apply,
      Matrix.of_apply]; revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp only [N, normalFormN5, Matrix.cons_val]; ring
  have hN0 : N 0 = 1 := by
    ext i j; revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp [N, normalFormN5]
  have htr : ∀ A B C : Matrix (Fin 3) (Fin 3) R,
      (A * B * C).trace =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A i j * B j k * C k i := by
    intro A B C
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  change s3Sum (fun c d f => (N 0 * adjPolar (N 1) (N c) * N d * adjPolar (N 2) (N f)).trace) = _
  simp_rw [hN0, one_mul, htr]
  simp only [s3Sum, hB10, hB11, hB12, hB20, hB21, hB22]
  simp only [Fin.sum_univ_three, N, normalFormN5, Matrix.cons_val,
    zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  ring

private lemma cubicCoeffs_normalFormN5 {R : Type*} [CommRing R] (t x y z w : R) :
    cubicCoeffs (normalFormN5 t x y z w) =
      ![1, 0, 2 * x * y * z - x ^ 2 * w, 1 + t, w, t, 0, -(x ^ 2 + y ^ 2 + z ^ 2),
        -(t * x ^ 2 + y ^ 2), w] := by
  ext k; revert k; simp only [forall_fin10]; repeat' apply And.intro
  all_goals
    simp only [cubicCoeffs, tripleDet, normalFormN5, Matrix.cons_val]
    ring

private lemma aronholdS_normalFormN5 {R : Type*} [CommRing R] (t x y z w : R) :
    aronholdS (cubicCoeffs (normalFormN5 t x y z w)) =
      24 * ((w ^ 2 + 4 * (1 - t) * y ^ 2 + 4 * t * z ^ 2 + 4 * t * (t - 1) * x ^ 2) ^ 2 -
        48 * (t * (1 - t) * (y ^ 2 * z ^ 2 - x * y * z * w - x ^ 2 * y ^ 2 +
          t * x ^ 2 * y ^ 2 - t * x ^ 2 * z ^ 2))) := by
  rw [cubicCoeffs_normalFormN5]
  simp only [aronholdS, Matrix.cons_val]
  ring

private lemma invI6_normalFormN5 {R : Type*} [CommRing R] (t x y z w : R) :
    invI6 (normalFormN5 t x y z w) =
      -6 * (w ^ 2 + 4 * (1 - t) * y ^ 2 + 4 * t * z ^ 2 + 4 * t * (t - 1) * x ^ 2) := by
  simp only [invI6, s3Sum, tripleDet, normalFormN5, Matrix.cons_val,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one]
  ring

private def vec18OfSymTriple {R : Type*} (M : MatTriple R) : Fin 18 → R :=
  ![M 0 0 0, M 0 0 1, M 0 0 2, M 0 1 1, M 0 1 2, M 0 2 2,
    M 1 0 0, M 1 0 1, M 1 0 2, M 1 1 1, M 1 1 2, M 1 2 2,
    M 2 0 0, M 2 0 1, M 2 0 2, M 2 1 1, M 2 1 2, M 2 2 2]

private def symTripleOfVec18 {R : Type*} (v : Fin 18 → R) : MatTriple R :=
  ![ ![![v 0, v 1, v 2], ![v 1, v 3, v 4], ![v 2, v 4, v 5]],
     ![![v 6, v 7, v 8], ![v 7, v 9, v 10], ![v 8, v 10, v 11]],
     ![![v 12, v 13, v 14], ![v 13, v 15, v 16], ![v 14, v 16, v 17]] ]

private lemma isSymTriple_symTripleOfVec18 {R : Type*} (v : Fin 18 → R) :
    IsSymTriple (symTripleOfVec18 v) := by
  intro i; ext r c; revert i r c; simp only [forall_fin3]; repeat' apply And.intro
  all_goals rfl

private noncomputable def genericSymTriple : MatTriple (MvPolynomial (Fin 18) ℤ) :=
  symTripleOfVec18 fun i => MvPolynomial.X i

private lemma mapTriple_aeval_genericSymTriple {S : Type*} [CommRing S] {N : MatTriple S}
    (hN : IsSymTriple N) :
    mapTriple (MvPolynomial.aeval (vec18OfSymTriple N)).toRingHom genericSymTriple = N := by
  have h10 : ∀ k : Fin 3, N k 1 0 = N k 0 1 := fun k => by
    simpa using congrFun (congrFun (hN k) 0) 1
  have h20 : ∀ k : Fin 3, N k 2 0 = N k 0 2 := fun k => by
    simpa using congrFun (congrFun (hN k) 0) 2
  have h21 : ∀ k : Fin 3, N k 2 1 = N k 1 2 := fun k => by
    simpa using congrFun (congrFun (hN k) 1) 2
  ext k i j
  rw [mapTriple, Matrix.map_apply]
  revert k i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals simp [genericSymTriple, symTripleOfVec18, vec18OfSymTriple, h10, h20, h21]

private def charpolyDisc3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  let c1 := A.trace
  let c2 := A.adjugate.trace
  let c3 := A.det
  c1 ^ 2 * c2 ^ 2 - 4 * c2 ^ 3 - 4 * c1 ^ 3 * c3 - 27 * c3 ^ 2 + 18 * c1 * c2 * c3

private lemma charpolyDisc3_diagonal {R : Type*} [CommRing R] (d : Fin 3 → R) :
    charpolyDisc3 (Matrix.diagonal d) =
      (d 0 - d 1) ^ 2 * (d 0 - d 2) ^ 2 * (d 1 - d 2) ^ 2 := by
  simp only [charpolyDisc3, Matrix.trace, Matrix.diag, Matrix.adjugate_fin_three,
    Matrix.det_fin_three, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val, ↓reduceIte, Fin.isValue]
  norm_num
  ring

private lemma exists_sl3Act_normalFormN5_real {M : MatTriple ℝ} (hM : IsSymTriple M)
    (hpos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < dotProduct v (M 0 *ᵥ v))
    (hdisc : ∀ (g : Matrix (Fin 3) (Fin 3) ℝ), g * M 0 * g.transpose = 1 →
      charpolyDisc3 (g * M 1 * g.transpose) ≠ 0) :
    ∃ (g1 g2 : Matrix (Fin 3) (Fin 3) ℝ) (t x y z w : ℝ),
      g1.det ≠ 0 ∧ g2.det ≠ 0 ∧ sl3Act g1 g2 M = normalFormN5 t x y z w := by
  have hH0 : (M 0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM 0
  let U0 : Matrix (Fin 3) (Fin 3) ℝ := (hH0.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU0_star : star U0 = U0.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U0
  have hU0_starT : star U0.transpose = U0 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
  have hdiag0 : U0.transpose * M 0 * U0 = Matrix.diagonal hH0.eigenvalues := by
    have h := hH0.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, U0, hU0_star, hU0_starT, Function.comp_def] using h
  have heig_pos : ∀ i : Fin 3, 0 < hH0.eigenvalues i := by
    intro i
    have hbv : ⇑(hH0.eigenvectorBasis i) ≠ 0 := by
      intro hz
      have hz' : hH0.eigenvectorBasis i = 0 := PiLp.ext (congrFun hz)
      have h1 := hH0.eigenvectorBasis.orthonormal.1 i
      rw [hz', norm_zero] at h1; norm_num at h1
    have heq := hH0.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at heq
    rw [heq]; exact hpos (⇑(hH0.eigenvectorBasis i)) hbv
  let Dinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal fun i => (Real.sqrt (hH0.eigenvalues i))⁻¹
  let ga : Matrix (Fin 3) (Fin 3) ℝ := Dinv * U0.transpose
  have hga_M0 : ga * M 0 * ga.transpose = 1 := by
    have hD_tr : Dinv.transpose = Dinv := Matrix.diagonal_transpose _
    calc ga * M 0 * ga.transpose
        = Dinv * (U0.transpose * M 0 * U0) * Dinv := by
            simp only [ga, Matrix.transpose_mul, Matrix.transpose_transpose, hD_tr,
              Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal hH0.eigenvalues * Dinv := by rw [hdiag0]
      _ = Matrix.diagonal fun i =>
            (Real.sqrt (hH0.eigenvalues i))⁻¹ * hH0.eigenvalues i *
              (Real.sqrt (hH0.eigenvalues i))⁻¹ := by simp only [Dinv, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            rw [← Matrix.diagonal_one]; congr 1; ext i
            have hs : Real.sqrt (hH0.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (heig_pos i)).ne'
            have hsq := Real.mul_self_sqrt (heig_pos i).le
            field_simp [hs]; linarith
  have hga_det : ga.det ≠ 0 := by
    have h1 := congrArg Matrix.det hga_M0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    intro h0; rw [h0, zero_mul, zero_mul] at h1; norm_num at h1
  let M1' := ga * M 1 * ga.transpose
  have hH1 : M1'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [M1', Matrix.transpose_mul, Matrix.transpose_transpose, hM 1, Matrix.mul_assoc]
  let U1 : Matrix (Fin 3) (Fin 3) ℝ := (hH1.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU1_star : star U1 = U1.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U1
  have hU1_starT : star U1.transpose = U1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
  have hU1_mul : U1.transpose * U1 = 1 := by
    rw [← hU1_star]; exact Unitary.coe_star_mul_self hH1.eigenvectorUnitary
  have hdiag1 : U1.transpose * M1' * U1 = Matrix.diagonal hH1.eigenvalues := by
    have h := hH1.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, U1, hU1_star, hU1_starT, Function.comp_def] using h
  let g2 : Matrix (Fin 3) (Fin 3) ℝ := U1.transpose * ga
  have hg2_det : g2.det ≠ 0 := by
    rw [Matrix.det_mul]
    have hU1_det : U1.transpose.det ≠ 0 := by
      have h1 := congrArg Matrix.det hU1_mul
      rw [Matrix.det_mul, Matrix.det_one] at h1
      intro h0; rw [h0, zero_mul] at h1; norm_num at h1
    exact mul_ne_zero hU1_det hga_det
  have hg2_M0 : g2 * M 0 * g2.transpose = 1 := by
    calc g2 * M 0 * g2.transpose
        = U1.transpose * (ga * M 0 * ga.transpose) * U1 := by
            simp only [g2, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hga_M0, Matrix.mul_one, hU1_mul]
  have hg2_M1 : g2 * M 1 * g2.transpose = Matrix.diagonal hH1.eigenvalues := by
    calc g2 * M 1 * g2.transpose
        = U1.transpose * M1' * U1 := by
            simp only [g2, M1', Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal hH1.eigenvalues := hdiag1
  have hd_disc : charpolyDisc3 (Matrix.diagonal hH1.eigenvalues) ≠ 0 := by
    rw [← hg2_M1]; exact hdisc g2 hg2_M0
  rw [charpolyDisc3_diagonal] at hd_disc
  have hd01 : hH1.eigenvalues 1 - hH1.eigenvalues 0 ≠ 0 := by
    intro h; apply hd_disc
    have : hH1.eigenvalues 0 - hH1.eigenvalues 1 = 0 := by linarith
    rw [this]; ring
  let d0 := hH1.eigenvalues 0
  let d1 := hH1.eigenvalues 1
  let d2 := hH1.eigenvalues 2
  let t := (d2 - d0) / (d1 - d0)
  let M2' := g2 * M 2 * g2.transpose
  have hM2'_sym : M2'.transpose = M2' := by
    simp only [M2', Matrix.transpose_mul, Matrix.transpose_transpose, hM 2, Matrix.mul_assoc]
  let a := M2' 0 0; let b := M2' 1 1; let c := M2' 2 2
  let g1 : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![1, 0, 0],
      ![-d0 / (d1 - d0), 1 / (d1 - d0), 0],
      ![-a + (b - a) * d0 / (d1 - d0), -(b - a) / (d1 - d0), 1]]
  have hg1_det : g1.det ≠ 0 := by
    have hdet : g1.det = 1 / (d1 - d0) := by
      rw [Matrix.det_fin_three]; simp only [g1, Matrix.cons_val]; ring
    rw [hdet]; exact one_div_ne_zero hd01
  refine ⟨g1, g2, t, M2' 0 1, M2' 0 2, M2' 1 2, c - a - (b - a) * t, hg1_det, hg2_det, ?_⟩
  have h10 : M2' 1 0 = M2' 0 1 := by simpa using congrFun (congrFun hM2'_sym 0) 1
  have h20 : M2' 2 0 = M2' 0 2 := by simpa using congrFun (congrFun hM2'_sym 0) 2
  have h21 : M2' 2 1 = M2' 1 2 := by simpa using congrFun (congrFun hM2'_sym 1) 2
  ext k i j
  simp only [sl3Act, Fin.sum_univ_three, hg2_M0, hg2_M1]
  change (g1 k 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    g1 k 1 • Matrix.diagonal hH1.eigenvalues + g1 k 2 • M2') i j =
    normalFormN5 t (M2' 0 1) (M2' 0 2) (M2' 1 2) (c - a - (b - a) * t) k i j
  revert k i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals
    simp only [g1, normalFormN5, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.cons_val, smul_eq_mul, h10, h20, h21, a, b, c, t, d0, d1, d2]
    norm_num
    first | done | (field_simp [hd01]; ring)

private theorem mvPolynomial_symTriple_eq_zero_of_normalFormN5
    (P : MvPolynomial (Fin 18) ℤ) (w1 w2 : ℕ)
    (hinv : ∀ (g1 g2 : Matrix (Fin 3) (Fin 3) ℝ) (M : MatTriple ℝ), IsSymTriple M →
      MvPolynomial.aeval (vec18OfSymTriple (sl3Act g1 g2 M)) P =
        g1.det ^ w1 * g2.det ^ w2 * MvPolynomial.aeval (vec18OfSymTriple M) P)
    (hN5 : ∀ t x y z w : ℝ,
      MvPolynomial.aeval (vec18OfSymTriple (normalFormN5 t x y z w)) P = 0) :
    P = 0 := by
  let c0 : Fin 18 → ℝ := ![1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0]
  let Q : (Fin 18 → ℝ) → ℝ := fun v =>
    let M := symTripleOfVec18 v
    let d := (M 0).det
    let s1 := (M 1 * (M 0).adjugate).trace
    let s2 := ((M 1).adjugate * M 0).trace
    let s3 := (M 1).det
    s1 ^ 2 * s2 ^ 2 - 4 * d * s2 ^ 3 - 4 * s1 ^ 3 * s3 -
      27 * d ^ 2 * s3 ^ 2 + 18 * d * s1 * s2 * s3
  have hQ_cont : Continuous Q := by
    have hent : ∀ (k i j : Fin 3), Continuous (fun v : Fin 18 → ℝ => symTripleOfVec18 v k i j) := by
      intro k i j; revert k i j; simp only [forall_fin3]; repeat' apply And.intro
      all_goals exact continuous_apply _
    have hdet : ∀ k : Fin 3, Continuous (fun v : Fin 18 → ℝ => (symTripleOfVec18 v k).det) := by
      intro k; simp_rw [Matrix.det_fin_three]; fun_prop
    have hadj : ∀ (k i j : Fin 3),
        Continuous (fun v : Fin 18 → ℝ => (symTripleOfVec18 v k).adjugate i j) := by
      intro k i j; simp_rw [Matrix.adjugate_fin_three]
      revert i j; simp only [forall_fin3]; repeat' apply And.intro
      all_goals simp only [Matrix.of_apply, Matrix.cons_val]; fun_prop
    have hs1 : Continuous (fun v : Fin 18 → ℝ =>
        (symTripleOfVec18 v 1 * (symTripleOfVec18 v 0).adjugate).trace) := by
      simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]; fun_prop
    have hs2 : Continuous (fun v : Fin 18 → ℝ =>
        ((symTripleOfVec18 v 1).adjugate * symTripleOfVec18 v 0).trace) := by
      simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]; fun_prop
    dsimp only [Q]; fun_prop
  have hQc0 : Q c0 = 4 := by
    dsimp only [Q]
    rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.adjugate_fin_three,
      Matrix.adjugate_fin_three]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
    simp only [c0, symTripleOfVec18, Matrix.cons_val]
    norm_num
  have hopen : IsOpen {v : Fin 18 → ℝ | Q v ≠ 0} := isOpen_ne_fun hQ_cont continuous_const
  have hc0_mem : c0 ∈ {v : Fin 18 → ℝ | Q v ≠ 0} := show Q c0 ≠ 0 by rw [hQc0]; norm_num
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen c0 hc0_mem
  let ε : ℝ := min (1 / 4) δ
  have hε_pos : 0 < ε := lt_min (by norm_num) hδ_pos
  apply mvPolynomial_int_eq_zero_of_box P c0 ε hε_pos
  intro v hv
  let M := symTripleOfVec18 v
  have hM : IsSymTriple M := isSymTriple_symTripleOfVec18 v
  have hdist : dist v c0 < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro i; rw [Real.dist_eq]; exact lt_of_lt_of_le (hv i) (min_le_right _ _)
  have hQv_ne : Q v ≠ 0 := hball hdist
  have hv_quarter : ∀ i : Fin 18, |v i - c0 i| < 1 / 4 :=
    fun i => lt_of_lt_of_le (hv i) (min_le_left _ _)
  have hpos : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < dotProduct u (M 0 *ᵥ u) := by
    intro u hu
    have hu2 : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      exact hu (by ext i; fin_cases i <;> assumption)
    have h00 : 3 / 4 < v 0 := by linarith [(abs_lt.mp (by simpa [c0] using hv_quarter 0)).1]
    have h11 : 3 / 4 < v 3 := by linarith [(abs_lt.mp (by simpa [c0] using hv_quarter 3)).1]
    have h22 : 3 / 4 < v 5 := by linarith [(abs_lt.mp (by simpa [c0] using hv_quarter 5)).1]
    have h01 : |v 1| < 1 / 4 := by simpa [c0] using hv_quarter 1
    have h02 : |v 2| < 1 / 4 := by simpa [c0] using hv_quarter 2
    have h12 : |v 4| < 1 / 4 := by simpa [c0] using hv_quarter 4
    have hdot : dotProduct u (M 0 *ᵥ u) =
        v 0 * u 0 ^ 2 + v 3 * u 1 ^ 2 + v 5 * u 2 ^ 2 +
        2 * v 1 * u 0 * u 1 + 2 * v 2 * u 0 * u 2 + 2 * v 4 * u 1 * u 2 := by
      simp only [M, symTripleOfVec18, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.cons_val]; ring
    rw [hdot]
    have h1 : -(1 / 4) * (u 0 ^ 2 + u 1 ^ 2) ≤ 2 * v 1 * u 0 * u 1 := by
      have := abs_lt.mp h01; nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 0 + u 1)]
    have h2 : -(1 / 4) * (u 0 ^ 2 + u 2 ^ 2) ≤ 2 * v 2 * u 0 * u 2 := by
      have := abs_lt.mp h02; nlinarith [sq_nonneg (u 0 - u 2), sq_nonneg (u 0 + u 2)]
    have h3 : -(1 / 4) * (u 1 ^ 2 + u 2 ^ 2) ≤ 2 * v 4 * u 1 * u 2 := by
      have := abs_lt.mp h12; nlinarith [sq_nonneg (u 1 - u 2), sq_nonneg (u 1 + u 2)]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hdisc : ∀ (g : Matrix (Fin 3) (Fin 3) ℝ), g * M 0 * g.transpose = 1 →
      charpolyDisc3 (g * M 1 * g.transpose) ≠ 0 := by
    intro g hg
    have hdet_eq : g.det ^ 2 * (M 0).det = 1 := by
      have h1 := congrArg Matrix.det hg
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      linarith [sq g.det]
    have hd_ne : (M 0).det ≠ 0 := by
      intro hd0; rw [hd0, mul_zero] at hdet_eq; norm_num at hdet_eq
    have hg_ne : g.det ≠ 0 := by
      intro hg0; rw [hg0, zero_pow (by norm_num), zero_mul] at hdet_eq; norm_num at hdet_eq
    have hgtg : g.transpose * g = (M 0).det⁻¹ • (M 0).adjugate := by
      have h1 : g.adjugate * (g * M 0 * g.transpose) * g = g.adjugate * 1 * g := by rw [hg]
      have h2 : g.det • (M 0 * (g.transpose * g)) = g.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        calc g.det • (M 0 * (g.transpose * g))
            = (g.adjugate * g) * M 0 * g.transpose * g := by
                rw [Matrix.adjugate_mul]; simp only [Matrix.smul_mul, Matrix.one_mul,
                  Matrix.mul_assoc]
          _ = g.adjugate * (g * M 0 * g.transpose) * g := by simp only [Matrix.mul_assoc]
          _ = g.adjugate * 1 * g := h1
          _ = g.det • 1 := by rw [Matrix.mul_one, Matrix.adjugate_mul]
      have hinv : M 0 * (g.transpose * g) = 1 := by
        have := congrArg (fun X => g.det⁻¹ • X) h2
        simpa [smul_smul, inv_mul_cancel₀ hg_ne] using this
      have h3 : (M 0).adjugate * (M 0 * (g.transpose * g)) = (M 0).adjugate := by
        rw [hinv, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h3
      have h4 := congrArg (fun X => (M 0).det⁻¹ • X) h3
      simpa [smul_smul, inv_mul_cancel₀ hd_ne] using h4
    have htr1 : (M 0).det * (g * M 1 * g.transpose).trace = (M 1 * (M 0).adjugate).trace := by
      have hc : (g * M 1 * g.transpose).trace = (M 1 * (g.transpose * g)).trace := by
        rw [Matrix.trace_mul_comm (g * M 1) g.transpose, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (g.transpose * g) (M 1)]
      rw [hc, hgtg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      field_simp [hd_ne]
    have htr2 : (M 0).det * (g * M 1 * g.transpose).adjugate.trace =
        ((M 1).adjugate * M 0).trace := by
      have hadj_gtg : g.adjugate * g.transpose.adjugate = (M 0).det⁻¹ • M 0 := by
        rw [← Matrix.adjugate_mul_distrib, hgtg, Matrix.adjugate_smul, Matrix.adjugate_adjugate']
        simp only [Fintype.card_fin, smul_smul]
        congr 1
        norm_num
        field_simp [hd_ne]
      have hc : (g * M 1 * g.transpose).adjugate.trace =
          ((M 1).adjugate * (g.adjugate * g.transpose.adjugate)).trace := by
        rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
          Matrix.trace_mul_comm g.transpose.adjugate, Matrix.mul_assoc]
      rw [hc, hadj_gtg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      field_simp [hd_ne]
    have hdet3 : (M 0).det * (g * M 1 * g.transpose).det = (M 1).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc (M 0).det * (g.det * (M 1).det * g.det) = (g.det ^ 2 * (M 0).det) * (M 1).det := by ring
        _ = (M 1).det := by rw [hdet_eq, one_mul]
    have hQ_eq : (M 0).det ^ 4 * charpolyDisc3 (g * M 1 * g.transpose) = Q v := by
      dsimp only [charpolyDisc3, Q, M]
      set d := (M 0).det; set c1 := (g * M 1 * g.transpose).trace
      set c2 := (g * M 1 * g.transpose).adjugate.trace; set c3 := (g * M 1 * g.transpose).det
      calc d ^ 4 * (c1 ^ 2 * c2 ^ 2 - 4 * c2 ^ 3 - 4 * c1 ^ 3 * c3 - 27 * c3 ^ 2 +
              18 * c1 * c2 * c3)
          = (d * c1) ^ 2 * (d * c2) ^ 2 - 4 * d * (d * c2) ^ 3 - 4 * (d * c1) ^ 3 * (d * c3) -
            27 * d ^ 2 * (d * c3) ^ 2 + 18 * d * (d * c1) * (d * c2) * (d * c3) := by ring
        _ = _ := by rw [htr1, htr2, hdet3]
    intro h0; rw [h0, mul_zero] at hQ_eq; exact hQv_ne hQ_eq.symm
  obtain ⟨g1, g2, t, x, y, z, w, hg1, hg2, hact⟩ :=
    exists_sl3Act_normalFormN5_real hM hpos hdisc
  have h0 : g1.det ^ w1 * g2.det ^ w2 * MvPolynomial.aeval (vec18OfSymTriple M) P = 0 := by
    rw [← hinv g1 g2 M hM, hact]; exact hN5 t x y z w
  have hvec : vec18OfSymTriple M = v := by ext i; fin_cases i <;> rfl
  rw [hvec] at h0
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero w1 hg1) (pow_ne_zero w2 hg2))

/-! ### Section 6: Universal Polynomial Identities and Integral Certification -/

private lemma map_invI6 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : MatTriple R) :
    f (invI6 M) = invI6 (mapTriple f M) := by
  have htd : ∀ a b c j0 j1 j2,
      f (tripleDet M a b c j0 j1 j2) = tripleDet (mapTriple f M) a b c j0 j1 j2 := by
    intro a b c j0 j1 j2
    simp only [tripleDet, mapTriple, Matrix.map_apply, map_add, map_sub, map_mul]
  have hs3 : ∀ g : Fin 3 → Fin 3 → Fin 3 → R,
      f (s3Sum g) = s3Sum fun a b c => f (g a b c) := fun g => by
    simp only [s3Sum, map_add, map_sub]
  simp only [invI6]
  simp_rw [hs3, map_mul, htd]

private lemma map_aronholdS_cubicCoeffs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : MatTriple R) :
    f (aronholdS (cubicCoeffs M)) = aronholdS (cubicCoeffs (mapTriple f M)) := by
  have hc : ∀ k : Fin 10, f (cubicCoeffs M k) = cubicCoeffs (mapTriple f M) k := by
    intro k; revert k; simp only [forall_fin10]; repeat' apply And.intro
    all_goals
      simp only [cubicCoeffs, tripleDet, mapTriple, Matrix.cons_val, Matrix.map_apply,
        map_add, map_sub, map_mul]
  simp only [aronholdS, map_add, map_sub, map_mul, map_neg, map_ofNat, hc]

/-- Ring-homomorphism naturality of `adj6x6`. -/
theorem map_adj6x6 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : MatTriple R) :
    (adj6x6 M).map f = adj6x6 (mapTriple f M) := by
  ext i j
  rw [Matrix.map_apply]
  revert i j; simp only [forall_fin6]; repeat' apply And.intro
  all_goals
    simp only [adj6x6, mulLinQuad, mapTriple, Matrix.map_apply, Pi.sub_apply, Matrix.cons_val,
      map_add, map_sub, map_mul]

/-- Ring-homomorphism naturality of `a4Int`. -/
theorem map_a4Int {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : MatTriple R) :
    f (a4Int M) = a4Int (mapTriple f M) := by
  simp only [a4Int, map_neg, RingHom.map_det, RingHom.mapMatrix_apply, map_adj6x6]

/-- Ring-homomorphism naturality of `fourA2Int`. -/
theorem map_fourA2Int {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : MatTriple R) :
    f (fourA2Int M) = fourA2Int (mapTriple f M) := by
  have hadjP : ∀ X Y : Matrix (Fin 3) (Fin 3) R,
      (adjPolar X Y).map f = adjPolar (X.map f) (Y.map f) := by
    intro X Y
    change f.mapMatrix ((X + Y).adjugate - X.adjugate - Y.adjugate) = _
    rw [map_sub, map_sub, RingHom.map_adjugate, RingHom.map_adjugate, RingHom.map_adjugate,
      map_add]
    rfl
  have htr : ∀ c d f' : Fin 3,
      f (M 0 * adjPolar (M 1) (M c) * M d * adjPolar (M 2) (M f')).trace =
      (mapTriple f M 0 * adjPolar (mapTriple f M 1) (mapTriple f M c) *
        mapTriple f M d * adjPolar (mapTriple f M 2) (mapTriple f M f')).trace := by
    intro c d f'
    have hmapM :
        (M 0 * adjPolar (M 1) (M c) * M d * adjPolar (M 2) (M f')).map f =
        mapTriple f M 0 * adjPolar (mapTriple f M 1) (mapTriple f M c) *
          mapTriple f M d * adjPolar (mapTriple f M 2) (mapTriple f M f') := by
      change f.mapMatrix _ = _
      simp only [map_mul, RingHom.mapMatrix_apply, hadjP, mapTriple]
    rw [← hmapM]
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  simp only [fourA2Int, s3Sum, map_add, map_sub, htr]

/-- Exact universal polynomial identity `invI6 M = -6 * fourA2Int M` on symmetric triples over
every commutative ring `R`. -/
theorem invI6_eq_neg_six_fourA2Int {R : Type*} [CommRing R] {M : MatTriple R}
    (hM : IsSymTriple M) : invI6 M = -6 * fourA2Int M := by
  let P : MvPolynomial (Fin 18) ℤ := invI6 genericSymTriple + 6 * fourA2Int genericSymTriple
  have hP : P = 0 := by
    apply mvPolynomial_symTriple_eq_zero_of_normalFormN5 P 2 4
    · intro g1 g2 N hN
      have hN' := isSymTriple_sl3Act g1 g2 hN
      change (MvPolynomial.aeval (vec18OfSymTriple (sl3Act g1 g2 N))).toRingHom P =
        g1.det ^ 2 * g2.det ^ 4 * (MvPolynomial.aeval (vec18OfSymTriple N)).toRingHom P
      simp only [P, map_add, map_mul, map_ofNat, map_invI6, map_fourA2Int,
        mapTriple_aeval_genericSymTriple hN', mapTriple_aeval_genericSymTriple hN]
      rw [← fullTrace6_eq_six_fourA2Int hN', ← fullTrace6_eq_six_fourA2Int hN,
        invI6_sl3Act, fullTrace6_sl3Act]
      ring
    · intro t x y z w
      change (MvPolynomial.aeval (vec18OfSymTriple (normalFormN5 t x y z w))).toRingHom P = 0
      simp only [P, map_add, map_mul, map_ofNat, map_invI6, map_fourA2Int,
        mapTriple_aeval_genericSymTriple (isSymTriple_normalFormN5 t x y z w),
        invI6_normalFormN5, fourA2Int_normalFormN5]
      ring
  have hspec : (MvPolynomial.aeval (vec18OfSymTriple M)).toRingHom P = 0 := by rw [hP, map_zero]
  simp only [P, map_add, map_mul, map_ofNat, map_invI6, map_fourA2Int,
    mapTriple_aeval_genericSymTriple hM] at hspec
  linear_combination hspec

/-- Exact `GL_3 × GL_3` relative invariance of `fourA2Int` over every commutative ring `R`. -/
theorem fourA2Int_sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    {M : MatTriple R} (hM : IsSymTriple M) :
    fourA2Int (sl3Act g1 g2 M) = g1.det ^ 2 * g2.det ^ 4 * fourA2Int M := by
  let Xv : Fin 36 → MvPolynomial (Fin 36) ℤ := MvPolynomial.X
  let G1 := mat3OfVec9 fun i => Xv ⟨i.1, by omega⟩
  let G2 := mat3OfVec9 fun i => Xv ⟨9 + i.1, by omega⟩
  let XM := symTripleOfVec18 fun i => Xv ⟨18 + i.1, by omega⟩
  have hXM : IsSymTriple XM := isSymTriple_symTripleOfVec18 _
  have h6 : (6 : MvPolynomial (Fin 36) ℤ) * fourA2Int (sl3Act G1 G2 XM) =
      6 * (G1.det ^ 2 * G2.det ^ 4 * fourA2Int XM) := by
    rw [← fullTrace6_eq_six_fourA2Int (isSymTriple_sl3Act G1 G2 hXM), fullTrace6_sl3Act,
      fullTrace6_eq_six_fourA2Int hXM]; ring
  have h6_ne : (6 : MvPolynomial (Fin 36) ℤ) ≠ 0 := fun h => by
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h
    rw [map_ofNat, map_zero] at this; norm_num at this
  have hpoly := mul_left_cancel₀ h6_ne h6
  let vals : Fin 36 → R := fun i =>
    if h1 : i.1 < 9 then vec9OfMat3 g1 ⟨i.1, h1⟩
    else if h2 : i.1 < 18 then vec9OfMat3 g2 ⟨i.1 - 9, by omega⟩
    else vec18OfSymTriple M ⟨i.1 - 18, by omega⟩
  let φ : MvPolynomial (Fin 36) ℤ →+* R := (MvPolynomial.aeval vals).toRingHom
  have hG1 : G1.map φ = g1 := by
    ext i j; rw [Matrix.map_apply]; revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp [G1, mat3OfVec9, vec9OfMat3, φ, vals, Xv]
  have hG2 : G2.map φ = g2 := by
    ext i j; rw [Matrix.map_apply]; revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp [G2, mat3OfVec9, vec9OfMat3, φ, vals, Xv]
  have h10 : ∀ k : Fin 3, M k 1 0 = M k 0 1 := fun k => by
    simpa using congrFun (congrFun (hM k) 0) 1
  have h20 : ∀ k : Fin 3, M k 2 0 = M k 0 2 := fun k => by
    simpa using congrFun (congrFun (hM k) 0) 2
  have h21 : ∀ k : Fin 3, M k 2 1 = M k 1 2 := fun k => by
    simpa using congrFun (congrFun (hM k) 1) 2
  have hMφ : mapTriple φ XM = M := by
    ext k i j; rw [mapTriple, Matrix.map_apply]
    revert k i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp [XM, symTripleOfVec18, vec18OfSymTriple, φ, vals, Xv, h10, h20, h21]
  have hsl3φ : mapTriple φ (sl3Act G1 G2 XM) = sl3Act g1 g2 M := by
    ext k i j
    simp only [mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum, map_mul]
    simp_rw [show ∀ a b, φ (G1 a b) =
      g1 a b from fun a b => by simpa using congrFun (congrFun hG1 a) b,
      show ∀ a b, φ (G2 a b) = g2 a b from fun a b => by simpa using congrFun (congrFun hG2 a) b,
      show ∀ r a b, φ (XM r a b) = M r a b from fun r a b => by
        simpa [mapTriple] using congrFun (congrFun (congrFun hMφ r) a) b]
  have hres := congrArg φ hpoly
  rw [map_fourA2Int, hsl3φ, map_mul, map_mul, map_pow, map_pow, RingHom.map_det, RingHom.map_det,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hG1, hG2, map_fourA2Int, hMφ] at hres
  exact hres

/-- Exact universal polynomial identity relating `a4Int`, `invI6`, and `aronholdS` on symmetric
triples over every commutative ring `R`:
`3456 * a4Int M = 2 * (invI6 M)^2 - 3 * aronholdS (cubicCoeffs M)`. -/
theorem a4Int_poly_identity {R : Type*} [CommRing R] {M : MatTriple R} (hM : IsSymTriple M) :
    3456 * a4Int M = 2 * (invI6 M) ^ 2 - 3 * aronholdS (cubicCoeffs M) := by
  let P : MvPolynomial (Fin 18) ℤ :=
    3456 * a4Int genericSymTriple -
      (2 * (invI6 genericSymTriple) ^ 2 - 3 * aronholdS (cubicCoeffs genericSymTriple))
  have hP : P = 0 := by
    apply mvPolynomial_symTriple_eq_zero_of_normalFormN5 P 4 8
    · intro g1 g2 N hN
      have hN' := isSymTriple_sl3Act g1 g2 hN
      change (MvPolynomial.aeval (vec18OfSymTriple (sl3Act g1 g2 N))).toRingHom P =
        g1.det ^ 4 * g2.det ^ 8 * (MvPolynomial.aeval (vec18OfSymTriple N)).toRingHom P
      simp only [P, map_sub, map_mul, map_pow, map_ofNat, map_a4Int, map_invI6,
        map_aronholdS_cubicCoeffs, mapTriple_aeval_genericSymTriple hN',
        mapTriple_aeval_genericSymTriple hN, a4Int_sl3Act g1 g2 hN, invI6_sl3Act, aronholdS_sl3Act]
      ring
    · intro t x y z w
      change (MvPolynomial.aeval (vec18OfSymTriple (normalFormN5 t x y z w))).toRingHom P = 0
      simp only [P, map_sub, map_mul, map_pow, map_ofNat, map_a4Int, map_invI6,
        map_aronholdS_cubicCoeffs,
        mapTriple_aeval_genericSymTriple (isSymTriple_normalFormN5 t x y z w),
        a4Int_normalFormN5, invI6_normalFormN5, aronholdS_normalFormN5]
      ring
  have hspec : (MvPolynomial.aeval (vec18OfSymTriple M)).toRingHom P = 0 := by rw [hP, map_zero]
  simp only [P, map_sub, map_mul, map_pow, map_ofNat, map_a4Int, map_invI6,
    map_aronholdS_cubicCoeffs, mapTriple_aeval_genericSymTriple hM] at hspec
  exact sub_eq_zero.mp hspec

/-- Exact certification over `ℤ`/`ℚ`: for every symmetric integral triple `M`,
`((fourA2Int M : ℤ) : ℚ) = 4 * invA2 M`. -/
theorem fourA2Int_eq_four_invA2 {M : MatTriple ℤ} (hM : IsSymTriple M) :
    ((fourA2Int M : ℤ) : ℚ) = 4 * invA2 M := by
  simp only [invA2, invI6_eq_neg_six_fourA2Int hM]
  push_cast
  ring

/-- **HEADLINE IDENTITY**: For every symmetric integral triple `M : MatTriple ℤ`,
`invA4 M = ((-(adj6x6 M).det : ℤ) : ℚ)`. In particular, `invA4 M ∈ ℤ` identically! -/
theorem invA4_eq_neg_det_adj6x6 {M : MatTriple ℤ} (hM : IsSymTriple M) :
    invA4 M = ((-(adj6x6 M).det : ℤ) : ℚ) := by
  have hid : ((3456 * a4Int M : ℤ) : ℚ) =
      ((2 * (invI6 M) ^ 2 - 3 * aronholdS (cubicCoeffs M) : ℤ) : ℚ) := by
    exact_mod_cast a4Int_poly_identity hM
  simp only [invA4, invA2, a4Int] at hid ⊢
  push_cast at hid ⊢
  linarith

/-- Equivalent formulation `invA4 M = ((a4Int M : ℤ) : ℚ)`. -/
theorem invA4_eq_a4Int {M : MatTriple ℤ} (hM : IsSymTriple M) :
    invA4 M = ((a4Int M : ℤ) : ℚ) :=
  invA4_eq_neg_det_adj6x6 hM

end Papers.bhargava_ho_line2180_disproof

end
