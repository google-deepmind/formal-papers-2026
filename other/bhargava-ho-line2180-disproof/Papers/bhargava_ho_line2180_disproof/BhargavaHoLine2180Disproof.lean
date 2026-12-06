module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Disproof of Bhargava and Ho (arXiv:2207.03309v2, Proposition 8.5, Line 2180)

This standalone module proves end-to-end, directly from the literal polynomial invariants of
`V = R^3 ⊗ Sym_2(R^3)` under `GL_3 × GL_3`, the complete refutation of the squarefull-discriminant
implication in Bhargava and Ho (`arXiv:2207.03309v2`, Section 8.4, proof of Proposition 8.5,
line 2180), together with:

1. Literal definitions of `MatTriple R = Fin 3 → Matrix (Fin 3) (Fin 3) R`, `IsSymTriple`,
   `sl3Act`, the exact 10 ternary-cubic coefficients `cubicCoeffs`, the 25-term degree-4 Aronhold
   invariant `aronholdS`, the degree-6 invariant `invI6`, and the exact rational invariants
   `invA2`, `invA4`, `invDeltaPrime`, and `invDelta`.
2. Full symbolic proofs of `GL_3 × GL_3` relative invariance for `invI6` and `aronholdS`, yielding
   exact invariance `invA2_invA4_sl3_invariant` under the entire Bhargava-Ho group
   `G' = {(g1, g2) : g1.det * g2.det ^ 2 = 1}`, and the exact discriminant identity
   `associatedCurve_Δ_eq_invDelta` linking to Mathlib's `WeierstrassCurve.Δ`.
3. The universal prime-`p` disproof theorems `bhargava_ho_line2180_universal_disproof` (on the
   globally soluble family `irrTriple p 0`) and `bhargava_ho_line2180_kostant_disproof` (on the
   Kostant section `kostantTriple (p ^ 2)`).
4. Certified `ℚ`-irreducibility at `p = 7` via Mathlib's `WeierstrassCurve.Affine.Point` on
   `E_{7, 0} : y ^ 2 = x ^ 3 - x ^ 2 + 49 * x` (`Q7_Q_not_in_three_E70_Q` and
   `bhargava_ho_p7_irreducible_witness`, certifying `Q₇ ∉ 3 • E_{7, 0}(ℚ)` globally via the
   degree-9 multiplication-by-3 polynomial reduced modulo `17`).

All theorems depend solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

public section

namespace Papers.bhargava_ho_line2180_disproof

open scoped BigOperators Matrix

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

private lemma forall_fin10 {P : Fin 10 → Prop} :
    (∀ k : Fin 10, P k) ↔
      P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ k => match k with
     | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4
     | 5 => h5 | 6 => h6 | 7 => h7 | 8 => h8 | 9 => h9⟩

/-! ### Section 1: Representation `V = R^3 ⊗ Sym_2(R^3)`, Action, and Ternary Cubic -/

/-- A triple of `3 × 3` matrices over `R`, modeling `R^3 ⊗ Mat_{3 × 3}(R)`. -/
abbrev MatTriple (R : Type*) := Fin 3 → Matrix (Fin 3) (Fin 3) R

/-- Predicate that a triple of `3 × 3` matrices lies in `V(R) = R^3 ⊗ Sym_2(R^3)`. -/
@[expose] def IsSymTriple {R : Type*} (M : MatTriple R) : Prop :=
  ∀ i : Fin 3, (M i).transpose = M i

/-- Action of `(g1, g2) ∈ GL_3(R) × GL_3(R)` on `MatTriple R`:
`((g1, g2) · M)_i = ∑_r (g1)_{i, r} * (g2 * M_r * g2ᵀ)`. -/
@[expose] def sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) : MatTriple R :=
  fun i => ∑ r : Fin 3, g1 i r • (g2 * M r * g2.transpose)

/-- The `GL_3 × GL_3` action preserves the symmetric subspace `V(R) = R^3 ⊗ Sym_2(R^3)`. -/
private theorem isSymTriple_sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    {M : MatTriple R} (hM : IsSymTriple M) : IsSymTriple (sl3Act g1 g2 M) := by
  intro i
  simp only [sl3Act, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun r _ => by rw [hM r]

/-- The covariant ternary cubic form `f_M(x, y, z) = det(x M_0 + y M_1 + z M_2)`. -/
private def cubicEval {R : Type*} [CommRing R] (M : MatTriple R) (x y z : R) : R :=
  Matrix.det (x • M 0 + y • M 1 + z • M 2)

/-- Exact `GL_3 × GL_3` covariance of the ternary cubic `det(x M_0 + y M_1 + z M_2)`. -/
private theorem cubicEval_sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) (x y z : R) :
    cubicEval (sl3Act g1 g2 M) x y z =
      g2.det ^ 2 * cubicEval M
        (g1 0 0 * x + g1 1 0 * y + g1 2 0 * z)
        (g1 0 1 * x + g1 1 1 * y + g1 2 1 * z)
        (g1 0 2 * x + g1 1 2 * y + g1 2 2 * z) := by
  have hmat :
      x • sl3Act g1 g2 M 0 + y • sl3Act g1 g2 M 1 + z • sl3Act g1 g2 M 2 =
        g2 * ((g1 0 0 * x + g1 1 0 * y + g1 2 0 * z) • M 0 +
          (g1 0 1 * x + g1 1 1 * y + g1 2 1 * z) • M 1 +
          (g1 0 2 * x + g1 1 2 * y + g1 2 2 * z) • M 2) * g2.transpose := by
    ext r c
    simp only [sl3Act, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [cubicEval, cubicEval, hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- Exact `SL_3 × SL_3` covariance of the ternary cubic when `g2.det = 1`. -/
private theorem cubicEval_sl3Act_of_det_one {R : Type*} [CommRing R]
    (g1 g2 : Matrix (Fin 3) (Fin 3) R) (hg2 : g2.det = 1) (M : MatTriple R) (x y z : R) :
    cubicEval (sl3Act g1 g2 M) x y z =
      cubicEval M
        (g1 0 0 * x + g1 1 0 * y + g1 2 0 * z)
        (g1 0 1 * x + g1 1 1 * y + g1 2 1 * z)
        (g1 0 2 * x + g1 1 2 * y + g1 2 2 * z) := by
  rw [cubicEval_sl3Act, hg2, one_pow, one_mul]

/-- The `3 × 3` determinant of the matrix formed from column `j0` of `M a`, column `j1` of `M b`,
and column `j2` of `M c`. -/
@[expose] def tripleDet {R : Type*} [CommRing R] (M : MatTriple R)
    (a b c j0 j1 j2 : Fin 3) : R :=
  (M a 1 j0 * M b 2 j1 - M a 2 j0 * M b 1 j1) * M c 0 j2 +
  (M a 2 j0 * M b 0 j1 - M a 0 j0 * M b 2 j1) * M c 1 j2 +
  (M a 0 j0 * M b 1 j1 - M a 1 j0 * M b 0 j1) * M c 2 j2

/-- `tripleDet M a b c j0 j1 j2` equals the literal `Matrix.det` of the column matrix
`[col j0 (M a), col j1 (M b), col j2 (M c)]`. -/
private theorem tripleDet_eq_det {R : Type*} [CommRing R] (M : MatTriple R)
    (a b c j0 j1 j2 : Fin 3) :
    tripleDet M a b c j0 j1 j2 =
      Matrix.det (Matrix.of fun r k : Fin 3 =>
        match k with | 0 => M a r j0 | 1 => M b r j1 | 2 => M c r j2) := by
  rw [Matrix.det_fin_three]
  simp only [tripleDet, Matrix.of_apply]
  ring

/-- The 10 coefficients of `det(x M_0 + y M_1 + z M_2)`, ordered as
`[x^3, y^3, z^3, x^2 y, x^2 z, x y^2, y^2 z, x z^2, y z^2, x y z]`. -/
@[expose] def cubicCoeffs {R : Type*} [CommRing R] (M : MatTriple R) : Fin 10 → R :=
  ![tripleDet M 0 0 0 0 1 2,
    tripleDet M 1 1 1 0 1 2,
    tripleDet M 2 2 2 0 1 2,
    tripleDet M 0 0 1 0 1 2 + tripleDet M 0 1 0 0 1 2 + tripleDet M 1 0 0 0 1 2,
    tripleDet M 0 0 2 0 1 2 + tripleDet M 0 2 0 0 1 2 + tripleDet M 2 0 0 0 1 2,
    tripleDet M 0 1 1 0 1 2 + tripleDet M 1 0 1 0 1 2 + tripleDet M 1 1 0 0 1 2,
    tripleDet M 1 1 2 0 1 2 + tripleDet M 1 2 1 0 1 2 + tripleDet M 2 1 1 0 1 2,
    tripleDet M 0 2 2 0 1 2 + tripleDet M 2 0 2 0 1 2 + tripleDet M 2 2 0 0 1 2,
    tripleDet M 1 2 2 0 1 2 + tripleDet M 2 1 2 0 1 2 + tripleDet M 2 2 1 0 1 2,
    tripleDet M 0 1 2 0 1 2 + tripleDet M 0 2 1 0 1 2 + tripleDet M 1 0 2 0 1 2 +
      tripleDet M 1 2 0 0 1 2 + tripleDet M 2 0 1 0 1 2 + tripleDet M 2 1 0 0 1 2]

/-- Exact symbolic expansion of `det(x M_0 + y M_1 + z M_2)` in terms of `cubicCoeffs M`. -/
private theorem cubicEval_eq_expanded {R : Type*} [CommRing R] (M : MatTriple R) (x y z : R) :
    cubicEval M x y z =
      cubicCoeffs M 0 * x ^ 3 + cubicCoeffs M 1 * y ^ 3 + cubicCoeffs M 2 * z ^ 3 +
      cubicCoeffs M 3 * x ^ 2 * y + cubicCoeffs M 4 * x ^ 2 * z +
      cubicCoeffs M 5 * x * y ^ 2 + cubicCoeffs M 6 * y ^ 2 * z +
      cubicCoeffs M 7 * x * z ^ 2 + cubicCoeffs M 8 * y * z ^ 2 +
      cubicCoeffs M 9 * x * y * z := by
  rw [cubicEval, Matrix.det_fin_three]
  simp only [cubicCoeffs, Matrix.cons_val, tripleDet, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-! ### Section 2: Literal `SL_3 × SL_3` Invariants and Full `GL_3 × GL_3` Invariance Proofs -/

/-- Alternating sum over the symmetric group `S_3`. -/
@[expose] def s3Sum {R : Type*} [CommRing R] (f : Fin 3 → Fin 3 → Fin 3 → R) : R :=
  f 0 1 2 - f 0 2 1 - f 1 0 2 + f 1 2 0 + f 2 0 1 - f 2 1 0

/-- Levi-Civita sign `ε(r0, r1, r2) ∈ {-1, 0, 1}` on `Fin 3`. -/
private def permSign (r0 r1 r2 : Fin 3) : ℤ :=
  ![ ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
     ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
     ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] ] r0 r1 r2

private lemma s3Sum_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (F : ι → Fin 3 → Fin 3 → Fin 3 → R) :
    s3Sum (fun a b c => ∑ i ∈ s, F i a b c) = ∑ i ∈ s, s3Sum (F i) := by
  simp only [s3Sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma s3Sum_mul_right {R : Type*} [CommRing R] (f : Fin 3 → Fin 3 → Fin 3 → R) (C : R) :
    s3Sum (fun a b c => f a b c * C) = s3Sum f * C := by simp only [s3Sum]; ring

private lemma s3Sum_mul_left {R : Type*} [CommRing R] (C : R) (f : Fin 3 → Fin 3 → Fin 3 → R) :
    s3Sum (fun a b c => C * f a b c) = C * s3Sum f := by simp only [s3Sum]; ring

private lemma s3Sum_swap {R : Type*} [CommRing R]
    (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → R) :
    s3Sum (fun a b c => s3Sum (fun d e f => F a b c d e f)) =
      s3Sum (fun d e f => s3Sum (fun a b c => F a b c d e f)) := by simp only [s3Sum]; ring

private lemma s3Sum_swap12 {R : Type*} [CommRing R] (f : Fin 3 → Fin 3 → Fin 3 → R) :
    s3Sum (fun a b c => f a c b) = -s3Sum f := by simp only [s3Sum]; ring

private lemma s3Sum_matrix_cols {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    ∀ r0 r1 r2 : Fin 3,
      s3Sum (fun a b c => A a r0 * A b r1 * A c r2) = (permSign r0 r1 r2 : R) * A.det := by
  simp only [forall_fin3]
  repeat' apply And.intro
  all_goals
    simp only [s3Sum, permSign, Matrix.cons_val, Matrix.det_fin_three]
    push_cast
    ring

private lemma s3Sum_mul_matrix {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (f : Fin 3 → Fin 3 → Fin 3 → R) :
    s3Sum (fun a b c =>
      ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3, A a r0 * A b r1 * A c r2 * f r0 r1 r2) =
      A.det * s3Sum f := by
  simp_rw [s3Sum_sum, s3Sum_mul_right, s3Sum_matrix_cols]
  simp only [Fin.sum_univ_three, permSign, Matrix.cons_val, s3Sum]
  push_cast
  ring

private lemma s3Sum_mul3_matrix {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (f0 f1 f2 : Fin 3 → R) :
    s3Sum (fun a b c =>
      (∑ r0 : Fin 3, A a r0 * f0 r0) *
      (∑ r1 : Fin 3, A b r1 * f1 r1) *
      (∑ r2 : Fin 3, A c r2 * f2 r2)) =
      A.det * s3Sum (fun r0 r1 r2 => f0 r0 * f1 r1 * f2 r2) := by
  have h : ∀ a b c : Fin 3,
      (∑ r0 : Fin 3, A a r0 * f0 r0) *
      (∑ r1 : Fin 3, A b r1 * f1 r1) *
      (∑ r2 : Fin 3, A c r2 * f2 r2) =
      ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
        A a r0 * A b r1 * A c r2 * (f0 r0 * f1 r1 * f2 r2) := by
    intro a b c
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r2 _ => by ring
  simp_rw [h]
  exact s3Sum_mul_matrix A _

/-- The literal 25-term classical degree-4 Aronhold invariant `S` of a ternary cubic. -/
@[expose] def aronholdS {R : Type*} [CommRing R] (c : Fin 10 → R) : R :=
  -5184 * c 0 * c 1 * c 2 * c 9 + 3456 * c 0 * c 1 * c 7 * c 8 +
  3456 * c 0 * c 2 * c 5 * c 6 - 1152 * c 0 * c 5 * c 8 * c 8 -
  1152 * c 0 * c 6 * c 6 * c 7 + 576 * c 0 * c 6 * c 8 * c 9 +
  3456 * c 1 * c 2 * c 3 * c 4 - 1152 * c 1 * c 3 * c 7 * c 7 -
  1152 * c 1 * c 4 * c 4 * c 8 + 576 * c 1 * c 4 * c 7 * c 9 -
  1152 * c 2 * c 3 * c 3 * c 6 + 576 * c 2 * c 3 * c 5 * c 9 -
  1152 * c 2 * c 4 * c 5 * c 5 + 384 * c 3 * c 3 * c 8 * c 8 -
  384 * c 3 * c 4 * c 6 * c 8 - 384 * c 3 * c 5 * c 7 * c 8 +
  576 * c 3 * c 6 * c 7 * c 9 - 192 * c 3 * c 8 * c 9 * c 9 +
  384 * c 4 * c 4 * c 6 * c 6 - 384 * c 4 * c 5 * c 6 * c 7 +
  576 * c 4 * c 5 * c 8 * c 9 - 192 * c 4 * c 6 * c 9 * c 9 +
  384 * c 5 * c 5 * c 7 * c 7 - 192 * c 5 * c 7 * c 9 * c 9 +
  24 * c 9 * c 9 * c 9 * c 9

/-- The exact degree-6 `SL_3 × SL_3` invariant `I_6(M)` on `V = R^3 ⊗ Sym_2(R^3)`. -/
@[expose] def invI6 {R : Type*} [CommRing R] (M : MatTriple R) : R :=
  s3Sum fun i0 i1 i2 => s3Sum fun i3 i4 i5 => s3Sum fun k0 k2 k4 => s3Sum fun k1 k3 k5 =>
    tripleDet M i0 i1 i3 k0 k1 k3 * tripleDet M i2 i4 i5 k2 k4 k5

/-- Exact Bhargava-Ho degree-6 invariant `a_2(M) = -I_6(M) / 24`. -/
@[expose] def invA2 (M : MatTriple ℤ) : ℚ := -((invI6 M : ℤ) : ℚ) / 24

/-- Exact Bhargava-Ho degree-12 invariant `a_4(M) = (a_2(M)^2 - S(f_M) / 384) / 3`. -/
@[expose] def invA4 (M : MatTriple ℤ) : ℚ :=
  ((invA2 M) ^ 2 - ((aronholdS (cubicCoeffs M) : ℤ) : ℚ) / 384) / 3

/-- Exact quadratic factor `Δ'(M) = a_2(M)^2 - 4 a_4(M)` of the discriminant of `F_1(2)`. -/
@[expose] def invDeltaPrime (M : MatTriple ℤ) : ℚ := (invA2 M) ^ 2 - 4 * invA4 M

/-- Exact discriminant `Δ(M) = 16 a_4(M)^2 Δ'(M)` of the elliptic curve `E_M ∈ F_1(2)`. -/
@[expose] def invDelta (M : MatTriple ℤ) : ℚ := 16 * (invA4 M) ^ 2 * invDeltaPrime M

/-- The Weierstrass curve `E_M : y^2 = x^3 + a_2(M) x^2 + a_4(M) x` over `ℚ` associated to `M`. -/
@[expose] def associatedCurve (M : MatTriple ℤ) : WeierstrassCurve ℚ := ⟨0, invA2 M, 0, invA4 M, 0⟩

/-- Mathlib's `WeierstrassCurve.Δ` on `associatedCurve M` equals `invDelta M` identically. -/
theorem associatedCurve_Δ_eq_invDelta (M : MatTriple ℤ) : (associatedCurve M).Δ = invDelta M := by
  simp only [associatedCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, invDelta, invDeltaPrime]
  ring

/-! #### Full `GL_3 × GL_3` Relative-Invariance Proofs for `invI6` and `aronholdS` -/

private lemma tripleDet_left_mul {R : Type*} [CommRing R] (g2 : Matrix (Fin 3) (Fin 3) R)
    (N : MatTriple R) (a b c j0 j1 j2 : Fin 3) :
    tripleDet (fun i => g2 * N i) a b c j0 j1 j2 = g2.det * tripleDet N a b c j0 j1 j2 := by
  rw [tripleDet_eq_det, tripleDet_eq_det, ← Matrix.det_mul]
  congr 1
  ext r k
  revert k
  simp only [forall_fin3]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply]

private lemma tripleDet_right_mul {R : Type*} [CommRing R] (g2 : Matrix (Fin 3) (Fin 3) R)
    (N : MatTriple R) (a b c j0 j1 j2 : Fin 3) :
    tripleDet (fun i => N i * g2.transpose) a b c j0 j1 j2 =
      ∑ k0 : Fin 3, ∑ k1 : Fin 3, ∑ k2 : Fin 3,
        g2 j0 k0 * g2 j1 k1 * g2 j2 k2 * tripleDet N a b c k0 k1 k2 := by
  simp only [tripleDet, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

private lemma tripleDet_g2 {R : Type*} [CommRing R] (g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) (a b c j0 j1 j2 : Fin 3) :
    tripleDet (fun i => g2 * M i * g2.transpose) a b c j0 j1 j2 =
      g2.det * ∑ k0 : Fin 3, ∑ k1 : Fin 3, ∑ k2 : Fin 3,
        g2 j0 k0 * g2 j1 k1 * g2 j2 k2 * tripleDet M a b c k0 k1 k2 := by
  rw [tripleDet_right_mul g2 (fun i => g2 * M i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [tripleDet_left_mul]
  ring

private lemma tripleDet_g1 {R : Type*} [CommRing R] (g1 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) (a b c j0 j1 j2 : Fin 3) :
    tripleDet (fun i => ∑ r : Fin 3, g1 i r • M r) a b c j0 j1 j2 =
      ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
        g1 a r0 * g1 b r1 * g1 c r2 * tripleDet M r0 r1 r2 j0 j1 j2 := by
  simp only [tripleDet, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private lemma sum_prod3_g2 {R : Type*} [CommRing R]
    (F G : Fin 3 → Fin 3 → Fin 3 → R) :
    (∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r3 : Fin 3, F r0 r1 r3) *
      (∑ r2 : Fin 3, ∑ r4 : Fin 3, ∑ r5 : Fin 3, G r2 r4 r5) =
    ∑ r0 : Fin 3, ∑ r2 : Fin 3, ∑ r4 : Fin 3,
      ∑ r1 : Fin 3, ∑ r3 : Fin 3, ∑ r5 : Fin 3, F r0 r1 r3 * G r2 r4 r5 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r4 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun r3 _ => Finset.mul_sum _ _ _

private lemma sum_prod3_g1 {R : Type*} [CommRing R]
    (F G : Fin 3 → Fin 3 → Fin 3 → R) :
    (∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r3 : Fin 3, F r0 r1 r3) *
      (∑ r2 : Fin 3, ∑ r4 : Fin 3, ∑ r5 : Fin 3, G r2 r4 r5) =
    ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
      ∑ r3 : Fin 3, ∑ r4 : Fin 3, ∑ r5 : Fin 3, F r0 r1 r3 * G r2 r4 r5 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r0 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r2 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r3 _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r4 _ => Finset.mul_sum _ _ _

private lemma invI6_g2 {R : Type*} [CommRing R] (g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) :
    invI6 (fun i => g2 * M i * g2.transpose) = g2.det ^ 4 * invI6 M := by
  have hinner : ∀ i0 i1 i2 i3 i4 i5 : Fin 3,
      s3Sum (fun k0 k2 k4 => s3Sum fun k1 k3 k5 =>
        tripleDet (fun i => g2 * M i * g2.transpose) i0 i1 i3 k0 k1 k3 *
        tripleDet (fun i => g2 * M i * g2.transpose) i2 i4 i5 k2 k4 k5) =
      g2.det ^ 4 * s3Sum (fun k0 k2 k4 => s3Sum fun k1 k3 k5 =>
        tripleDet M i0 i1 i3 k0 k1 k3 * tripleDet M i2 i4 i5 k2 k4 k5) := by
    intro i0 i1 i2 i3 i4 i5
    have hstep1 : ∀ k0 k2 k4 : Fin 3,
        s3Sum (fun k1 k3 k5 =>
          tripleDet (fun i => g2 * M i * g2.transpose) i0 i1 i3 k0 k1 k3 *
          tripleDet (fun i => g2 * M i * g2.transpose) i2 i4 i5 k2 k4 k5) =
        g2.det ^ 3 * ∑ r0 : Fin 3, ∑ r2 : Fin 3, ∑ r4 : Fin 3,
          g2 k0 r0 * g2 k2 r2 * g2 k4 r4 *
          s3Sum (fun r1 r3 r5 =>
            tripleDet M i0 i1 i3 r0 r1 r3 * tripleDet M i2 i4 i5 r2 r4 r5) := by
      intro k0 k2 k4
      have hre : ∀ k1 k3 k5 : Fin 3,
          tripleDet (fun i => g2 * M i * g2.transpose) i0 i1 i3 k0 k1 k3 *
          tripleDet (fun i => g2 * M i * g2.transpose) i2 i4 i5 k2 k4 k5 =
          g2.det ^ 2 * ∑ r0 : Fin 3, ∑ r2 : Fin 3, ∑ r4 : Fin 3,
            g2 k0 r0 * g2 k2 r2 * g2 k4 r4 *
            ∑ r1 : Fin 3, ∑ r3 : Fin 3, ∑ r5 : Fin 3,
              g2 k1 r1 * g2 k3 r3 * g2 k5 r5 *
              (tripleDet M i0 i1 i3 r0 r1 r3 * tripleDet M i2 i4 i5 r2 r4 r5) := by
        intro k1 k3 k5
        rw [tripleDet_g2, tripleDet_g2]
        have hfac : ∀ a b d : R, (a * b) * (a * d) = a ^ 2 * (b * d) := fun _ _ _ => by ring
        rw [hfac, sum_prod3_g2]
        congr 1
        refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun r2 _ =>
          Finset.sum_congr rfl fun r4 _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r3 _ =>
          Finset.sum_congr rfl fun r5 _ => by ring
      simp_rw [hre, s3Sum_mul_left, s3Sum_sum, s3Sum_mul_left, s3Sum_mul_matrix]
      rw [show g2.det ^ 3 = g2.det ^ 2 * g2.det by ring, mul_assoc]
      congr 1
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun r2 _ =>
        Finset.sum_congr rfl fun r4 _ => by ring
    simp_rw [hstep1, s3Sum_mul_left, s3Sum_mul_matrix]
    ring
  simp only [invI6]
  simp_rw [hinner, s3Sum_mul_left]

private lemma invI6_g1 {R : Type*} [CommRing R] (g1 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) :
    invI6 (fun i => ∑ r : Fin 3, g1 i r • M r) = g1.det ^ 2 * invI6 M := by
  have hre : ∀ i0 i1 i2 i3 i4 i5 k0 k2 k4 k1 k3 k5 : Fin 3,
      tripleDet (fun i => ∑ r : Fin 3, g1 i r • M r) i0 i1 i3 k0 k1 k3 *
      tripleDet (fun i => ∑ r : Fin 3, g1 i r • M r) i2 i4 i5 k2 k4 k5 =
      ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
        g1 i0 r0 * g1 i1 r1 * g1 i2 r2 *
        ∑ r3 : Fin 3, ∑ r4 : Fin 3, ∑ r5 : Fin 3,
          g1 i3 r3 * g1 i4 r4 * g1 i5 r5 *
          (tripleDet M r0 r1 r3 k0 k1 k3 * tripleDet M r2 r4 r5 k2 k4 k5) := by
    intro i0 i1 i2 i3 i4 i5 k0 k2 k4 k1 k3 k5
    rw [tripleDet_g1, tripleDet_g1, sum_prod3_g1]
    refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun r1 _ =>
      Finset.sum_congr rfl fun r2 _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r3 _ => Finset.sum_congr rfl fun r4 _ =>
      Finset.sum_congr rfl fun r5 _ => by ring
  have hstep1 : ∀ i0 i1 i2 : Fin 3,
      s3Sum (fun i3 i4 i5 => s3Sum fun k0 k2 k4 => s3Sum fun k1 k3 k5 =>
        tripleDet (fun i => ∑ r : Fin 3, g1 i r • M r) i0 i1 i3 k0 k1 k3 *
        tripleDet (fun i => ∑ r : Fin 3, g1 i r • M r) i2 i4 i5 k2 k4 k5) =
      ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
        g1 i0 r0 * g1 i1 r1 * g1 i2 r2 *
        (g1.det * s3Sum fun r3 r4 r5 => s3Sum fun k0 k2 k4 => s3Sum fun k1 k3 k5 =>
          tripleDet M r0 r1 r3 k0 k1 k3 * tripleDet M r2 r4 r5 k2 k4 k5) := by
    intro i0 i1 i2
    have hk : ∀ i3 i4 i5 : Fin 3,
        s3Sum (fun k0 k2 k4 => s3Sum fun k1 k3 k5 =>
          tripleDet (fun i => ∑ r : Fin 3, g1 i r • M r) i0 i1 i3 k0 k1 k3 *
          tripleDet (fun i => ∑ r : Fin 3, g1 i r • M r) i2 i4 i5 k2 k4 k5) =
        ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
          g1 i0 r0 * g1 i1 r1 * g1 i2 r2 *
          ∑ r3 : Fin 3, ∑ r4 : Fin 3, ∑ r5 : Fin 3,
            g1 i3 r3 * g1 i4 r4 * g1 i5 r5 *
            s3Sum (fun k0 k2 k4 => s3Sum fun k1 k3 k5 =>
              tripleDet M r0 r1 r3 k0 k1 k3 * tripleDet M r2 r4 r5 k2 k4 k5) := by
      intro i3 i4 i5
      simp_rw [hre, s3Sum_sum, s3Sum_mul_left]
      simp_rw [s3Sum_sum, s3Sum_mul_left]
    simp_rw [hk]
    rw [s3Sum_sum]; refine Finset.sum_congr rfl fun r0 _ => ?_
    rw [s3Sum_sum]; refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [s3Sum_sum]; refine Finset.sum_congr rfl fun r2 _ => ?_
    rw [s3Sum_mul_left, s3Sum_mul_matrix]
  simp only [invI6]
  conv_lhs => arg 1; ext i0 i1 i2; rw [hstep1]
  rw [s3Sum_mul_matrix, s3Sum_mul_left]
  ring

/-- Full `GL_3 × GL_3` relative invariance of `invI6` over any commutative ring `R`:
`invI6 ((g1, g2) · M) = det(g1)^2 * det(g2)^4 * invI6 M`. -/
private theorem invI6_sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) :
    invI6 (sl3Act g1 g2 M) = g1.det ^ 2 * g2.det ^ 4 * invI6 M := by
  have h := invI6_g1 g1 (fun i => g2 * M i * g2.transpose)
  rw [invI6_g2, ← mul_assoc] at h
  exact h

/-- Symmetric polarization tensor `T_c(a, b, d)` of a ternary cubic with coefficients `c`. -/
private def symTensorOfCoeffs {R : Type*} [CommRing R] (c : Fin 10 → R)
    (a b d : Fin 3) : R :=
  ![ ![![6 * c 0, 2 * c 3, 2 * c 4], ![2 * c 3, 2 * c 5, c 9], ![2 * c 4, c 9, 2 * c 7]],
     ![![2 * c 3, 2 * c 5, c 9], ![2 * c 5, 6 * c 1, 2 * c 6], ![c 9, 2 * c 6, 2 * c 8]],
     ![![2 * c 4, c 9, 2 * c 7], ![c 9, 2 * c 6, 2 * c 8], ![2 * c 7, 2 * c 8, 6 * c 2]] ] a b d

/-- Symmetrized determinant tensor `∑_{σ ∈ S_3} tripleDet M (σ(a,b,d)) k0 k1 k2`. -/
private def symTripleDet {R : Type*} [CommRing R] (M : MatTriple R)
    (a b d k0 k1 k2 : Fin 3) : R :=
  tripleDet M a b d k0 k1 k2 + tripleDet M a d b k0 k1 k2 +
  tripleDet M b a d k0 k1 k2 + tripleDet M b d a k0 k1 k2 +
  tripleDet M d a b k0 k1 k2 + tripleDet M d b a k0 k1 k2

/-- Symmetric cubic polarization tensor directly from `M`. -/
private def symCubicTensor {R : Type*} [CommRing R] (M : MatTriple R) (a b d : Fin 3) : R :=
  symTripleDet M a b d 0 1 2

/-- Four-fold `S_3` contraction definition of the Aronhold invariant `S`. -/
private def aronholdSContract {R : Type*} [CommRing R] (T : Fin 3 → Fin 3 → Fin 3 → R) : R :=
  s3Sum fun e10 e20 e30 => s3Sum fun e01 e21 e31 =>
    s3Sum fun e02 e12 e32 => s3Sum fun e03 e13 e23 =>
      T e01 e02 e03 * T e10 e12 e13 * T e20 e21 e23 * T e30 e31 e32

private lemma symTensorOfCoeffs_cubicCoeffs {R : Type*} [CommRing R] (M : MatTriple R) :
    ∀ a b d : Fin 3, symTensorOfCoeffs (cubicCoeffs M) a b d = symCubicTensor M a b d := by
  simp only [forall_fin3]
  repeat' apply And.intro
  all_goals
    simp only [symTensorOfCoeffs, symCubicTensor, symTripleDet, cubicCoeffs, Matrix.cons_val]
  all_goals ring

private lemma symTensorOfCoeffs_comm12 {R : Type*} [CommRing R] (c : Fin 10 → R) :
    ∀ a b d : Fin 3, symTensorOfCoeffs c a d b = symTensorOfCoeffs c a b d := by
  simp only [forall_fin3, symTensorOfCoeffs, Matrix.cons_val, and_self]

private lemma symTensorOfCoeffs_comm01 {R : Type*} [CommRing R] (c : Fin 10 → R) :
    ∀ a b d : Fin 3, symTensorOfCoeffs c b a d = symTensorOfCoeffs c a b d := by
  simp only [forall_fin3, symTensorOfCoeffs, Matrix.cons_val, and_self]

private def aronholdInner {R : Type*} [CommRing R] (c : Fin 10 → R)
    (e10 e20 e30 : Fin 3) : R :=
  s3Sum fun e01 e21 e31 => s3Sum fun e02 e12 e32 => s3Sum fun e03 e13 e23 =>
    symTensorOfCoeffs c e01 e02 e03 * symTensorOfCoeffs c e10 e12 e13 *
    symTensorOfCoeffs c e20 e21 e23 * symTensorOfCoeffs c e30 e31 e32

/-- The explicit 25-term `aronholdS c` equals the literal 4-fold `S_3` tensor contraction
`aronholdSContract (symTensorOfCoeffs c)` identically over any commutative ring `R`. -/
private theorem aronholdS_eq_contraction {R : Type*} [CommRing R] (c : Fin 10 → R) :
    aronholdS c = aronholdSContract (symTensorOfCoeffs c) := by
  have h12 : ∀ a b d : Fin 3, aronholdInner c a d b = -aronholdInner c a b d := by
    intro a b d
    simp only [aronholdInner]
    conv_lhs => arg 1; ext e01 e21 e31; rw [s3Sum_swap]
    rw [← s3Sum_swap12 (fun e01 e21 e31 =>
      s3Sum fun e02 e12 e32 => s3Sum fun e03 e13 e23 =>
        symTensorOfCoeffs c e01 e02 e03 * symTensorOfCoeffs c a e12 e13 *
        symTensorOfCoeffs c b e21 e23 * symTensorOfCoeffs c d e31 e32)]
    congr 1; funext e01 e21 e31; congr 1; funext e02 e12 e32; congr 1; funext e03 e13 e23
    rw [symTensorOfCoeffs_comm12 c e01 e02 e03, symTensorOfCoeffs_comm12 c a e12 e13]
    ring
  have h01 : ∀ a b d : Fin 3, aronholdInner c b a d = -aronholdInner c a b d := by
    intro a b d
    simp only [aronholdInner]
    rw [s3Sum_swap]
    have hsw : ∀ e01 e21 e31 e02 e12 e32 : Fin 3,
        s3Sum (fun e03 e13 e23 =>
          symTensorOfCoeffs c e02 e01 e03 * symTensorOfCoeffs c b e21 e13 *
          symTensorOfCoeffs c a e12 e23 * symTensorOfCoeffs c d e32 e31) =
        -s3Sum (fun e03 e13 e23 =>
          symTensorOfCoeffs c e01 e02 e03 * symTensorOfCoeffs c a e12 e13 *
          symTensorOfCoeffs c b e21 e23 * symTensorOfCoeffs c d e31 e32) := by
      intro e01 e21 e31 e02 e12 e32
      rw [← s3Sum_swap12 (fun e03 e13 e23 =>
        symTensorOfCoeffs c e01 e02 e03 * symTensorOfCoeffs c a e12 e13 *
        symTensorOfCoeffs c b e21 e23 * symTensorOfCoeffs c d e31 e32)]
      congr 1; funext e03 e13 e23
      rw [symTensorOfCoeffs_comm01 c e01 e02 e03, symTensorOfCoeffs_comm12 c d e31 e32]
      ring
    simp_rw [hsw, s3Sum]
    ring
  have h021 : aronholdInner c 0 2 1 = -aronholdInner c 0 1 2 := h12 0 1 2
  have h102 : aronholdInner c 1 0 2 = -aronholdInner c 0 1 2 := h01 0 1 2
  have h120 : aronholdInner c 1 2 0 = aronholdInner c 0 1 2 := by rw [h12 1 0 2, h102, neg_neg]
  have h201 : aronholdInner c 2 0 1 = aronholdInner c 0 1 2 := by rw [h01 0 2 1, h021, neg_neg]
  have h210 : aronholdInner c 2 1 0 = -aronholdInner c 0 1 2 := by rw [h12 2 0 1, h201]
  have h6 : aronholdSContract (symTensorOfCoeffs c) = 6 * aronholdInner c 0 1 2 := by
    change aronholdInner c 0 1 2 - aronholdInner c 0 2 1 - aronholdInner c 1 0 2 +
      aronholdInner c 1 2 0 + aronholdInner c 2 0 1 - aronholdInner c 2 1 0 =
      6 * aronholdInner c 0 1 2
    rw [h021, h102, h120, h201, h210]
    ring
  rw [h6]
  simp only [aronholdS, aronholdInner, s3Sum, symTensorOfCoeffs, Matrix.cons_val]
  ring

private lemma tripleDet_swap01 {R : Type*} [CommRing R] (M : MatTriple R)
    (a b d k0 k1 k2 : Fin 3) :
    tripleDet M a b d k1 k0 k2 = -tripleDet M b a d k0 k1 k2 := by simp only [tripleDet]; ring

private lemma tripleDet_swap12 {R : Type*} [CommRing R] (M : MatTriple R)
    (a b d k0 k1 k2 : Fin 3) :
    tripleDet M a b d k0 k2 k1 = -tripleDet M a d b k0 k1 k2 := by simp only [tripleDet]; ring

private lemma symTripleDet_eq_permSign {R : Type*} [CommRing R] (M : MatTriple R)
    (a b d : Fin 3) :
    ∀ k0 k1 k2 : Fin 3,
      symTripleDet M a b d k0 k1 k2 = (permSign k0 k1 k2 : R) * symCubicTensor M a b d := by
  have hs01 : ∀ x y z : Fin 3, symTripleDet M a b d y x z = -symTripleDet M a b d x y z := by
    intro x y z
    rw [symTripleDet, symTripleDet,
      tripleDet_swap01 M a b d x y z, tripleDet_swap01 M a d b x y z,
      tripleDet_swap01 M b a d x y z, tripleDet_swap01 M b d a x y z,
      tripleDet_swap01 M d a b x y z, tripleDet_swap01 M d b a x y z]
    ring
  have hs12 : ∀ x y z : Fin 3, symTripleDet M a b d x z y = -symTripleDet M a b d x y z := by
    intro x y z
    rw [symTripleDet, symTripleDet,
      tripleDet_swap12 M a b d x y z, tripleDet_swap12 M a d b x y z,
      tripleDet_swap12 M b a d x y z, tripleDet_swap12 M b d a x y z,
      tripleDet_swap12 M d a b x y z, tripleDet_swap12 M d b a x y z]
    ring
  have hz01 : ∀ x z : Fin 3, symTripleDet M a b d x x z = 0 := fun _ _ => by
    simp only [symTripleDet, tripleDet]; ring
  have hz12 : ∀ x z : Fin 3, symTripleDet M a b d x z z = 0 := fun _ _ => by
    simp only [symTripleDet, tripleDet]; ring
  have hz02 : ∀ x y : Fin 3, symTripleDet M a b d x y x = 0 := fun _ _ => by
    simp only [symTripleDet, tripleDet]; ring
  simp only [forall_fin3]
  repeat' apply And.intro
  all_goals
    simp only [permSign, symCubicTensor, Matrix.cons_val]
    push_cast
    first
      | rw [hz01, zero_mul]
      | rw [hz12, zero_mul]
      | rw [hz02, zero_mul]
      | rw [neg_one_mul, hs12 0 1 2]
      | rw [neg_one_mul, hs01 0 1 2]
      | rw [one_mul, hs12 1 0 2, hs01 0 1 2, neg_neg]
      | rw [one_mul, hs01 0 2 1, hs12 0 1 2, neg_neg]
      | rw [neg_one_mul, hs12 2 0 1, hs01 0 2 1, hs12 0 1 2, neg_neg]
      | rw [one_mul]

private lemma symCubicTensor_g2 {R : Type*} [CommRing R] (g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) (a b d : Fin 3) :
    symCubicTensor (fun i => g2 * M i * g2.transpose) a b d =
      g2.det ^ 2 * symCubicTensor M a b d := by
  have hsum :
      (∑ k0 : Fin 3, ∑ k1 : Fin 3, ∑ k2 : Fin 3,
        (g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M a b d k0 k1 k2 +
         g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M a d b k0 k1 k2 +
         g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M b a d k0 k1 k2 +
         g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M b d a k0 k1 k2 +
         g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M d a b k0 k1 k2 +
         g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M d b a k0 k1 k2)) =
      g2.det * symCubicTensor M a b d := by
    have hpt : ∀ k0 k1 k2 : Fin 3,
        g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M a b d k0 k1 k2 +
        g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M a d b k0 k1 k2 +
        g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M b a d k0 k1 k2 +
        g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M b d a k0 k1 k2 +
        g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M d a b k0 k1 k2 +
        g2 0 k0 * g2 1 k1 * g2 2 k2 * tripleDet M d b a k0 k1 k2 =
        g2 0 k0 * g2 1 k1 * g2 2 k2 * ((permSign k0 k1 k2 : R) * symCubicTensor M a b d) := by
      intro k0 k1 k2
      rw [← symTripleDet_eq_permSign M a b d k0 k1 k2, symTripleDet]
      ring
    simp_rw [hpt]
    simp only [Fin.sum_univ_three, permSign, Matrix.cons_val, Matrix.det_fin_three]
    push_cast
    ring
  conv_lhs =>
    simp only [symCubicTensor, symTripleDet, tripleDet_g2]
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add]
    simp only [← Finset.sum_add_distrib]
  rw [hsum]
  ring

private lemma symCubicTensor_g1 {R : Type*} [CommRing R] (g1 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) (a b d : Fin 3) :
    symCubicTensor (fun i => ∑ r : Fin 3, g1 i r • M r) a b d =
      ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
        g1 a r0 * g1 b r1 * g1 d r2 * symCubicTensor M r0 r1 r2 := by
  simp only [symCubicTensor, symTripleDet]
  simp_rw [tripleDet_g1]
  simp only [Fin.sum_univ_three]
  ring

private def contract4 {R : Type*} [CommRing R]
    (F0 F1 F2 F3 : Fin 3 → Fin 3 → Fin 3 → R) : R :=
  s3Sum fun e10 e20 e30 => s3Sum fun e01 e21 e31 =>
    s3Sum fun e02 e12 e32 => s3Sum fun e03 e13 e23 =>
      F0 e01 e02 e03 * F1 e10 e12 e13 * F2 e20 e21 e23 * F3 e30 e31 e32

private lemma contract4_step3 {R : Type*} [CommRing R] (g : Matrix (Fin 3) (Fin 3) R)
    (F0 F1 F2 F3 : Fin 3 → Fin 3 → Fin 3 → R) :
    contract4 (fun a b c => ∑ r, g c r * F0 a b r) (fun a b c => ∑ r, g c r * F1 a b r)
      (fun a b c => ∑ r, g c r * F2 a b r) F3 = g.det * contract4 F0 F1 F2 F3 := by
  simp only [contract4]
  simp_rw [s3Sum_mul_right, s3Sum_mul3_matrix, mul_assoc, s3Sum_mul_left]

private lemma contract4_step2 {R : Type*} [CommRing R] (g : Matrix (Fin 3) (Fin 3) R)
    (F0 F1 F2 F3 : Fin 3 → Fin 3 → Fin 3 → R) :
    contract4 (fun a b c => ∑ r, g b r * F0 a r c) (fun a b c => ∑ r, g b r * F1 a r c) F2
      (fun a b c => ∑ r, g c r * F3 a b r) = g.det * contract4 F0 F1 F2 F3 := by
  simp only [contract4]
  conv_lhs => arg 1; ext e10 e20 e30; arg 1; ext e01 e21 e31; rw [s3Sum_swap]
  conv_rhs => arg 2; arg 1; ext e10 e20 e30; arg 1; ext e01 e21 e31; rw [s3Sum_swap]
  have hmid : ∀ e10 e20 e30 e01 e21 e31 e03 e13 e23 : Fin 3,
      s3Sum (fun e02 e12 e32 => (∑ r, g e02 r * F0 e01 r e03) * (∑ r, g e12 r * F1 e10 r e13) *
        F2 e20 e21 e23 * (∑ r, g e32 r * F3 e30 e31 r)) =
      g.det * s3Sum (fun e02 e12 e32 =>
        F0 e01 e02 e03 * F1 e10 e12 e13 * F2 e20 e21 e23 * F3 e30 e31 e32) := by
    intro e10 e20 e30 e01 e21 e31 e03 e13 e23
    have hre : ∀ e02 e12 e32 : Fin 3,
        (∑ r, g e02 r * F0 e01 r e03) * (∑ r, g e12 r * F1 e10 r e13) *
        F2 e20 e21 e23 * (∑ r, g e32 r * F3 e30 e31 r) =
        (∑ r, g e02 r * F0 e01 r e03) * (∑ r, g e12 r * F1 e10 r e13) *
        (∑ r, g e32 r * F3 e30 e31 r) * F2 e20 e21 e23 := fun _ _ _ => by ring
    simp_rw [hre, s3Sum_mul_right, s3Sum_mul3_matrix]
    rw [mul_assoc, ← s3Sum_mul_right]; congr 1; simp only [s3Sum]; ring
  simp_rw [hmid, s3Sum_mul_left]

private lemma contract4_step1 {R : Type*} [CommRing R] (g : Matrix (Fin 3) (Fin 3) R)
    (F0 F1 F2 F3 : Fin 3 → Fin 3 → Fin 3 → R) :
    contract4 (fun a b c => ∑ r, g a r * F0 r b c) F1
      (fun a b c => ∑ r, g b r * F2 a r c) (fun a b c => ∑ r, g b r * F3 a r c) =
      g.det * contract4 F0 F1 F2 F3 := by
  simp only [contract4]
  conv_lhs => arg 1; ext e10 e20 e30; rw [s3Sum_swap]; arg 1; ext e02 e12 e32; rw [s3Sum_swap]
  conv_rhs =>
    arg 2; arg 1; ext e10 e20 e30; rw [s3Sum_swap]; arg 1; ext e02 e12 e32; rw [s3Sum_swap]
  have hmid : ∀ e10 e20 e30 e02 e12 e32 e03 e13 e23 : Fin 3,
      s3Sum (fun e01 e21 e31 => (∑ r, g e01 r * F0 r e02 e03) * F1 e10 e12 e13 *
        (∑ r, g e21 r * F2 e20 r e23) * (∑ r, g e31 r * F3 e30 r e32)) =
      g.det * s3Sum (fun e01 e21 e31 =>
        F0 e01 e02 e03 * F1 e10 e12 e13 * F2 e20 e21 e23 * F3 e30 e31 e32) := by
    intro e10 e20 e30 e02 e12 e32 e03 e13 e23
    have hre : ∀ e01 e21 e31 : Fin 3,
        (∑ r, g e01 r * F0 r e02 e03) * F1 e10 e12 e13 *
        (∑ r, g e21 r * F2 e20 r e23) * (∑ r, g e31 r * F3 e30 r e32) =
        (∑ r, g e01 r * F0 r e02 e03) * (∑ r, g e21 r * F2 e20 r e23) *
        (∑ r, g e31 r * F3 e30 r e32) * F1 e10 e12 e13 := fun _ _ _ => by ring
    simp_rw [hre, s3Sum_mul_right, s3Sum_mul3_matrix]
    rw [mul_assoc, ← s3Sum_mul_right]; congr 1; simp only [s3Sum]; ring
  simp_rw [hmid, s3Sum_mul_left]

private lemma contract4_step0 {R : Type*} [CommRing R] (g : Matrix (Fin 3) (Fin 3) R)
    (F0 F1 F2 F3 : Fin 3 → Fin 3 → Fin 3 → R) :
    contract4 F0 (fun a b c => ∑ r, g a r * F1 r b c)
      (fun a b c => ∑ r, g a r * F2 r b c) (fun a b c => ∑ r, g a r * F3 r b c) =
      g.det * contract4 F0 F1 F2 F3 := by
  simp only [contract4]
  conv_lhs =>
    rw [s3Sum_swap]; arg 1; ext e01 e21 e31; rw [s3Sum_swap]
    arg 1; ext e02 e12 e32; rw [s3Sum_swap]
  conv_rhs =>
    arg 2; rw [s3Sum_swap]; arg 1; ext e01 e21 e31; rw [s3Sum_swap]
    arg 1; ext e02 e12 e32; rw [s3Sum_swap]
  have hmid : ∀ e01 e21 e31 e02 e12 e32 e03 e13 e23 : Fin 3,
      s3Sum (fun e10 e20 e30 => F0 e01 e02 e03 * (∑ r, g e10 r * F1 r e12 e13) *
        (∑ r, g e20 r * F2 r e21 e23) * (∑ r, g e30 r * F3 r e31 e32)) =
      g.det * s3Sum (fun e10 e20 e30 =>
        F0 e01 e02 e03 * F1 e10 e12 e13 * F2 e20 e21 e23 * F3 e30 e31 e32) := by
    intro e01 e21 e31 e02 e12 e32 e03 e13 e23
    have hre : ∀ e10 e20 e30 : Fin 3,
        F0 e01 e02 e03 * (∑ r, g e10 r * F1 r e12 e13) *
        (∑ r, g e20 r * F2 r e21 e23) * (∑ r, g e30 r * F3 r e31 e32) =
        (∑ r, g e10 r * F1 r e12 e13) * (∑ r, g e20 r * F2 r e21 e23) *
        (∑ r, g e30 r * F3 r e31 e32) * F0 e01 e02 e03 := fun _ _ _ => by ring
    simp_rw [hre, s3Sum_mul_right, s3Sum_mul3_matrix]
    rw [mul_assoc, ← s3Sum_mul_right]; congr 1; simp only [s3Sum]; ring
  simp_rw [hmid, s3Sum_mul_left]

private lemma aronholdSContract_linear {R : Type*} [CommRing R] (g1 : Matrix (Fin 3) (Fin 3) R)
    (T : Fin 3 → Fin 3 → Fin 3 → R) :
    aronholdSContract (fun a b d =>
      ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3, g1 a r0 * g1 b r1 * g1 d r2 * T r0 r1 r2) =
      g1.det ^ 4 * aronholdSContract T := by
  let T3 : Fin 3 → Fin 3 → Fin 3 → R := fun a b d => ∑ r2 : Fin 3, g1 d r2 * T a b r2
  let T2 : Fin 3 → Fin 3 → Fin 3 → R := fun a b d => ∑ r1 : Fin 3, g1 b r1 * T3 a r1 d
  let T1 : Fin 3 → Fin 3 → Fin 3 → R := fun a b d => ∑ r0 : Fin 3, g1 a r0 * T2 r0 b d
  have hEq : (fun a b d => ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
      g1 a r0 * g1 b r1 * g1 d r2 * T r0 r1 r2) = T1 := by
    ext a b d
    simp only [T1, T2, T3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun r1 _ =>
      Finset.sum_congr rfl fun r2 _ => by ring
  rw [hEq]
  change contract4 T1 T1 T1 T1 = g1.det ^ 4 * contract4 T T T T
  rw [contract4_step0 g1 T1 T2 T2 T2, contract4_step1 g1 T2 T2 T3 T3,
    contract4_step2 g1 T3 T3 T3 T, contract4_step3 g1 T T T T]
  ring

/-- Full `GL_3 × GL_3` relative invariance of the Aronhold invariant `aronholdS`:
`aronholdS (cubicCoeffs ((g1, g2) · M)) = det(g1)^4 * det(g2)^8 * aronholdS (cubicCoeffs M)`. -/
private theorem aronholdS_sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) :
    aronholdS (cubicCoeffs (sl3Act g1 g2 M)) =
      g1.det ^ 4 * g2.det ^ 8 * aronholdS (cubicCoeffs M) := by
  rw [aronholdS_eq_contraction, aronholdS_eq_contraction]
  have hT1 : symTensorOfCoeffs (cubicCoeffs (sl3Act g1 g2 M)) =
      fun a b d => ∑ r0 : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3,
        g1 a r0 * g1 b r1 * g1 d r2 *
          symCubicTensor (fun i => g2 * M i * g2.transpose) r0 r1 r2 := by
    ext a b d
    rw [symTensorOfCoeffs_cubicCoeffs]
    exact symCubicTensor_g1 g1 (fun i => g2 * M i * g2.transpose) a b d
  have hT2 : symTensorOfCoeffs (cubicCoeffs M) = symCubicTensor M := by
    ext a b d; exact symTensorOfCoeffs_cubicCoeffs M a b d
  rw [hT1, hT2, aronholdSContract_linear]
  have hscale :
      aronholdSContract (symCubicTensor (fun i => g2 * M i * g2.transpose)) =
        g2.det ^ 8 * aronholdSContract (symCubicTensor M) := by
    have hfun : symCubicTensor (fun i => g2 * M i * g2.transpose) =
        fun a b d => g2.det ^ 2 * symCubicTensor M a b d := by
      ext a b d; exact symCubicTensor_g2 g2 M a b d
    rw [hfun]
    simp only [aronholdSContract]
    have hmul : ∀ e01 e02 e03 e10 e12 e13 e20 e21 e23 e30 e31 e32 : Fin 3,
        g2.det ^ 2 * symCubicTensor M e01 e02 e03 *
        (g2.det ^ 2 * symCubicTensor M e10 e12 e13) *
        (g2.det ^ 2 * symCubicTensor M e20 e21 e23) *
        (g2.det ^ 2 * symCubicTensor M e30 e31 e32) =
        g2.det ^ 8 * (symCubicTensor M e01 e02 e03 * symCubicTensor M e10 e12 e13 *
          symCubicTensor M e20 e21 e23 * symCubicTensor M e30 e31 e32) :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ => by ring
    simp_rw [hmul, s3Sum_mul_left]
  rw [hscale]
  ring

/-- Exact invariance of `invA2`, `invA4`, `invDeltaPrime`, and `invDelta` under the entire
Bhargava-Ho group `G' = {(g1, g2) ∈ GL_3(ℤ) × GL_3(ℤ) : det(g1) * det(g2)^2 = 1}`, and in
particular under `SL_3(ℤ) × SL_3(ℤ)`. -/
theorem invA2_invA4_sl3_invariant (g1 g2 : Matrix (Fin 3) (Fin 3) ℤ)
    (hg : g1.det * g2.det ^ 2 = 1) (M : MatTriple ℤ) :
    invA2 (sl3Act g1 g2 M) = invA2 M ∧ invA4 (sl3Act g1 g2 M) = invA4 M ∧
    invDeltaPrime (sl3Act g1 g2 M) = invDeltaPrime M ∧
    invDelta (sl3Act g1 g2 M) = invDelta M := by
  have h1 : g1.det ^ 2 * g2.det ^ 4 = 1 := by
    calc g1.det ^ 2 * g2.det ^ 4 = (g1.det * g2.det ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hg, one_pow]
  have h2 : g1.det ^ 4 * g2.det ^ 8 = 1 := by
    calc g1.det ^ 4 * g2.det ^ 8 = (g1.det * g2.det ^ 2) ^ 4 := by ring
      _ = 1 := by rw [hg, one_pow]
  have hI6 : invI6 (sl3Act g1 g2 M) = invI6 M := by rw [invI6_sl3Act, h1, one_mul]
  have hS : aronholdS (cubicCoeffs (sl3Act g1 g2 M)) = aronholdS (cubicCoeffs M) := by
    rw [aronholdS_sl3Act, h2, one_mul]
  have ha2 : invA2 (sl3Act g1 g2 M) = invA2 M := by simp only [invA2, hI6]
  have ha4 : invA4 (sl3Act g1 g2 M) = invA4 M := by simp only [invA4, ha2, hS]
  have hdp : invDeltaPrime (sl3Act g1 g2 M) = invDeltaPrime M := by
    simp only [invDeltaPrime, ha2, ha4]
  exact ⟨ha2, ha4, hdp, by simp only [invDelta, ha4, hdp]⟩

/-! ### Section 3: Symbolic Evaluation on `kostantTriple` and `irrTriple` for All `p, t : ℤ` -/

/-- The Kostant-section integral triple `kostantTriple(t) ∈ V(ℤ)` at `(a_2, a_4) = (1, t)`
(Bhargava-Ho Section 4, Case 5(b), eq. (11), with the `a_6 -> a_2` misprint corrected). -/
@[expose] def kostantTriple (t : ℤ) : MatTriple ℤ :=
  ![ ![![1, 0, 1], ![0, 1, 0], ![1, 0, 0]],
     ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]],
     ![![t, 0, 0], ![0, 0, 0], ![0, 0, -1]] ]

/-- The globally soluble integral triple `irrTriple(p, t) ∈ V(ℤ)` representing
`(E_{p, t}, O(2 O + (1, p)))` with `E_{p, t} : y^2 = x^3 + (-1 - t) x^2 + (p^2 + t) x`. -/
@[expose] def irrTriple (p t : ℤ) : MatTriple ℤ :=
  ![ ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]],
     ![![-1, 0, 0], ![0, 1, -1], ![0, -1, 1]],
     ![![t, p, -p], ![p, 0, 0], ![-p, 0, -1]] ]

/-- `kostantTriple t` is a symmetric triple for every `t : ℤ`. -/
private theorem isSymTriple_B_K (t : ℤ) : IsSymTriple (kostantTriple t) := by
  intro i; ext r c; revert i r c; simp only [forall_fin3]; repeat' apply And.intro
  all_goals rfl

/-- `irrTriple p t` is a symmetric triple for every `p, t : ℤ`. -/
private theorem isSymTriple_B_irr (p t : ℤ) : IsSymTriple (irrTriple p t) := by
  intro i; ext r c; revert i r c; simp only [forall_fin3]; repeat' apply And.intro
  all_goals rfl

/-- Exact ternary cubic coefficients of `kostantTriple t` for all `t : ℤ`. -/
private theorem cubicCoeffs_B_K (t : ℤ) :
    cubicCoeffs (kostantTriple t) = ![-1, 0, 0, 0, -1, 0, 1, -t, 0, 0] := by
  ext k; revert k; simp only [forall_fin10]; repeat' apply And.intro
  all_goals
    simp only [cubicCoeffs, tripleDet, kostantTriple, Matrix.cons_val]
    ring

/-- Exact ternary cubic coefficients of `irrTriple p t` for all `p, t : ℤ`. -/
private theorem cubicCoeffs_B_irr (p t : ℤ) :
    cubicCoeffs (irrTriple p t) = ![0, 0, p ^ 2, -1, 1, 0, 1, 2 * p, -t, 0] := by
  ext k; revert k; simp only [forall_fin10]; repeat' apply And.intro
  all_goals
    simp only [cubicCoeffs, tripleDet, irrTriple, Matrix.cons_val]
    ring

/-- Exact symbolic evaluation of `invI6 (kostantTriple t) = -24` for all `t : ℤ`. -/
private theorem invI6_B_K (t : ℤ) : invI6 (kostantTriple t) = -24 := by
  simp only [invI6, s3Sum, tripleDet, kostantTriple, Matrix.cons_val]
  ring

/-- Exact symbolic evaluation of `aronholdS (cubicCoeffs (kostantTriple t)) = 384 * (1 - 3 * t)`. -/
private theorem aronholdS_B_K (t : ℤ) :
    aronholdS (cubicCoeffs (kostantTriple t)) = 384 * (1 - 3 * t) := by
  rw [cubicCoeffs_B_K]
  simp only [aronholdS, Matrix.cons_val]
  ring

/-- Exact rational invariants of `kostantTriple t` for all `t : ℤ`:
`invA2 = 1`, `invA4 = t`, `invDeltaPrime = 1 - 4 t`. -/
private theorem invA2_invA4_B_K (t : ℤ) :
    invA2 (kostantTriple t) = 1 ∧ invA4 (kostantTriple t) = (t : ℚ) ∧
    invDeltaPrime (kostantTriple t) = (1 - 4 * t : ℚ) ∧
    invDelta (kostantTriple t) = (16 * t ^ 2 * (1 - 4 * t) : ℚ) := by
  have ha2 : invA2 (kostantTriple t) = 1 := by simp only [invA2, invI6_B_K]; norm_num
  have ha4 : invA4 (kostantTriple t) = (t : ℚ) := by
    simp only [invA4, ha2, aronholdS_B_K]; push_cast; ring
  have hdp : invDeltaPrime (kostantTriple t) = (1 - 4 * t : ℚ) := by
    simp only [invDeltaPrime, ha2, ha4]; ring
  exact ⟨ha2, ha4, hdp, by simp only [invDelta, ha4, hdp]⟩

private def B_irr_sparse (p t : ℤ) : MatTriple ℤ :=
  ![ ![![0, 1, 1], ![1, 0, 0], ![1, 0, 0]],
     ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 0]],
     ![![t, p, 0], ![p, 0, 0], ![0, 0, -1]] ]

private def g2Shear : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]]

private lemma sl3Act_one_left {R : Type*} [CommRing R] (g2 : Matrix (Fin 3) (Fin 3) R)
    (M : MatTriple R) (i : Fin 3) :
    sl3Act (1 : Matrix (Fin 3) (Fin 3) R) g2 M i = g2 * M i * g2.transpose := by
  simp only [sl3Act, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private lemma sl3Act_B_irr_eq_sparse (p t : ℤ) :
    sl3Act (1 : Matrix (Fin 3) (Fin 3) ℤ) g2Shear (irrTriple p t) = B_irr_sparse p t := by
  ext i r c
  rw [sl3Act_one_left]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  revert i r c; simp only [forall_fin3]; repeat' apply And.intro
  all_goals simp only [irrTriple, B_irr_sparse, g2Shear, Matrix.cons_val]
  all_goals ring

/-- Exact symbolic evaluation of `invI6 (irrTriple p t) = 24 * (1 + t)` for all `p, t : ℤ`. -/
private theorem invI6_B_irr (p t : ℤ) : invI6 (irrTriple p t) = 24 * (1 + t) := by
  have hg2 : g2Shear.det = 1 := by
    rw [Matrix.det_fin_three]
    decide
  have heq : invI6 (irrTriple p t) = invI6 (B_irr_sparse p t) := by
    rw [← sl3Act_B_irr_eq_sparse, invI6_sl3Act, Matrix.det_one, hg2]
    ring
  rw [heq]
  simp only [invI6, s3Sum, tripleDet, B_irr_sparse, Matrix.cons_val]
  ring

/-- Exact symbolic evaluation of `aronholdS (cubicCoeffs (irrTriple p t))`. -/
private theorem aronholdS_B_irr (p t : ℤ) :
    aronholdS (cubicCoeffs (irrTriple p t)) = 384 * ((1 + t) ^ 2 - 3 * (p ^ 2 + t)) := by
  rw [cubicCoeffs_B_irr]
  simp only [aronholdS, Matrix.cons_val]
  ring

/-- Exact rational invariants of `irrTriple p t` for all `p, t : ℤ`:
`invA2 (irrTriple p t) = -1 - t` and `invA4 (irrTriple p t) = p^2 + t`. -/
private theorem invA2_invA4_B_irr (p t : ℤ) :
    invA2 (irrTriple p t) = (-1 - t : ℚ) ∧ invA4 (irrTriple p t) = (p ^ 2 + t : ℚ) ∧
    invDeltaPrime (irrTriple p t) = ((1 + t) ^ 2 - 4 * (p ^ 2 + t) : ℚ) ∧
    invDelta (irrTriple p t) = (16 * (p ^ 2 + t) ^ 2 * ((1 + t) ^ 2 - 4 * (p ^ 2 + t)) : ℚ) := by
  have ha2 : invA2 (irrTriple p t) = (-1 - t : ℚ) := by
    simp only [invA2, invI6_B_irr]; push_cast; ring
  have ha4 : invA4 (irrTriple p t) = (p ^ 2 + t : ℚ) := by
    simp only [invA4, ha2, aronholdS_B_irr]; push_cast; ring
  have hdp : invDeltaPrime (irrTriple p t) = ((1 + t) ^ 2 - 4 * (p ^ 2 + t) : ℚ) := by
    simp only [invDeltaPrime, ha2, ha4]; ring
  exact ⟨ha2, ha4, hdp, by simp only [invDelta, ha4, hdp]⟩

/-! ### Section 4: Universal Disproof of Bhargava-Ho Line 2180 at Every Prime `p` -/

private lemma not_dvd_sq_add_self_of_prime {p : ℕ} (hp : p.Prime) :
    ¬ (((p : ℤ) ^ 2) ∣ ((p : ℤ) ^ 2 + (p : ℤ))) := by
  intro h
  have h1 : ((p : ℤ) ^ 2) ∣ (p : ℤ) := by
    simpa [add_sub_cancel_left] using dvd_sub h (dvd_refl ((p : ℤ) ^ 2))
  rcases h1 with ⟨k, hk⟩
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hk1 : (p : ℤ) * k = 1 := by nlinarith
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨k, hk1.symm⟩)

private lemma not_dvd_one_sub_four_sq_of_prime {p : ℕ} (hp : p.Prime) :
    ¬ ((p : ℤ) ∣ (1 - 4 * (p : ℤ) ^ 2)) := by
  intro h
  have h4 : (p : ℤ) ∣ 4 * (p : ℤ) ^ 2 := ⟨4 * (p : ℤ), by ring⟩
  have h1 : (p : ℤ) ∣ 1 := by simpa using dvd_add h h4
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)

private lemma one_sub_four_sq_emod_of_prime {p : ℕ} (hp : p.Prime) :
    (1 - 4 * (p : ℤ) ^ 2) % (p : ℤ) = 1 := by
  rw [show 1 - 4 * (p : ℤ) ^ 2 = 1 + (p : ℤ) * (-4 * (p : ℤ)) by ring,
    Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)

private lemma disc_ne_zero_of_prime {p : ℕ} (hp : p.Prime) :
    (16 * ((p : ℤ) ^ 2 : ℚ) ^ 2 * (1 - 4 * ((p : ℤ) : ℚ) ^ 2)) ≠ 0 := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hsq : (4 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
  have hdp : 1 - 4 * ((p : ℤ) : ℚ) ^ 2 < 0 := by push_cast; linarith
  have hpref : (0 : ℚ) < 16 * ((p : ℤ) ^ 2 : ℚ) ^ 2 := by push_cast; positivity
  nlinarith

/-- **HEADLINE THEOREM (Universal Disproof of Bhargava-Ho `arXiv:2207.03309v2`, Proposition 8.5,
Line 2180):**
For EVERY prime `p`, the globally soluble symmetric triple `irrTriple p 0 ∈ V(ℤ)` satisfies:
1. `IsSymTriple (irrTriple p 0)`, `invA2 (irrTriple p 0) = -1`, `invA4 (irrTriple p 0) = p ^ 2`.
2. Mod-`p ^ 2` (not mod-`p`) reason: `irrTriple p p ≡ irrTriple p 0 [ZMOD p]` entrywise, yet
   `invA4 (irrTriple p p) = p ^ 2 + p` is not divisible by `p ^ 2`.
3. Nondegenerate elliptic curve: `invDelta (irrTriple p 0) ≠ 0`.
4. Direct refutation of line 2180: `invDeltaPrime (irrTriple p 0) = 1 - 4 * p ^ 2`,
   `¬ (p ∣ 1 - 4 * p ^ 2)`, and `(1 - 4 * p ^ 2) % p = 1`.
5. Exact rank-1 nodal obstruction to Lemma 8.6: every `2 × 2` minor of `(irrTriple p 0) 2` vanishes
   mod `p`, while `(irrTriple p 0) 2 2 2 = -1` is not divisible by `p`. -/
theorem bhargava_ho_line2180_universal_disproof (p : ℕ) (hp : p.Prime) :
    IsSymTriple (irrTriple p 0) ∧
    invA2 (irrTriple p 0) = (-1 : ℚ) ∧
    invA4 (irrTriple p 0) = (((p : ℤ) ^ 2 : ℤ) : ℚ) ∧
    (∀ i r c : Fin 3, irrTriple p 0 i r c ≡ irrTriple p p i r c [ZMOD (p : ℤ)]) ∧
    invA4 (irrTriple p p) = (((p : ℤ) ^ 2 + (p : ℤ) : ℤ) : ℚ) ∧
    ¬ (((p : ℤ) ^ 2) ∣ ((p : ℤ) ^ 2 + (p : ℤ))) ∧
    invDelta (irrTriple p 0) ≠ 0 ∧
    invDeltaPrime (irrTriple p 0) = ((1 - 4 * (p : ℤ) ^ 2 : ℤ) : ℚ) ∧
    ¬ ((p : ℤ) ∣ (1 - 4 * (p : ℤ) ^ 2)) ∧
    (1 - 4 * (p : ℤ) ^ 2) % (p : ℤ) = 1 ∧
    (∀ r1 r2 c1 c2 : Fin 3,
      (p : ℤ) ∣ (irrTriple p 0 2 r1 c1 * irrTriple p 0 2 r2 c2 -
        irrTriple p 0 2 r1 c2 * irrTriple p 0 2 r2 c1)) ∧
    irrTriple p 0 2 2 2 = -1 ∧
    ¬ ((p : ℤ) ∣ irrTriple p 0 2 2 2) := by
  have hinv0 := invA2_invA4_B_irr p 0
  have hinvp := invA2_invA4_B_irr p p
  refine ⟨isSymTriple_B_irr p 0, by simpa using hinv0.1, by simpa using hinv0.2.1, ?_,
    by simpa using hinvp.2.1, not_dvd_sq_add_self_of_prime hp, ?_, by simpa using hinv0.2.2.1,
    not_dvd_one_sub_four_sq_of_prime hp, one_sub_four_sq_emod_of_prime hp, ?_, rfl, ?_⟩
  · simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [irrTriple, Matrix.cons_val]
      first | exact Int.ModEq.refl _ | exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  · rw [hinv0.2.2.2]; simpa using disc_ne_zero_of_prime hp
  · simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [irrTriple, Matrix.cons_val]
      first | (refine ⟨0, ?_⟩; ring1) | (refine ⟨(p : ℤ), ?_⟩; ring1)
            | (refine ⟨-(p : ℤ), ?_⟩; ring1) | (refine ⟨1, ?_⟩; ring1) | (refine ⟨-1, ?_⟩; ring1)
  · intro h
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa [irrTriple] using dvd_neg.mpr h))

/-- **Kostant-Section Disproof of Bhargava-Ho Line 2180 at Every Prime `p`:**
The Kostant-section triple `kostantTriple (p ^ 2)` refutes line 2180 at every prime `p`, has
rank-1 nodal slice `M_3 mod p`, and satisfies `cubicCoeffs (kostantTriple p) 2 = 0`. -/
theorem bhargava_ho_line2180_kostant_disproof (p : ℕ) (hp : p.Prime) :
    IsSymTriple (kostantTriple ((p : ℤ) ^ 2)) ∧
    invA2 (kostantTriple ((p : ℤ) ^ 2)) = 1 ∧
    invA4 (kostantTriple ((p : ℤ) ^ 2)) = (((p : ℤ) ^ 2 : ℤ) : ℚ) ∧
    (∀ i r c : Fin 3,
      kostantTriple ((p : ℤ) ^ 2) i r c ≡
        kostantTriple ((p : ℤ) ^ 2 + (p : ℤ)) i r c [ZMOD (p : ℤ)]) ∧
    invA4 (kostantTriple ((p : ℤ) ^ 2 + (p : ℤ))) = (((p : ℤ) ^ 2 + (p : ℤ) : ℤ) : ℚ) ∧
    ¬ (((p : ℤ) ^ 2) ∣ ((p : ℤ) ^ 2 + (p : ℤ))) ∧
    invDelta (kostantTriple ((p : ℤ) ^ 2)) ≠ 0 ∧
    invDeltaPrime (kostantTriple ((p : ℤ) ^ 2)) = ((1 - 4 * (p : ℤ) ^ 2 : ℤ) : ℚ) ∧
    ¬ ((p : ℤ) ∣ (1 - 4 * (p : ℤ) ^ 2)) ∧
    (∀ r1 r2 c1 c2 : Fin 3,
      (p : ℤ) ∣ (kostantTriple ((p : ℤ) ^ 2) 2 r1 c1 * kostantTriple ((p : ℤ) ^ 2) 2 r2 c2 -
        kostantTriple ((p : ℤ) ^ 2) 2 r1 c2 * kostantTriple ((p : ℤ) ^ 2) 2 r2 c1)) ∧
    kostantTriple ((p : ℤ) ^ 2) 2 2 2 = -1 ∧
    cubicCoeffs (kostantTriple (p : ℤ)) 2 = 0 := by
  have hinv0 := invA2_invA4_B_K ((p : ℤ) ^ 2)
  have hinvp := invA2_invA4_B_K ((p : ℤ) ^ 2 + (p : ℤ))
  refine ⟨isSymTriple_B_K _, hinv0.1, by simpa using hinv0.2.1, ?_, by simpa using hinvp.2.1,
    not_dvd_sq_add_self_of_prime hp, ?_, by simpa using hinv0.2.2.1,
    not_dvd_one_sub_four_sq_of_prime hp, ?_, rfl, by rw [cubicCoeffs_B_K]; rfl⟩
  · simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [kostantTriple, Matrix.cons_val]
      first | exact Int.ModEq.refl _ | exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  · rw [hinv0.2.2.2]; simpa using disc_ne_zero_of_prime hp
  · simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [kostantTriple, Matrix.cons_val]
      first | (refine ⟨0, ?_⟩; ring1) | (refine ⟨(p : ℤ), ?_⟩; ring1)
            | (refine ⟨-(p : ℤ), ?_⟩; ring1)

/-! ### Section 5: Certified `ℚ`-Irreducibility at `p = 7` via Mathlib `WeierstrassCurve` -/

/-- The elliptic curve `E_{7, 0} : y^2 = x^3 - x^2 + 49 x` over `ℚ` for `irrTriple 7 0`. -/
abbrev curveE70Q : WeierstrassCurve.Affine ℚ := ⟨0, -1, 0, 49, 0⟩

/-- `associatedCurve (irrTriple 7 0)` coincides literally with `curveE70Q` (`Δ = -7491120`). -/
private theorem associatedCurve_B_irr_7_0 :
    (associatedCurve (irrTriple 7 0)).toAffine = curveE70Q ∧
    curveE70Q.Δ = -7491120 ∧ curveE70Q.Δ ≠ 0 := by
  have h := invA2_invA4_B_irr 7 0
  have ha2 : invA2 (irrTriple 7 0) = -1 := by simpa using h.1
  have ha4 : invA4 (irrTriple 7 0) = 49 := by have := h.2.1; norm_num at this; exact this
  refine ⟨by ext <;> simp [associatedCurve, ha2, ha4], ?_, ?_⟩ <;>
    (simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num)

/-- Nonsingularity of `Q₇ = (1, 7)` on `E_{7, 0}(ℚ)`. -/
private theorem E70_Q_nonsingular_Q7 : curveE70Q.Nonsingular 1 7 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inr (by norm_num)⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num

/-- The rational point `Q₇ = (1, 7) ∈ E_{7, 0}(ℚ)`. -/
@[expose] def pointQ7 : curveE70Q.Point :=
  .some 1 7 (by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    exact ⟨(WeierstrassCurve.Affine.equation_iff 1 7).mpr (by norm_num), Or.inr (by norm_num)⟩)

/-! #### Direct Global Proof over `ℚ`: `Q₇ = (1, 7) ∉ 3 • E_{7, 0}(ℚ)` -/

/-- The monic degree-9 integer polynomial `Φ_3(x) - ψ_3(x)^2` for `x(3 P) = 1` on `E_{7, 0}`. -/
private def mul3Poly70 {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 9 - 9 * x ^ 8 - 564 * x ^ 7 - 1388 * x ^ 6 + 74382 * x ^ 5 -
  187278 * x ^ 4 + 4254572 * x ^ 3 - 1411788 * x ^ 2 + 51883209 * x - 5764801

private lemma mul3Poly70_zmod17_ne_zero : ∀ r : ZMod 17, mul3Poly70 r ≠ 0 := by decide

private lemma mul3Poly70_rat_ne_zero (x : ℚ) : mul3Poly70 x ≠ 0 := by
  intro hx
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hclear : (x.den : ℚ) ^ 9 * mul3Poly70 ((x.num : ℚ) / (x.den : ℚ)) = 0 := by
    rw [Rat.num_div_den, hx, mul_zero]
  have hpoly_q :
      ((x.num ^ 9 - 9 * x.num ^ 8 * (x.den : ℤ) - 564 * x.num ^ 7 * (x.den : ℤ) ^ 2 -
        1388 * x.num ^ 6 * (x.den : ℤ) ^ 3 + 74382 * x.num ^ 5 * (x.den : ℤ) ^ 4 -
        187278 * x.num ^ 4 * (x.den : ℤ) ^ 5 + 4254572 * x.num ^ 3 * (x.den : ℤ) ^ 6 -
        1411788 * x.num ^ 2 * (x.den : ℤ) ^ 7 + 51883209 * x.num * (x.den : ℤ) ^ 8 -
        5764801 * (x.den : ℤ) ^ 9 : ℤ) : ℚ) = 0 := by
    rw [← hclear]; simp only [mul3Poly70]; push_cast; field_simp [hden_ne]
  have hpoly_z :
      x.num ^ 9 - 9 * x.num ^ 8 * (x.den : ℤ) - 564 * x.num ^ 7 * (x.den : ℤ) ^ 2 -
      1388 * x.num ^ 6 * (x.den : ℤ) ^ 3 + 74382 * x.num ^ 5 * (x.den : ℤ) ^ 4 -
      187278 * x.num ^ 4 * (x.den : ℤ) ^ 5 + 4254572 * x.num ^ 3 * (x.den : ℤ) ^ 6 -
      1411788 * x.num ^ 2 * (x.den : ℤ) ^ 7 + 51883209 * x.num * (x.den : ℤ) ^ 8 -
      5764801 * (x.den : ℤ) ^ 9 = 0 := Int.cast_eq_zero.mp hpoly_q
  have hdvd_z : (x.den : ℤ) ∣ x.num ^ 9 := by
    refine ⟨9 * x.num ^ 8 + 564 * x.num ^ 7 * (x.den : ℤ) +
      1388 * x.num ^ 6 * (x.den : ℤ) ^ 2 - 74382 * x.num ^ 5 * (x.den : ℤ) ^ 3 +
      187278 * x.num ^ 4 * (x.den : ℤ) ^ 4 - 4254572 * x.num ^ 3 * (x.den : ℤ) ^ 5 +
      1411788 * x.num ^ 2 * (x.den : ℤ) ^ 6 - 51883209 * x.num * (x.den : ℤ) ^ 7 +
      5764801 * (x.den : ℤ) ^ 8, by linarith⟩
  have hdvd_nat : x.den ∣ x.num.natAbs ^ 9 := by
    rw [← Int.natAbs_pow]; exact Int.natCast_dvd.mp hdvd_z
  have hden1 : x.den = 1 :=
    Nat.eq_one_of_dvd_one
      ((x.reduced.symm.pow_right 9).dvd_of_dvd_mul_right (by simpa using hdvd_nat))
  have hroot_z : mul3Poly70 x.num = 0 := by
    simp only [mul3Poly70]; rw [hden1] at hpoly_z; simpa using hpoly_z
  have hroot_17 : mul3Poly70 (x.num : ZMod 17) = 0 := by
    simpa only [mul3Poly70, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_zero] using congrArg (Int.cast : ℤ → ZMod 17) hroot_z
  exact mul3Poly70_zmod17_ne_zero (x.num : ZMod 17) hroot_17

/-- **GLOBAL `ℚ`-IRREDUCIBILITY CERTIFICATION:**
In Mathlib's Mordell-Weil group `E_{7, 0}(ℚ)`, the rational point `Q₇ = (1, 7)` does NOT lie in
`3 • E_{7, 0}(ℚ)`. By Bhargava-Ho Theorem 3.1(c), this certifies that `irrTriple 7 0` is
`ℚ`-irreducible and represents a genuine nontrivial 3-Selmer element in `V^irr(ℤ) ∩ V^ls(ℤ)`. -/
theorem Q7_Q_not_in_three_E70_Q : ∀ P : curveE70Q.Point, 3 • P ≠ pointQ7 := by
  intro P hP
  rw [show (3 : ℕ) • P = P + P + P by rw [succ_nsmul, two_nsmul]] at hP
  cases P with
  | zero => exact WeierstrassCurve.Affine.Point.some_ne_zero E70_Q_nonsingular_Q7 hP.symm
  | some x y hns =>
    have hy_eq : y ^ 2 = x ^ 3 - x ^ 2 + 49 * x := by
      simpa [curveE70Q, sub_eq_add_neg] using (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
    have hy_ne0 : y ≠ 0 := by
      intro hy0
      have hneg : y = curveE70Q.negY x y := by simp [WeierstrassCurve.Affine.negY, hy0]
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hneg, zero_add] at hP
      have hy7 : y = 7 := by injection hP
      linarith
    have hy_ne_neg : y ≠ curveE70Q.negY x y := by
      intro h
      simp only [WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at h
      exact hy_ne0 (by linarith)
    have h2P := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns) hy_ne_neg
    set ℓ2 := curveE70Q.slope x x y y
    set x2 := curveE70Q.addX x x ℓ2
    set y2 := curveE70Q.addY x x y ℓ2
    have hx2_ne : x2 ≠ x := by
      intro hx2
      rcases (WeierstrassCurve.Affine.Point.X_eq_iff (W := curveE70Q)
        (h₁ := WeierstrassCurve.Affine.nonsingular_add hns hns fun h => hy_ne_neg h.2)
        (h₂ := hns)).mp hx2 with heq | hneg
      · rw [← h2P] at heq
        simp only [add_eq_right] at heq
        exact WeierstrassCurve.Affine.Point.some_ne_zero hns heq
      · rw [← h2P] at hneg
        rw [hneg, neg_add_cancel] at hP
        exact WeierstrassCurve.Affine.Point.some_ne_zero E70_Q_nonsingular_Q7 hP.symm
    rw [h2P, WeierstrassCurve.Affine.Point.add_of_X_ne
      (h₁ := WeierstrassCurve.Affine.nonsingular_add hns hns fun h => hy_ne_neg h.2)
      (h₂ := hns) hx2_ne] at hP
    have hx3_eq1 : curveE70Q.addX x2 x (curveE70Q.slope x2 x y2 y) = 1 := by injection hP
    have hℓ2_val : ℓ2 = (3 * x ^ 2 - 2 * x + 49) / (2 * y) := by
      simp only [ℓ2, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg,
        WeierstrassCurve.Affine.negY]; ring
    have hx2_val : x2 = ℓ2 ^ 2 + 1 - 2 * x := by simp only [x2, WeierstrassCurve.Affine.addX]; ring
    have hy2_val : y2 = -(ℓ2 * (x2 - x) + y) := by
      simp only [y2, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY]; ring
    have hℓ3_val : curveE70Q.slope x2 x y2 y = (y2 - y) / (x2 - x) :=
      WeierstrassCurve.Affine.slope_of_X_ne hx2_ne
    have hx3_val : ((y2 - y) / (x2 - x)) ^ 2 = x2 + x := by
      simp only [WeierstrassCurve.Affine.addX, hℓ3_val] at hx3_eq1; linarith
    set ψ3 : ℚ := 3 * x ^ 4 - 4 * x ^ 3 + 294 * x ^ 2 - 2401
    have h2y_ne : (2 : ℚ) * y ≠ 0 := mul_ne_zero (by norm_num) hy_ne0
    have h4y2_ne : (4 : ℚ) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy_ne0)
    have hx2_sub : x2 - x = -ψ3 / (4 * y ^ 2) := by
      rw [hx2_val, hℓ2_val]; field_simp [h2y_ne, h4y2_ne]; rw [hy_eq]; ring
    have hψ3_ne : ψ3 ≠ 0 := by
      intro h0; exact hx2_ne (sub_eq_zero.mp (by rw [hx2_sub, h0, neg_zero, zero_div]))
    have hslope3 : (y2 - y) / (x2 - x) =
        (16 * y ^ 4 - (3 * x ^ 2 - 2 * x + 49) * ψ3) / (2 * y * ψ3) := by
      rw [hy2_val, hℓ2_val, hx2_sub]
      field_simp [h2y_ne, h4y2_ne, hψ3_ne, sub_ne_zero.mpr hx2_ne]; ring
    have hnum : (16 * y ^ 4 - (3 * x ^ 2 - 2 * x + 49) * ψ3) ^ 2 -
        (x2 + x) * (2 * y * ψ3) ^ 2 = 0 := by
      rw [hslope3, div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero h2y_ne hψ3_ne))] at hx3_val
      linarith
    have hx2_plus :
        4 * y ^ 2 * (x2 + x) = (3 * x ^ 2 - 2 * x + 49) ^ 2 - 4 * (x - 1) * y ^ 2 := by
      rw [hx2_val, hℓ2_val]; field_simp [h2y_ne]; ring
    have hsub : (16 * y ^ 4 - (3 * x ^ 2 - 2 * x + 49) * ψ3) ^ 2 -
        ((3 * x ^ 2 - 2 * x + 49) ^ 2 - 4 * (x - 1) * y ^ 2) * ψ3 ^ 2 = 0 := by
      rw [← hx2_plus]; linear_combination hnum
    have h4f_mul : 4 * y ^ 2 * mul3Poly70 x = 0 := by
      have hident : 4 * y ^ 2 * mul3Poly70 x =
          (16 * y ^ 4 - (3 * x ^ 2 - 2 * x + 49) * ψ3) ^ 2 -
          ((3 * x ^ 2 - 2 * x + 49) ^ 2 - 4 * (x - 1) * y ^ 2) * ψ3 ^ 2 := by
        rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy_eq]; simp only [mul3Poly70, ψ3]; ring
      rw [hident, hsub]
    exact mul3Poly70_rat_ne_zero x ((mul_eq_zero.mp h4f_mul).resolve_left h4y2_ne)

/-- **COMPLETE `p = 7` IRREDUCIBLE WITNESS THEOREM:**
Specializing `irrTriple p 0` to `p = 7` yields an explicit symmetric integral triple
`irrTriple 7 0 ∈ V(ℤ)` whose curve is literally `E_{7, 0}`, refuting Bhargava-Ho line 2180
with exact invariants `(a_2, a_4, Δ', Δ) = (-1, 49, -195, -7491120)`, mod-49 reason
(`a_4(irrTriple 7 7) = 56`), and certified global `ℚ`-irreducibility `∀ P, 3 • P ≠ Q₇`.
-/
theorem bhargava_ho_p7_irreducible_witness :
    IsSymTriple (irrTriple 7 0) ∧ (associatedCurve (irrTriple 7 0)).toAffine = curveE70Q ∧
    invA2 (irrTriple 7 0) = -1 ∧ invA4 (irrTriple 7 0) = 49 ∧
    invDeltaPrime (irrTriple 7 0) = -195 ∧ invDelta (irrTriple 7 0) = -7491120 ∧
    invA4 (irrTriple 7 7) = 56 ∧ ¬ ((49 : ℤ) ∣ 56) ∧ ¬ ((7 : ℤ) ∣ (-195 : ℤ)) ∧
    (∀ P : curveE70Q.Point, 3 • P ≠ pointQ7) := by
  have h0 := invA2_invA4_B_irr 7 0
  have h7 := invA2_invA4_B_irr 7 7
  refine ⟨isSymTriple_B_irr 7 0, associatedCurve_B_irr_7_0.1, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, Q7_Q_not_in_three_E70_Q⟩
  · have := h0.1; norm_num at this; exact this
  · have := h0.2.1; norm_num at this; exact this
  · have := h0.2.2.1; norm_num at this; exact this
  · have := h0.2.2.2; norm_num at this; exact this
  · have := h7.2.1; norm_num at this; exact this

end Papers.bhargava_ho_line2180_disproof

end
