/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurRootCount
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Algebraic multiplicity of the roots of a symmetric definite pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Polynomial

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The determinant of the matrix polynomial zB − C. -/
noncomputable def pencilDetPolynomial (C B : Matrix d d ℝ) : Polynomial ℝ :=
  (Matrix.of fun i j ↦ Polynomial.X * Polynomial.C (B i j) - Polynomial.C (C i j)).det

/-- The algebraic multiplicity of a pencil root counts its occurrences in an ordered eigenbasis. -/
theorem OrderedPencilBasis.detPolynomial_rootMultiplicity {C B : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) (t : ℝ) :
    (pencilDetPolynomial C B).rootMultiplicity t =
      (Finset.univ.filter (fun k ↦ F.root k = t)).card := by
  classical
  have factor : pencilDetPolynomial C B =
      Polynomial.C B.det * ∏ k, (Polynomial.X - Polynomial.C (F.root k)) := by
    apply Polynomial.funext
    intro z
    have evalDet : (pencilDetPolynomial C B).eval z = (z • B - C).det := by
      rw [pencilDetPolynomial, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp [RingHom.mapMatrix_apply, smul_eq_mul]
      exact mul_comm _ _
    rw [evalDet, F.det_shift_eq_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp
  rw [factor, ← Polynomial.count_roots, Polynomial.roots_C_mul _ F.metric_pos.det_pos.ne']
  let roots := Finset.univ.val.map F.root
  have hp : (∏ k, (Polynomial.X - Polynomial.C (F.root k))) =
      (roots.map fun z ↦ Polynomial.X - Polynomial.C z).prod := by
    simp only [roots, Multiset.map_map, Finset.prod, Function.comp_def]
  rw [hp, Polynomial.roots_multiset_prod_X_sub_C, Multiset.count_map]
  simp only [Finset.card, Finset.filter_val, eq_comm (a := t)]

end Papers.arxiv_2612_50207
