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
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The boundary series of a simplex and the increment of a stacking

The series has constant coefficient one and coefficient of degree
`i + 1` equal to the number of `i`-faces. Its derivative is the sum
of the vertex-figure series. The identities below allow us to obtain
the needed evaluation at `-1/2` directly from sparsity of the links.
-/

open Polynomial Finset

noncomputable section

namespace Cubical.BoundarySeries

/-- Face polynomial of the boundary of an m-simplex. -/
def simplex (m : ℕ) : ℝ[X] := (1 + X) ^ (m + 1) - X ^ (m + 1)

/-- Change in the boundary face polynomial after one simplicial stacking. -/
def increment (m : ℕ) : ℝ[X] := X * (1 + X) ^ m - (1 + X) * X ^ m

/-- The polynomial predicted for a stacked simplicial m-polytope with v vertices. -/
def model (m v : ℕ) : ℝ[X] := simplex m + (v - (m : ℝ[X]) - 1) * increment m

theorem derivative_simplex (m : ℕ) :
    derivative (simplex (m + 1)) = (m + 2 : ℝ[X]) * simplex m := by
  simp only [simplex, map_sub, derivative_pow_succ, map_add, derivative_one, derivative_X,
    zero_add, Nat.cast_add, Nat.cast_one, map_natCast, map_one]
  ring

theorem derivative_increment (m : ℕ) :
    derivative (increment (m + 1)) = simplex m + (m + 1 : ℝ[X]) * increment m := by
  simp only [increment, simplex, map_sub, derivative_mul, derivative_pow_succ, map_add,
    derivative_one, derivative_X, zero_add, map_natCast, map_one]
  ring

theorem derivative_model (m v : ℕ) :
    derivative (model (m + 1) v) =
      v * simplex m + (m + 1 : ℝ[X]) * (v - m - 2) * increment m := by
  simp only [model, map_add, map_sub, derivative_simplex, derivative_mul,
    derivative_natCast, derivative_one, derivative_increment, Nat.cast_add, Nat.cast_one]
  ring

theorem sum_model {V : Type*} [Fintype V] (m : ℕ) (u : V → ℕ)
    (hu : ∑ v, u v + (m + 2) * (m + 1) = 2 * (m + 1) * Fintype.card V) :
    ∑ v, model m (u v) = derivative (model (m + 1) (Fintype.card V)) := by
  have he : ∑ v, (u v : ℝ[X]) + (m + 2) * (m + 1) =
      2 * (m + 1) * (Fintype.card V : ℝ[X]) := by exact_mod_cast hu
  rw [derivative_model]
  simp only [model, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul]
  rw [eq_sub_of_add_eq he]
  ring

theorem model_zero (m v : ℕ) (hm : 1 ≤ m) : (model m v).eval 0 = 1 := by
  simp [model, simplex, increment, zero_pow (Nat.ne_of_gt hm)]

theorem eval_half (m v : ℕ) :
    (2 : ℝ) ^ (m + 1) * (model m v).eval (-1 / 2) =
      (1 - (-1 : ℝ) ^ (m + 1)) * (m + 2 - (v : ℝ)) := by
  simp only [model, simplex, increment, eval_add, eval_mul, eval_pow, eval_sub, eval_natCast,
    eval_X, eval_one]
  have h₁ : (2 : ℝ) ^ m * (1 + -1 / 2) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have h₂ : (2 : ℝ) ^ m * (-1 / 2) ^ m = (-1) ^ m := by
    rw [← mul_pow]; norm_num
  simp only [pow_succ]
  linear_combination (m + 2 - (v : ℝ)) * h₁ + (m + 2 - (v : ℝ)) * h₂

theorem eq_of_derivative {p q : ℝ[X]} (hd : derivative p = derivative q)
    (h₀ : p.eval 0 = q.eval 0) : p = q := by
  have he : derivative (p - q) = 0 := by rw [map_sub, hd, sub_self]
  have hc := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp he)
  have hz : (p - q).eval 0 = 0 := by rw [eval_sub, h₀, sub_self]
  rw [hc, eval_C] at hz
  exact sub_eq_zero.mp (hc.trans (by rw [hz, map_zero]))

end Cubical.BoundarySeries

end
end Papers.arxiv_2612_40165
