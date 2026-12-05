/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierMatchingWitness
public import Mathlib.Algebra.Star.BigOperators

/-! Finite word polynomials for expressing the lower-edge test in both
the matching model and the finite Fourier model. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierWordWitnessPolynomial

open FourierMatchingWitness
open scoped ComplexConjugate

/-- A finite list of complex coefficients paired with words in two letters. -/
abbrev Terms := List (ℂ × List Bool)

/-- List the nonzero terms of a finitely supported word polynomial. -/
def fromSupport (p : WordPoly) : Terms :=
  p.support.toList.map fun w => (p w,w)

/-- The polynomial consisting of the single letter `b` with coefficient one. -/
def ofLetter (b : Bool) : Terms := [(1,[b])]

/-- Multiply word polynomials by multiplying coefficients and concatenating words. -/
def multiply (p q : Terms) : Terms :=
  p.flatMap fun a => q.map fun b => (a.1*b.1,a.2++b.2)

/-- Conjugate each coefficient and reverse its word. -/
def adjoint (p : Terms) : Terms :=
  p.map fun a => (conj a.1,a.2.reverse)

/-- The polynomial representing `p† (A² − c²) p` for the sum `A` of the two letters. -/
def edgeTest (p : Terms) (c : ℝ) : Terms :=
  let a := ofLetter false ++ ofLetter true
  multiply (adjoint p) (multiply (multiply a a ++ [(-(c:ℂ)^2,[])]) p)

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The sum of the coefficient-weighted word products in the algebra `A`. -/
@[expose] def evaluate (P : Bool → A) (p : Terms) : A :=
  (p.map fun a => a.1 • word P a.2).sum

theorem evaluate_fromSupport (P : Bool → A) (p : WordPoly) :
    evaluate P (fromSupport p) = eval P p := by
  unfold evaluate fromSupport eval Finsupp.sum
  rw [List.map_map, Finset.sum_map_toList]
  rfl

theorem evaluate_append (P : Bool → A) (p q : Terms) :
    evaluate P (p++q) = evaluate P p + evaluate P q := by
  simp only [evaluate,List.map_append,List.sum_append]

omit [Algebra ℂ A] in
theorem word_append (P : Bool → A) (u v : List Bool) :
    word P (u++v) = word P u * word P v := by
  simp only [word,List.map_append,List.prod_append]

theorem evaluate_multiply (P : Bool → A) (p q : Terms) :
    evaluate P (multiply p q) = evaluate P p * evaluate P q := by
  have oneTerm (a : ℂ × List Bool) :
      evaluate P (q.map fun b => (a.1*b.1,a.2++b.2)) =
        (a.1 • word P a.2)*evaluate P q := by
    induction q with
    | nil => simp [evaluate]
    | cons b q ih =>
      change (a.1*b.1) • word P (a.2++b.2) + evaluate P (q.map _) =
        (a.1 • word P a.2) * (b.1 • word P b.2 + evaluate P q)
      rw [ih, word_append, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm a.1 b.1]
  induction p with
  | nil => simp [multiply, evaluate]
  | cons a p ih =>
    change evaluate P ((q.map fun b => (a.1*b.1,a.2++b.2)) ++ multiply p q) =
      (a.1 • word P a.2 + evaluate P p)*evaluate P q
    rw [evaluate_append, oneTerm, ih, add_mul]

variable [StarRing A] [StarModule ℂ A]

omit [StarModule ℂ A] [Algebra ℂ A] in
theorem word_reverse (P : Bool → A) (hs : ∀ b, star (P b) = P b) (w : List Bool) :
    word P w.reverse = star (word P w) := by
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    rw [List.reverse_cons, word_append, ih]
    simp [word, StarMul.star_mul, hs]

theorem evaluate_adjoint (P : Bool → A) (hs : ∀ b, star (P b) = P b) (p : Terms) :
    evaluate P (adjoint p) = star (evaluate P p) := by
  induction p with
  | nil => simp [evaluate,adjoint]
  | cons a p ih =>
    change conj a.1 • word P a.2.reverse + evaluate P (adjoint p) =
      star (a.1 • word P a.2 + evaluate P p)
    rw [star_add, star_smul, word_reverse P hs, ih]
    rfl

/-- The polynomial evaluates to the signed squared-norm test for A=P+Q. -/
theorem evaluate_edgeTest (P : Bool → A) (hs : ∀ b, star (P b) = P b) (p : Terms) (c : ℝ) :
    evaluate P (edgeTest p c) = star (evaluate P p) *
      ((P false+P true)^2 - (c:ℂ)^2 • 1) * evaluate P p := by
  simp only [edgeTest, evaluate_multiply, evaluate_adjoint P hs, evaluate_append]
  have oneLetter (b : Bool) : evaluate P (ofLetter b) = P b := by
    simp [evaluate,word,ofLetter]
  simp only [oneLetter]
  have constant : evaluate P [(-(c:ℂ)^2,[])] = -((c:ℂ)^2 • (1:A)) := by
    simp [evaluate,word]
  rw [constant, sq (P false+P true), sub_eq_add_neg, mul_assoc]

end FourierWordWitnessPolynomial

end

end Papers.fourier_ten_percent
