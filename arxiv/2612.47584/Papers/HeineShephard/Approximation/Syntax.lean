/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Approximation.Enumeration

/-!
# An executable format for rational quadratic systems

A term stores one rational coefficient and up to two variables. Repeating
a variable represents a square and a missing variable contributes one.
Each row has two lists of terms and one comparison tag.
-/

@[expose] public section

namespace Papers.HeineShephard.Approximation.Program

open VolumePolynomials CoeffSpace Finset

variable {n d s : ℕ}

variable {V ι : Type}

/-- Sparse rational quadratics. Empty lists are zero. -/
abbrev Expr (V : Type) := List (ℚ × Option V × Option V)

/-- A list of rows, each tagged true for equality or false for weak inequality. -/
abbrev Rows (V : Type) := List (Bool × Expr V × Expr V)

namespace Expr

/-- Rational scalar. -/
def scalar (r : ℚ) : Expr V := [(r, none, none)]

/-- A single variable. -/
def atom (v : V) : Expr V := [(1, some v, none)]

/-- A product of two variables. -/
def pair (v w : V) : Expr V := [(1, some v, some w)]

/-- Sum of the two lists. -/
def add (a b : Expr V) : Expr V := a ++ b

/-- Multiplication by a rational constant. -/
def scale (q : ℚ) (a : Expr V) : Expr V := a.map fun t => (q * t.1, t.2)

/-- Difference of two expressions. -/
def sub (a b : Expr V) : Expr V := add a (scale (-1) b)

/-- Sum over a finite index type with explicit enumeration. -/
def total (L : Listing ι) (f : ι → Expr V) : Expr V := L.items.flatMap f

/-- Real value of a monomial list. -/
noncomputable def value (x : V → ℝ) (a : Expr V) : ℝ :=
  (a.map fun t => (t.1 : ℝ) * t.2.1.elim 1 x * t.2.2.elim 1 x).sum

theorem scalar_value (x : V → ℝ) (q : ℚ) : value x (scalar q) = q := by
  simp [value, scalar]

theorem atom_value (x : V → ℝ) (v : V) : value x (atom v) = x v := by
  simp [value, atom]

theorem pair_value (x : V → ℝ) (v w : V) : value x (pair v w) = x v * x w := by
  simp [value, pair]

theorem add_value (x : V → ℝ) (a b : Expr V) : value x (add a b) = value x a + value x b := by
  simp [value, add]

theorem scale_value (x : V → ℝ) (q : ℚ) (a : Expr V) :
    value x (scale q a) = (q : ℝ) * value x a := by
  induction a with
  | nil => simp [value, scale]
  | cons t a ih =>
    change value x (add [(q * t.1, t.2)] (scale q a)) =
      (q : ℝ) * value x (add [t] a)
    rw [add_value, add_value, ih]
    simp [value, mul_add, mul_assoc]

theorem sub_value (x : V → ℝ) (a b : Expr V) :
    value x (sub a b) = value x a - value x b := by
  simp [sub, add_value, scale_value, sub_eq_add_neg]

theorem total_value [Fintype ι] (x : V → ℝ) (L : Listing ι) (f : ι → Expr V) :
    value x (total L f) = ∑ i, value x (f i) := by
  rw [← L.sum]
  unfold total
  generalize L.items = l
  induction l with
  | nil => simp [value]
  | cons i l ih =>
    change value x (add (f i) (l.flatMap f)) = _
    rw [add_value, ih, List.map_cons, List.sum_cons]

open MvPolynomial

/-- Interpret the list in the ordinary multivariate polynomial ring. -/
noncomputable def polyOf (a : Expr V) : MvPolynomial V ℚ :=
  (a.map fun t => C t.1 * t.2.1.elim 1 X * t.2.2.elim 1 X).sum

theorem eval_polyOf (x : V → ℝ) (a : Expr V) :
    eval₂ (algebraMap ℚ ℝ) x (polyOf a) = value x a := by
  induction a with
  | nil => simp [polyOf, value]
  | cons t a ih =>
    obtain ⟨q, _ | v, _ | w⟩ := t <;>
      simp only [polyOf, value, List.map_cons, List.sum_cons, Option.elim_none, Option.elim_some,
        eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_one] at ih ⊢ <;>
      rw [ih] <;> rfl

theorem degree_polyOf (a : Expr V) : (polyOf a).totalDegree ≤ 2 := by
  induction a with
  | nil => simp [polyOf]
  | cons t a ih =>
    have hdeg (o : Option V) : (o.elim (1 : MvPolynomial V ℚ) X).totalDegree ≤ 1 := by
      cases o <;> simp
    rw [polyOf, List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le ?_ ih)
    refine (totalDegree_mul _ _).trans ?_
    have h := totalDegree_mul (C t.1 : MvPolynomial V ℚ) (t.2.1.elim 1 X)
    rw [totalDegree_C, zero_add] at h
    exact add_le_add (h.trans (hdeg _)) (hdeg _)

end Expr

namespace Rows

/-- A single equation. -/
def equal (a b : Expr V) : Rows V := [(true, a, b)]

/-- A single weak inequality. -/
def le (a b : Expr V) : Rows V := [(false, a, b)]

/-- Conjunction by concatenation. -/
def both (A B : Rows V) : Rows V := A ++ B

/-- Two weak inequalities bounding the absolute value. -/
def bound (a b : Expr V) : Rows V := both (le a b) (le (Expr.scale (-1) a) b)

/-- Conjoin the entire indexed family. -/
def all (L : Listing ι) (f : ι → Rows V) : Rows V := L.items.flatMap f

/-- Satisfaction of every equation and inequality by an assignment x. -/
def Holds (x : V → ℝ) (A : Rows V) : Prop :=
  ∀ r ∈ A, if r.1 then Expr.value x r.2.1 = Expr.value x r.2.2
    else Expr.value x r.2.1 ≤ Expr.value x r.2.2

theorem holds_equal (x : V → ℝ) (a b : Expr V) :
    Holds x (equal a b) ↔ Expr.value x a = Expr.value x b := by
  simp [Holds, equal]

theorem holds_le (x : V → ℝ) (a b : Expr V) :
    Holds x (le a b) ↔ Expr.value x a ≤ Expr.value x b := by
  simp [Holds, le]

theorem holds_both (x : V → ℝ) (A B : Rows V) :
    Holds x (both A B) ↔ Holds x A ∧ Holds x B := by
  simp only [Holds, both, List.forall_mem_append]

theorem holds_bound (x : V → ℝ) (a b : Expr V) :
    Holds x (bound a b) ↔ |Expr.value x a| ≤ Expr.value x b := by
  simp only [bound, holds_both, holds_le, Expr.scale_value, Rat.cast_neg, Rat.cast_one,
    neg_one_mul, abs_le]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem holds_all (x : V → ℝ) (L : Listing ι) (f : ι → Rows V) :
    Holds x (all L f) ↔ ∀ i, Holds x (f i) := by
  constructor
  · intro h i r hr
    exact h r (List.mem_flatMap.mpr ⟨i, L.includes i, hr⟩)
  intro h r hr
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
  exact h i r hi

end Rows

end Papers.HeineShephard.Approximation.Program
