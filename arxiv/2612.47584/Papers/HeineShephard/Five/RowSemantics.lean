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

public import Papers.HeineShephard.Five.ComparisonRows
public import Papers.HeineShephard.Five.ConeDecision

/-!
# Arithmetic meaning of the comparison rows

Evaluation reads off the coefficient vector, retained points and
linear functionals. Every direction appears once for each slot.
The only products of variables are the scalar products used in
the support conditions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

namespace GridAlgorithm

open Approximation.Program PolytopeSearch CoeffSpace

variable {k : ℕ} {j : Fin k → ℕ}

/-- The coefficient variables of the assignment. -/
def coefficients (x : Column n d j → ℝ) : Coefficients n d :=
  fun a => x (.input a)

/-- Read the coordinates of a retained point. -/
def position (x : Column n d j → ℝ) (i : Fin n) (p : Labels n d j) : Space d :=
  fun t => x (.point i p t)

/-- Read the normal as a linear functional. -/
def functional (x : Column n d j → ℝ) (p : Slots n j) : Normal d :=
  normal (fun t => x (.normal p t))

/-- The first n entries in one integer substitution. -/
def firstWeights (z : Sample (n + m) d) : Fin n → ℝ :=
  fun i => (z.val (Fin.castAdd m i) : ℝ)

/-- The linear comparison for one substitution. -/
def ComparisonAt (D : Data n m d k) (x : Column n d D.dim → ℝ) (z : Sample (n + m) d) : Prop :=
  evaluate (coefficients x) (firstWeights z) - D.volume z =
    ∑ p : Slots n D.dim, weight (firstWeights z) p.2.1 * (D.mass z p.1 : ℝ) *
      ((∑ i, firstWeights z i * x (.support i p)) -
        functional x p (latticeCast d (D.piece z p.1)))

/-- The concrete meaning of the finite rows before changing face indices
and absorbing the change of projected volume units. -/
structure Conditions (D : Data n m d k) (x : Column n d D.dim → ℝ) : Prop where
  /-- The input belongs to the unit simplex. -/
  simplex : InSimplex (coefficients x)
  /-- The origin and every pairwise width inequality. -/
  width : ∀ i t, position x i none t = 0 ∧ ∀ p q,
    position x i p t - position x i q t ≤ x (.width i t)
  /-- The corner equations, one for each coordinate of each corner. -/
  corners : ∀ a t, 4 * (d : ℝ) ^ 2 * (∑ i, position x i (some (.inr a)) t) =
    corner a t * (∑ i, ∑ l, x (.width i l))
  /-- The support values are attained at their designated points and nowhere exceeded. -/
  support : ∀ i p, functional x p (position x i (some (.inl p))) = x (.support i p) ∧
    ∀ q, functional x p (position x i q) ≤ x (.support i p)
  /-- All normals lie in their assigned closed cones. -/
  cones : ∀ p, Allowed (D.rows p.1) (functional x p)
  /-- The substituted linear equations. -/
  comparisons : ∀ z, ComparisonAt D x z

private theorem factor_value {r : ℕ} (a : MultiIndex n r) (y : Fin n → ℕ) :
    (factor y a : ℝ) = weight (fun i => (y i : ℝ)) a := by
  simp [weight, factor, List.prod_ofFn]

private theorem linear_value (x : Column n d j → ℝ) (p : Slots n j) (u : Fin d → ℤ) :
    Expr.value x (linear p u) = functional x p (latticeCast d u) := by
  simp [linear, functional, normal_apply, Expr.total_value, Expr.atom_value,
    Expr.scale_value, mul_comm]

private theorem dot_value (x : Column n d j → ℝ) (i : Fin n)
    (p : Slots n j) (q : Labels n d j) :
    Expr.value x (dot i p q) = functional x p (position x i q) := by
  simp [dot, functional, normal_apply, position, Expr.total_value, Expr.pair_value]

private theorem holds_flatMap {ι V : Type} (x : V → ℝ) (L : List ι) (f : ι → Rows V) :
    Rows.Holds x (L.flatMap f) ↔ ∀ u ∈ L, Rows.Holds x (f u) := by
  constructor
  · intro h u hu r hr
    exact h r (List.mem_flatMap.mpr ⟨u, hu, hr⟩)
  · intro h r hr
    obtain ⟨u, hu, hr⟩ := List.mem_flatMap.mp hr
    exact h u hu r hr

private theorem comparisonRow_iff (D : Data n m d k) (x : Column n d D.dim → ℝ)
    (z : Sample (n + m) d) : Rows.Holds x (comparisonRow D z) ↔ ComparisonAt D x z := by
  simp only [comparisonRow, Rows.holds_equal, Expr.sub_value, Expr.total_value,
    Expr.scale_value, Expr.atom_value, Expr.scalar_value, Rat.cast_mul, Rat.cast_natCast,
    factor_value, linear_value, ComparisonAt, evaluate, coefficients, weight, firstWeights]
  simp only [mul_comm]

/-- Row-by-row correctness of the executable compiler. -/
theorem compile_iff (D : Data n m d k) (x : Column n d D.dim → ℝ) :
    Rows.Holds x (compile D) ↔ Conditions D x := by
  have hc (a : Fin d → Bool) (i : Fin d) :
      (((if a i then 1 else -1) : ℚ) : ℝ) = corner a i := by
    unfold corner
    split <;> simp
  simp only [compile, simplexRows, widthRows, cornerRows, supportRows, coneRows,
    Rows.holds_both, Rows.holds_all, Rows.holds_equal, Rows.holds_le, holds_flatMap,
    Expr.sub_value, Expr.total_value, Expr.scale_value, Expr.atom_value, Expr.scalar_value,
    Rat.cast_zero, Rat.cast_one, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast,
    hc, linear_value, dot_value, comparisonRow_iff]
  exact ⟨fun ⟨a, b, c, e, f, g⟩ => ⟨a, b, c, e, f, g⟩,
    fun h => ⟨h.simplex, h.width, h.corners, h.support, h.cones, h.comparisons⟩⟩

end GridAlgorithm

end Papers.HeineShephard.Comparison

end

end
