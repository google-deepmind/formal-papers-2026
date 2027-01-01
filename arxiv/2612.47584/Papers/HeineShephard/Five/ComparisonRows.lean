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

public import Papers.HeineShephard.Five.Substitutions
public import Papers.HeineShephard.Approximation.Syntax

/-!
# Quadratic rows for the finite comparison criterion

The row generator has no geometric inputs. All constants are rational
and all index sets are enumerated by lists. Only the support conditions
require products of two variables.
-/

@[expose] public section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

namespace GridAlgorithm

open Approximation.Program RationalHulls

variable {k : ℕ} {j : Fin k → ℕ}

/-- Rational data for the comparison at one level. The parameter k is
the number of proper nonempty faces and m is the number of tests. -/
structure Data (n m d k : ℕ) where
  /-- Cone dimensions. -/
  dim : Fin k → ℕ
  /-- Homogeneous inequalities defining each closed cone. -/
  rows : Fin k → List (Fin d → ℤ)
  /-- Volume at an integer substitution. -/
  volume : Sample (n + m) d → ℚ
  /-- Projected face volume. -/
  mass : Sample (n + m) d → Fin k → ℚ
  /-- Integral support piece. -/
  piece : Sample (n + m) d → Fin k → Fin d → ℤ

/-- Finite indices for the support directions, including padding. -/
abbrev Slots (n : ℕ) (j : Fin k → ℕ) :=
  Σ i, MultiIndex n (j i - 1) × Fin (n + j i)

/-- The origin, support points and cube corners. -/
abbrev Labels (n d : ℕ) (j : Fin k → ℕ) := Option (Slots n j ⊕ (Fin d → Bool))

/-- The arithmetic columns of §5.3. -/
inductive Column (n d : ℕ) (j : Fin k → ℕ) where
  /-- Coefficient of an input monomial. -/
  | input : MultiIndex n d → Column n d j
  /-- A coordinate of a retained point. -/
  | point : Fin n → Labels n d j → Fin d → Column n d j
  /-- A coordinate of a normal. -/
  | normal : Slots n j → Fin d → Column n d j
  /-- A coordinate width bound. -/
  | width : Fin n → Fin d → Column n d j
  /-- A support value at a specified normal. -/
  | support : Fin n → Slots n j → Column n d j

/-- Slots in order of cone, exponent and local index. -/
def slots (n : ℕ) (j : Fin k → ℕ) : Listing (Slots n j) :=
  let L := fun i => pairs (Listing.powers n (j i - 1)) (Listing.fin (n + j i))
  Listing.cover ((List.finRange k).flatMap fun i => (L i).items.map (Sigma.mk i)) (by
    rintro ⟨i, p⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
      List.mem_map.mpr ⟨p, (L i).includes p, rfl⟩⟩)

/-- The sign vectors indexing the corners of a coordinate cube. -/
def corners (d : ℕ) : Listing (Fin d → Bool) :=
  Listing.cover (selections (fun _ : Fin d => [false, true])) (by
    intro x
    exact (mem_selections _ _).mpr (by intro i; cases x i <;> simp))

/-- Labels used to index the retained points of a body. -/
def labels (n d : ℕ) (j : Fin k → ℕ) : Listing (Labels n d j) :=
  let _ : DecidableEq (Slots n j) := inferInstance
  let L := either (slots n j) (corners d)
  Listing.cover (none :: L.items.map some) (by
    rintro (_ | x) <;> simp [L.includes])

/-- Predicate rows for the coefficient simplex. -/
def simplexRows (n d : ℕ) (j : Fin k → ℕ) : Rows (Column n d j) :=
  let L := Listing.powers n d
  Rows.both (Rows.all L (fun a => Rows.le (.scalar 0) (.atom (.input a))))
    (Rows.equal (.total L (fun a => .atom (.input a))) (.scalar 1))

/-- The designated zero point and all width constraints. -/
def widthRows (n d : ℕ) (j : Fin k → ℕ) : Rows (Column n d j) :=
  Rows.all (Listing.fin n) fun i => Rows.all (Listing.fin d) fun t =>
    Rows.both (Rows.equal (.atom (.point i none t)) (.scalar 0))
      (Rows.all (labels n d j) fun p => Rows.all (labels n d j) fun q =>
        Rows.le (.sub (.atom (.point i p t)) (.atom (.point i q t))) (.atom (.width i t)))

/-- The linear equations for all corners of the designated cube. -/
def cornerRows (n d : ℕ) (j : Fin k → ℕ) : Rows (Column n d j) :=
  Rows.all (corners d) fun a => Rows.all (Listing.fin d) fun t =>
    Rows.equal
      (.scale (4 * (d : ℚ) ^ 2)
        (.total (Listing.fin n) fun i => .atom (.point i (some (.inr a)) t)))
      (.scale (if a t then 1 else -1)
        (.total (Listing.fin n) fun i =>
          .total (Listing.fin d) fun l => .atom (.width i l)))

/-- The scalar product of a variable normal and a variable point. -/
def dot (i : Fin n) (p : Slots n j) (q : Labels n d j) : Expr (Column n d j) :=
  Expr.total (Listing.fin d) fun t => .pair (.normal p t) (.point i q t)

/-- The quadratic rows attaining and bounding each support value. -/
def supportRows (n d : ℕ) (j : Fin k → ℕ) : Rows (Column n d j) :=
  Rows.all (Listing.fin n) fun i => Rows.all (slots n j) fun p =>
    Rows.both (Rows.equal (dot i p (some (.inl p))) (.atom (.support i p)))
      (Rows.all (labels n d j) fun q => Rows.le (dot i p q) (.atom (.support i p)))

/-- Apply a variable normal to an integral constant vector. -/
def linear (p : Slots n j) (u : Fin d → ℤ) : Expr (Column n d j) :=
  Expr.total (Listing.fin d) fun t => .scale (u t) (.atom (.normal p t))

/-- Linear inequalities keeping each normal in its closed cone. -/
def coneRows (D : Data n m d k) : Rows (Column n d D.dim) :=
  Rows.all (slots n D.dim) fun p => (D.rows p.1).flatMap fun u =>
    Rows.le (.scalar 0) (linear p u)

/-- Integer substitution weight of a monomial. -/
def factor {r : ℕ} (x : Fin n → ℕ) (a : MultiIndex n r) : ℚ :=
  (List.ofFn fun i => (x i : ℚ) ^ (a.val i : ℕ)).prod

/-- A single substituted linear equation. Its right side is a sum
over all slots, with the same projected volume for one cone. -/
def comparisonRow (D : Data n m d k) (z : Sample (n + m) d) : Rows (Column n d D.dim) :=
  let x := fun i : Fin n => z.val (Fin.castAdd m i)
  Rows.equal
    (.sub (.total (Listing.powers n d) fun a =>
      .scale (factor x a) (.atom (.input a))) (.scalar (D.volume z)))
    (.total (slots n D.dim) fun p => .scale (factor x p.2.1 * D.mass z p.1)
      (.sub (.total (Listing.fin n) fun i => .scale (x i) (.atom (.support i p)))
        (linear p (D.piece z p.1))))

/-- Emit the finite rational quadratic system from the precomputed data. -/
def compile (D : Data n m d k) : Rows (Column n d D.dim) :=
  Rows.both (simplexRows n d D.dim)
    (Rows.both (widthRows n d D.dim)
    (Rows.both (cornerRows n d D.dim)
    (Rows.both (supportRows n d D.dim)
    (Rows.both (coneRows D) (Rows.all (samples (n + m) d) (comparisonRow D))))))

end GridAlgorithm

end Papers.HeineShephard.Comparison

end
