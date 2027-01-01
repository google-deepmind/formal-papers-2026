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

public import Papers.HeineShephard.Five.IntegralCone
public import Papers.HeineShephard.Five.LatticeFrame

/-!
# Integer linear equations for Minkowski summands

Write rQ = P + A. For each vertex qᵢ of Q take pᵢ and aᵢ with
pᵢ + aᵢ = r qᵢ. Then pᵢ + r qⱼ − pⱼ belongs to rQ for every i, j.
The equations below express this inclusion without using a facet
description. They are homogeneous in the unknowns.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open Matrix
namespace SummandRows

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Variables for two signs of each coordinate, a common scale and
nonnegative barycentric weights for each ordered pair. -/
abbrev Column (ι : Type) (d : ℕ) :=
  ((ι × Fin d) ⊕ (ι × Fin d)) ⊕ (Unit ⊕ (ι × ι × ι))

/-- The extra coordinate expresses the mass of the barycentric weights. -/
abbrev Row (ι : Type) (d : ℕ) := ι × ι × Option (Fin d)

/-- The unknown support point of the summand at the given vertex. -/
def point (x : Column ι d → ℝ) (i : ι) (k : Fin d) :=
  x (.inl (.inl (i, k))) - x (.inl (.inr (i, k)))

/-- The dilation factor for the given polytope. -/
def scale (x : Column ι d → ℝ) := x (.inr (.inl ()))

/-- Slack coordinates for one inclusion into the scaled polytope. -/
def slack (x : Column ι d → ℝ) (i j k : ι) := x (.inr (.inr (i, j, k)))

/-- Homogeneous coordinates of an integral vertex. -/
def entry (q : ι → Fin d → ℤ) (i : ι) (k : Option (Fin d)) :=
  k.elim 1 (q i)

/-- One coefficient in the difference of two support points. -/
def coeff (i j : ι) (k : Option (Fin d)) (u : ι × Fin d) : ℤ :=
  if some u.2 = k then (if u.1 = j then 1 else 0) - (if u.1 = i then 1 else 0) else 0

/-- Fixed linear system. The point at i plus the complementary point
at j is a weighted sum of the vertices, with total weight equal to
the dilation factor. -/
def matrix (q : ι → Fin d → ℤ) : Matrix (Row ι d) (Column ι d) ℤ :=
  Matrix.of fun z =>
    let i := z.1
    let j := z.2.1
    let k := z.2.2
    Sum.elim (Sum.elim (coeff i j k) (fun u => -coeff i j k u))
      (Sum.elim (fun _ => -entry q j k) (fun u =>
        if u.1 = i ∧ u.2.1 = j then entry q u.2.2 k else 0))

omit [Fintype ι] in
theorem matrix_bound {q : ι → Fin d → ℤ} {H : ℕ} (h : ∀ i j, |q i j| ≤ H)
    (r : Row ι d) (c : Column ι d) : |matrix q r c| ≤ ((H + 1 : ℕ) : ℤ) := by
  have he (i k) : |entry q i k| ≤ ((H + 1 : ℕ) : ℤ) := by
    cases k with
    | none => simp [entry]
    | some j => exact (h i j).trans (by omega)
  rcases c with (v | v) | (_ | v)
  · simp only [matrix, of_apply, Sum.elim_inl, coeff]
    split_ifs <;> norm_num <;> omega
  · simp only [matrix, of_apply, Sum.elim_inl, Sum.elim_inr, abs_neg, coeff]
    split_ifs <;> norm_num <;> omega
  · exact (abs_neg _).trans_le (he _ _)
  · simp only [matrix, of_apply, Sum.elim_inr]
    split
    · exact he _ _
    · rw [abs_zero]
      exact Int.natCast_nonneg _

theorem equations (q : ι → Fin d → ℤ) (x : Column ι d → ℝ) :
    IntegralCone.realMatrix (matrix q) *ᵥ x = 0 ↔
      ∀ i j, (∑ k, slack x i j k) = scale x ∧
        ∑ k, slack x i j k • latticeCast d (q k) =
          point x i + scale x • latticeCast d (q j) - point x j := by
  have hg (g : ι → ι → ℝ) (j : ι) :
      (∑ k, ∑ l, if k = j then g k l else 0) = ∑ l, g j l := by
    rw [Finset.sum_comm]
    simp
  have hm (i j : ι) : (IntegralCone.realMatrix (matrix q) *ᵥ x) (i, j, none) =
      -(scale x) + ∑ k, slack x i j k := by
    simp [matrix, coeff, entry, IntegralCone.realMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel, slack, scale, hg]
  have hc (i j : ι) (k : Fin d) : (IntegralCone.realMatrix (matrix q) *ᵥ x) (i, j, some k) =
      point x j k - point x i k - scale x * (q j k : ℝ) +
        ∑ l, slack x i j l * (q l k : ℝ) := by
    simp [matrix, coeff, entry, IntegralCone.realMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel, slack, scale, point, sub_mul,
      Finset.sum_sub_distrib, mul_comm (x _)]
    ring
  constructor
  · intro h i j
    simp only [h, Pi.zero_apply] at hm hc
    constructor
    · linarith only [hm i j]
    · ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, latticeCast_apply, Pi.sub_apply,
        Pi.add_apply]
      linarith only [hc i j k]
  · intro h
    ext ⟨i, j, k⟩
    cases k with
    | none => rw [hm, (h i j).1, neg_add_cancel, Pi.zero_apply]
    | some k =>
      have he := congrFun (h i j).2 k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, latticeCast_apply, Pi.sub_apply,
        Pi.add_apply] at he
      rw [hc, Pi.zero_apply, he]
      ring

end SummandRows

end Papers.HeineShephard.Comparison

end

end
