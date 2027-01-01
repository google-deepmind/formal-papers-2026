/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Limits

namespace Papers.other_five_squarings

@[expose] public section

/-!
# The two interpolation simplices for the explicit gaps

At every ordered system of seventeen positive nodes, signed interpolation
errors provide the coordinates of a competitor relative to a target. The
slope simplex uses their signs. The translated simplex only uses their
absolute values and applies to competitors with no range constraint.
-/

namespace Paper46Simplex

open Polynomial Finset Paper46Rows

noncomputable section

/-- Squared abscissae used as the interpolation nodes for the factor polynomial. -/
def nodes (x : Fin 17 → ℝ) (i : Fin 17) : ℝ := x i ^ 2

/-- Value at zero of the ith Lagrange basis polynomial on the squared nodes. -/
def weight (x : Fin 17 → ℝ) (i : Fin 17) : ℝ :=
  (Lagrange.basis univ (nodes x) i).eval 0

/-- Lagrange basis polynomial rescaled by the inverse of its value at zero. -/
def ray (x : Fin 17 → ℝ) (i : Fin 17) : ℝ[X] :=
  C (weight x i)⁻¹ * Lagrange.basis univ (nodes x) i

/-- Weighted difference of the two factors at the ith squared node. -/
def error (x : Fin 17 → ℝ) (h g : ℝ[X]) (i : Fin 17) : ℝ :=
  (h - g).eval (nodes x i) * weight x i

/-- Linear combination of the normalized rays with coefficients b. -/
def offset (x b : Fin 17 → ℝ) : ℝ[X] :=
  ∑ i, C (b i) * ray x i

/-- The base point h and its displacements along the seventeen negative rays. -/
def vertices (x : Fin 17 → ℝ) (h : ℝ[X]) (d : Fin 17 → ℝ) : Fin 18 → ℝ[X] :=
  Fin.cons h (fun i => h - C (d i) * ray x i)

/-- Linear combination of the eighteen vertex polynomials with weights a. -/
def blend (v : Fin 18 → ℝ[X]) (a : Fin 18 → ℝ) : ℝ[X] :=
  ∑ j, C (a j) * v j

/-- Prepend the weight that makes the eighteen coordinates sum to one. -/
def barycentric (u : Fin 17 → ℝ) : Fin 18 → ℝ :=
  Fin.cons (1 - ∑ i, u i) u

theorem nodes_mono {x : Fin 17 → ℝ} (hm : StrictMono x) (hx : ∀ i, 0 < x i) :
    StrictMono (nodes x) :=
  fun i j hij => (sq_lt_sq₀ (hx i).le (hx j).le).mpr (hm hij)

theorem weight_ne_zero {x : Fin 17 → ℝ} (hm : StrictMono x) (hx : ∀ i, 0 < x i)
    (i : Fin 17) : weight x i ≠ 0 := by
  have hs : 0 < (-1 : ℝ) ^ i.val * weight x i :=
    signed_basis_pos (nodes_mono hm hx) (fun j => sq_pos_of_pos (hx j)) i
  exact right_ne_zero_of_mul hs.ne'

theorem error_sum {x : Fin 17 → ℝ} (hm : StrictMono x) (hx : ∀ i, 0 < x i)
    {h g : ℝ[X]} (hh : h.natDegree ≤ 16) (hg : g.natDegree ≤ 16) :
    (∑ i, error x h g i) =
      (derivative (oddPoly h)).eval 0 - (derivative (oddPoly g)).eval 0 := by
  rw [slope_eq, slope_eq, ← eval_sub]
  exact (interpolate_origin (nodes_mono hm hx) (h - g)
    ((natDegree_sub_le _ _).trans (max_le hh hg))).symm

theorem offset_error {x : Fin 17 → ℝ} (hm : StrictMono x) (hx : ∀ i, 0 < x i)
    {h g : ℝ[X]} (hh : h.natDegree ≤ 16) (hg : g.natDegree ≤ 16) :
    offset x (error x h g) = h - g := by
  have hd : (h - g).natDegree ≤ 16 := (natDegree_sub_le _ _).trans (max_le hh hg)
  have he := Lagrange.eq_interpolate (nodes_mono hm hx).injective.injOn (degree_lt_nodes hd)
  refine Eq.trans ?_ he.symm
  rw [offset, Lagrange.interpolate_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [error, ray, ← mul_assoc, ← C_mul, mul_assoc, mul_inv_cancel₀ (weight_ne_zero hm hx i),
    mul_one]

theorem error_nonneg {x : Fin 17 → ℝ} (hm : StrictMono x) (hx : ∀ i, 0 < x i)
    {h g : ℝ[X]} (hc : ∀ i, (oddPoly h).eval (x i) = target i)
    (hr : ∀ i, (oddPoly g).eval (x i) ∈ Set.Icc (0 : ℝ) 1) (i : Fin 17) :
    0 ≤ error x h g i := by
  have hgi := hr i
  have hhi := hc i
  rw [oddPoly_eval] at hgi hhi
  rw [error, eval_sub, sub_mul, sub_nonneg]
  exact term_le i (hx i)
    (signed_basis_pos (nodes_mono hm hx) (fun j => sq_pos_of_pos (hx j)) i) hgi hhi

theorem abs_error (x : Fin 17 → ℝ) (h g : ℝ[X]) (i : Fin 17) (hx : 0 < x i) :
    |error x h g i| =
      |(oddPoly g).eval (x i) - (oddPoly h).eval (x i)| * (|weight x i| / x i) := by
  rw [abs_sub_comm, oddPoly_eval, oddPoly_eval, ← mul_sub, abs_mul, abs_of_pos hx,
    error, eval_sub, nodes, abs_mul]
  rw [mul_comm (x i), mul_assoc, mul_div_cancel₀ _ hx.ne']

theorem barycentric_sum (u : Fin 17 → ℝ) : ∑ j, barycentric u j = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [barycentric, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]

theorem barycentric_nonneg {u : Fin 17 → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hbudget : ∑ i, u i ≤ 1) (j : Fin 18) : 0 ≤ barycentric u j := by
  cases j using Fin.cases with
  | zero => simpa only [barycentric, Fin.cons_zero] using sub_nonneg.mpr hbudget
  | succ i => simpa only [barycentric, Fin.cons_succ] using hu i

theorem blend_vertices (x : Fin 17 → ℝ) (p : ℝ[X]) (d u : Fin 17 → ℝ) :
    blend (vertices x p d) (barycentric u) = p - offset x (fun i => u i * d i) := by
  rw [blend, Fin.sum_univ_succ]
  simp only [vertices, barycentric, Fin.cons_zero, Fin.cons_succ, mul_sub,
    Finset.sum_sub_distrib, offset, C_mul, mul_assoc]
  rw [← Finset.sum_mul, ← map_sum, map_sub, C_1]
  ring

theorem offset_add (x b r : Fin 17 → ℝ) :
    offset x (fun i => b i + r i) = offset x b + offset x r := by
  simp only [offset, C_add, add_mul, Finset.sum_add_distrib]

/-- A nonnegative coordinate vector of total mass at most one produces
an exact polynomial identity in the translated simplex. -/
theorem translated_coordinates {x : Fin 17 → ℝ} (hm : StrictMono x)
    (hx : ∀ i, 0 < x i) {h g : ℝ[X]} (hh : h.natDegree ≤ 16) (hg : g.natDegree ≤ 16)
    (d r : Fin 17 → ℝ) (hd : ∀ i, 0 < d i)
    (hl : ∀ i, 0 ≤ error x h g i + r i)
    (hb : ∑ i, (error x h g i + r i) / d i ≤ 1) :
    ∃ a : Fin 18 → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = 1 ∧
      blend (vertices x (h + offset x r) d) a = g := by
  let u (i : Fin 17) := (error x h g i + r i) / d i
  have hu (i : Fin 17) : 0 ≤ u i := div_nonneg (hl i) (hd i).le
  have he : (fun i => u i * d i) = (fun i => error x h g i + r i) :=
    funext fun i => div_mul_cancel₀ _ (hd i).ne'
  refine ⟨barycentric u, barycentric_nonneg hu hb, barycentric_sum u, ?_⟩
  rw [blend_vertices, he, offset_add, offset_error hm hx hh hg]
  ring

/-- Vertices used to test a possible slope loss of at most 9/200. -/
def slopeVertices (x : Fin 17 → ℝ) (h : ℝ[X]) : Fin 18 → ℝ[X] :=
  vertices x h (fun _ => 9 / 200)

/-- The closed deficit threshold includes equality. Only the seventeen
sample constraints are imposed. -/
theorem slope_simplex {x : Fin 17 → ℝ} (hm : StrictMono x) (hx : ∀ i, 0 < x i)
    {h g : ℝ[X]} (hh : h.natDegree ≤ 16) (hg : g.natDegree ≤ 16)
    (hc : ∀ i, (oddPoly h).eval (x i) = target i)
    (hr : ∀ i, (oddPoly g).eval (x i) ∈ Set.Icc (0 : ℝ) 1)
    (hsmall : (derivative (oddPoly h)).eval 0 - (derivative (oddPoly g)).eval 0 ≤ 9 / 200) :
    ∃ a : Fin 18 → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = 1 ∧
      blend (slopeVertices x h) a = g := by
  have hd : (0 : ℝ) < 9 / 200 := by norm_num
  have hb : ∑ i, (error x h g i + 0) / (9 / 200) ≤ 1 := by
    simp only [add_zero, ← Finset.sum_div, div_le_one hd, error_sum hm hx hh hg, hsmall]
  have hl (i : Fin 17) : 0 ≤ error x h g i + 0 :=
    by simpa only [add_zero] using error_nonneg hm hx hc hr i
  have he := translated_coordinates hm hx hh hg (fun _ => 9 / 200) (fun _ => 0)
    (fun _ => hd) hl hb
  have hz : offset x (fun _ => 0) = 0 := by simp [offset]
  rwa [hz, add_zero] at he

/-- Outward-rounded bounds for the absolute interpolation weights times 1000. -/
def q : Fin 17 → ℕ :=
  ![24564, 4477, 1753, 932, 584, 405, 302, 237, 195, 165, 144, 130, 119, 111, 106, 103, 52]

/-- Integer edge lengths in hundredths for the uniform error simplex. -/
def lengths : Fin 17 → ℕ :=
  ![1000, 100, 40, 20, 20, 20, 20, 20, 20, 5, 4, 5, 10, 20, 20, 10, 10]

/-- Coefficient of the ith ray in the translation for the uniform error test. -/
def radius (i : Fin 17) : ℝ := (q i : ℝ) / 80000

/-- Step along the ith negative ray from the translated base point. -/
def edge (i : Fin 17) : ℝ := (lengths i : ℝ) / 100

theorem edge_pos (i : Fin 17) : 0 < edge i := by
  have hn : 0 < lengths i := by fin_cases i <;> decide
  exact div_pos (by exact_mod_cast hn) (by norm_num)

theorem mass_exact : (∑ i, 2 * radius i / edge i) = 379159 / 400000 := by
  norm_num [Fin.sum_univ_succ, radius, edge, q, lengths]

/-- Vertices of the translated simplex used for the uniform error bound. -/
def uniformVertices (x : Fin 17 → ℝ) (h : ℝ[X]) : Fin 18 → ℝ[X] :=
  vertices x (h + offset x radius) edge

theorem error_radius {x : Fin 17 → ℝ} (hx : ∀ i, 0 < x i)
    (hw : ∀ i, |weight x i| / x i ≤ (q i : ℝ) / 1000)
    {h g : ℝ[X]} (hclose : ∀ i, |(oddPoly g).eval (x i) - (oddPoly h).eval (x i)| ≤ 1 / 80)
    (i : Fin 17) : |error x h g i| ≤ radius i := by
  rw [abs_error x h g i (hx i)]
  refine (mul_le_mul (hclose i) (hw i) (div_nonneg (abs_nonneg _) (hx i).le)
    (by norm_num : (0 : ℝ) ≤ 1 / 80)).trans ?_
  rw [radius]
  exact le_of_eq (by ring)

/-- The error coordinates of a close competitor can have either sign.
Translating the center makes all the barycentric coordinates nonnegative. -/
theorem uniform_simplex {x : Fin 17 → ℝ} (hm : StrictMono x) (hx : ∀ i, 0 < x i)
    (hw : ∀ i, |weight x i| / x i ≤ (q i : ℝ) / 1000)
    {h g : ℝ[X]} (hh : h.natDegree ≤ 16) (hg : g.natDegree ≤ 16)
    (hclose : ∀ i, |(oddPoly g).eval (x i) - (oddPoly h).eval (x i)| ≤ 1 / 80) :
    ∃ a : Fin 18 → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = 1 ∧
      blend (uniformVertices x h) a = g := by
  have hr (i : Fin 17) := abs_le.mp (error_radius hx hw hclose i)
  refine translated_coordinates hm hx hh hg edge radius edge_pos ?_ ?_
  · intro i
    exact neg_le_iff_add_nonneg.mp (hr i).1
  · have hb : ∑ i, 2 * radius i / edge i ≤ 1 := by rw [mass_exact]; norm_num
    refine le_trans (sum_le_sum fun i _ => ?_) hb
    exact div_le_div_of_nonneg_right
      (by rw [two_mul]; exact add_le_add (hr i).2 le_rfl) (edge_pos i).le

end
end Paper46Simplex

end

end Papers.other_five_squarings
