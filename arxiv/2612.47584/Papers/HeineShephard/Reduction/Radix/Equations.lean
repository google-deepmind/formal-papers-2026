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

public import Papers.HeineShephard.Reduction.Radix.Images

/-!
# The four finite linear systems of Lemma 6.4

The heights and horizontal displacements are computed successively, followed
by one width system for each digit. Eliminating the cross areas leaves a
linear system with 36 unknowns. Its absolute column sums are at most 1/16.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix
open Finset

variable (U V : Tiles)

/-- Height in (6.10). -/
def height (i : Fin 6) := Virtual.ht (K U V i)

/-- First displacement coordinate. -/
def displacement (i : Fin 6) := moment (K U V i)

/-- Width in (6.10). -/
def breadthAt (a : Digit) (i : Fin 6) := width a (K U V i)

/-- Twice mixed area of two states. -/
def gram (i j : Fin 6) := Virtual.polar (K U V i) (K U V j)

/-- Twice mixed area with a digit image. -/
def cross (a : Digit) (i j : Fin 6) := Virtual.polar (K U V i) (image a (K U V j))

/-- Sum of the four scaled transition matrices. -/
def step (i j : Fin 6) := ∑ a, coeff U V a i j

theorem height_eq (i : Fin 6) :
    height U V i = (q U V i : ℝ) + ∑ j, 4 * step U V i j * height U V j := by
  have he := K_breadth U V i yAxis
  change height U V i = _ + ∑ a, ∑ j, coeff U V a i j * Virtual.ht (image a (K U V j)) at he
  rw [he]
  simp only [yAxis_apply, abs_one, mul_one, image_height]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, step, height]
  ring

/-- The part of the displacement system already determined by heights. -/
def offset (i : Fin 6) := ∑ a, ∑ j, coeff U V a i j * (a.val * height U V j)

theorem displacement_eq (i : Fin 6) :
    displacement U V i = offset U V i + ∑ j, step U V i j * displacement U V j := by
  have he := K_breadth U V i xAxis
  change displacement U V i = _ + ∑ a, ∑ j, coeff U V a i j * moment (image a (K U V j)) at he
  rw [he]
  simp only [xAxis_apply, abs_zero, mul_zero, zero_add, image_moment _ (K_range U V _),
    mul_add, sum_add_distrib, offset, height]
  rw [add_comm, sum_comm (f := fun a j => coeff U V a i j * moment (K U V j))]
  simp only [step, displacement, sum_mul]

/-- Off-diagonal width contributions. -/
def widthOffset (a : Digit) (i : Fin 6) :=
  (q U V i : ℝ) * a.val + ∑ b, ∑ j, coeff U V b i j * outside a b (K U V j)

theorem width_eq (a : Digit) (i : Fin 6) :
    breadthAt U V a i = widthOffset U V a i + ∑ j, coeff U V a i j * breadthAt U V a j := by
  have he := K_breadth U V i (normal a)
  change breadthAt U V a i = _ + ∑ b, ∑ j, coeff U V b i j * width a (image b (K U V j)) at he
  rw [he]
  simp only [normal_apply, mul_zero, zero_sub, mul_one, abs_neg, Nat.abs_cast,
    width_split _ _ (K_range U V _), mul_add, sum_add_distrib, mul_ite, sum_ite_irrel,
    sum_const_zero, sum_ite_eq', mem_univ, ite_true, widthOffset, breadthAt, add_assoc]

/-- Cross-area terms involving the seed or two distinct digits. -/
def crossOffset (a : Digit) (i j : Fin 6) :=
  (q U V i : ℝ) * (displacement U V j + a.val * height U V j) +
    ∑ b, ∑ k, coeff U V b i k * separatedArea b a (K U V k) (K U V j)

theorem cross_eq (a : Digit) (i j : Fin 6) :
    cross U V a i j = crossOffset U V a i j +
      ∑ k, coeff U V a i k * (4 * gram U V k j) := by
  rw [cross, K_polar, seed_polar, image_moment _ (K_range U V _)]
  simp only [polar_split _ _ (K_range U V _) (K_range U V _), mul_add, sum_add_distrib,
    mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true,
    crossOffset, displacement, height, gram, add_assoc]

/-- Ordered pairs, including diagonal entries. -/
abbrev Pair := Fin 6 × Fin 6

/-- Source term after substitution in both arguments. -/
def gramOffset (p : Pair) :=
  (q U V p.1 : ℝ) * displacement U V p.2 +
    ∑ a, ∑ k, coeff U V a p.1 k * crossOffset U V a p.2 k

/-- Matrix of the linear operator G ↦ 4r² ∑ Pₐ G Pₐᵀ. -/
def gramMatrix (p t : Pair) :=
  ∑ a, coeff U V a p.1 t.1 * (coeff U V a p.2 t.2 * 4)

theorem gram_eq (p : Pair) :
    gram U V p.1 p.2 = gramOffset U V p +
      ∑ t, gramMatrix U V p t * gram U V t.1 t.2 := by
  have he (a k) : Virtual.polar (image a (K U V k)) (K U V p.2) = cross U V a p.2 k :=
    Virtual.polar_comm _ _
  rw [gram, K_polar, seed_polar]
  simp only [he, cross_eq, mul_add, sum_add_distrib, ← add_assoc, gramOffset, displacement]
  congr 1
  simp only [gramMatrix, Finset.sum_mul]
  rw [sum_comm (f := fun (t : Pair) a =>
    coeff U V a p.1 t.1 * (coeff U V a p.2 t.2 * 4) * gram U V t.1 t.2)]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have h : gram U V l k = gram U V k l := Virtual.polar_comm _ _
  rw [h]
  ring

theorem coeff_total (j : Fin 6) : ∑ a, ∑ i, |coeff U V a i j| ≤ 1 / 8 := by
  have hr := Rat.cast_nonneg (K := ℝ) |>.mpr (r_pos U V).le
  have he : 4 * (r U V : ℝ) * L U V = 1 / 2 := by
    simpa using congrArg (fun x : ℚ => (x : ℝ)) (contraction U V)
  have he' : (r U V : ℝ) * L U V = 1 / 8 := by linarith
  rw [← he', L, Rat.cast_sum]
  simp only [coeff, abs_mul, abs_of_nonneg hr, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) hr
  simpa [columnNorm] using (Rat.cast_le (K := ℝ)).mpr
    (le_sup' (fun k => ∑ i, |Binary.transition (U a) (V a) i k|) (mem_univ j))

theorem coeff_bound (a : Digit) (j : Fin 6) : ∑ i, |coeff U V a i j| ≤ 1 / 8 :=
  (single_le_sum (f := fun b => ∑ i, |coeff U V b i j|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)).trans (coeff_total U V j)

theorem step_bound (j : Fin 6) : ∑ i, |step U V i j| ≤ 1 / 8 := by
  refine (sum_le_sum fun i _ => abs_sum_le_sum_abs (fun a => coeff U V a i j) univ).trans ?_
  rw [sum_comm]
  exact coeff_total U V j

theorem height_bound (j : Fin 6) : ∑ i, |4 * step U V i j| ≤ 1 / 2 := by
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_sum]
  linarith [step_bound U V j]

theorem gram_bound (t : Pair) : ∑ p, |gramMatrix U V p t| ≤ 1 / 16 := by
  refine (sum_le_sum fun p _ => abs_sum_le_sum_abs (fun a =>
    coeff U V a p.1 t.1 * (coeff U V a p.2 t.2 * 4)) univ).trans ?_
  rw [sum_comm]
  simp only [Fintype.sum_prod_type, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    ← mul_sum, ← sum_mul]
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (coeff_bound U V a t.2) (by norm_num : (0:ℝ) ≤ 4))
      (sum_nonneg fun i _ => abs_nonneg (coeff U V a i t.1))).trans ?_
  rw [← sum_mul]
  linarith [coeff_total U V t.1]

end Papers.HeineShephard.Arithmetic.Radix

end
