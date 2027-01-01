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

public import Papers.HeineShephard.Four.Cuts

/-!
# Counting the jumps of the optimal cut

For two lists of length `n` the slope ratios are indexed by differences
`j - i`. The two copies of a positive offset carry the same multiplicity.
The squared multiplicities give the lower estimate on area.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open Finset

/-- All offsets of a nonempty square array, with zero counted just once. -/
abbrev Offsets (n : ℕ) := Fin n ⊕ Fin (n - 1)

/-- The integer labelling a diagonal. -/
def offset {n : ℕ} : Offsets n → ℤ :=
  Sum.elim (fun i => (i.val : ℤ)) (fun i => -(i.val + 1 : ℤ))

theorem card_offsets {n : ℕ} (hn : 0 < n) :
    Fintype.card (Offsets n) = 2 * n - 1 := by
  simp only [Offsets, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Multiplicity of the corresponding edge of the optimal cut. -/
def weight {n : ℕ} (i : Offsets n) : ℝ := n - |(offset i : ℝ)|

theorem weight_pos {n : ℕ} (i : Offsets n) : 0 < weight i := by
  rcases i with i | i
  · simp [weight, offset, i.isLt]
  · have h : i.val + 1 < n := by omega
    simp only [weight, offset, Sum.elim_inr, Int.cast_neg, Int.cast_add, Int.cast_natCast,
      Int.cast_one, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ i.val + 1 by positivity),
      sub_pos]
    exact_mod_cast h

/-- The diagonal decomposition of the double sum. -/
theorem sum_diagonals (n : ℕ) (f : ℤ → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, f ((j.val : ℤ) - i.val) =
      (n : ℝ) * f 0 + ∑ i ∈ range n, (n - (i + 1 : ℝ)) *
        (f (i + 1) + f (-(i + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n := n), Fin.val_zero, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, Nat.cast_zero, sub_zero, zero_sub, add_sub_add_right_eq_sub]
    rw [sum_add_distrib, ih, sum_range_succ]
    have h (i : ℕ) : ((n : ℝ) - i) * (f (i + 1) + f (-(i + 1))) =
        (n - (i + 1 : ℝ)) * (f (i + 1) + f (-(i + 1))) + f (i + 1) + f (-(i + 1)) := by
      ring
    simp only [sub_self, zero_mul, add_zero, h, sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) n,
      Fin.sum_univ_eq_sum_range (fun i => f (-(i + 1))) n]
    ring

private theorem offset_sum_aux (n : ℕ) (f : ℤ → ℝ) :
    ∑ i : Offsets n, weight i * f (offset i) =
      (n : ℝ) * f 0 + ∑ i ∈ range n, (n - (i + 1 : ℝ)) *
        (f (i + 1) + f (-(i + 1))) := by
  cases n with
  | zero => simp [Offsets]
  | succ n =>
    rw [Fintype.sum_sum_type, Fin.sum_univ_succ, sum_range_succ]
    have hab (m : ℕ) : |(m : ℝ) + 1| = (m : ℝ) + 1 := abs_of_nonneg (by positivity)
    simp only [weight, offset, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_succ,
      Nat.cast_zero, Nat.cast_add, Nat.cast_one, Int.cast_zero, Int.cast_natCast,
      Int.cast_neg, Int.cast_add, Int.cast_one, abs_zero, abs_neg, hab, sub_zero, sub_self,
      zero_mul, add_zero, mul_add, sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun i => ((n : ℝ) + 1 - (i + 1 : ℝ)) * f (i + 1)) n]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((n : ℝ) + 1 - (i + 1 : ℝ)) * f (-(i + 1))) n]
    rw [add_assoc]
    rfl

theorem sum_offsets (n : ℕ) (f : ℤ → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, f ((j.val : ℤ) - i.val) =
      ∑ i : Offsets n, weight i * f (offset i) := by
  rw [sum_diagonals, offset_sum_aux]

private theorem squares (n : ℕ) :
    ∑ i ∈ range n, ((n : ℝ) - (i + 1 : ℝ)) ^ 2 =
      (n : ℝ) * (n - 1 : ℝ) * (2 * n - 1 : ℝ) / 6 := by
  calc
    _ = ∑ i ∈ range n, (i : ℝ)^2 := by
      rw [← sum_range_reflect (fun i => (i : ℝ)^2) n]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [Nat.cast_sub (show i ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega),
        Nat.cast_one]
      ring
    _ = _ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
        ring

/-- This is the diagonal contribution, after merging parallel edges. -/
theorem sum_weight_sq (n : ℕ) :
    ∑ i : Offsets n, weight i ^ 2 = (2 * (n : ℝ) ^ 3 + n) / 3 := by
  have he := offset_sum_aux n (fun k => (n : ℝ) - |(k : ℝ)|)
  change ∑ i : Offsets n, weight i * weight i = _ at he
  simp only [Int.cast_zero, abs_zero, sub_zero, Int.cast_neg, Int.cast_add,
    Int.cast_natCast, Int.cast_one, abs_neg] at he
  have h (m : ℕ) : |(m : ℝ) + 1| = (m : ℝ) + 1 := abs_of_nonneg (by positivity)
  have he' (x : ℝ) : x * (x + x) = 2 * x^2 := by ring
  simp only [h, he', ← mul_sum, squares, ← sq] at he
  rw [he]
  ring

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
