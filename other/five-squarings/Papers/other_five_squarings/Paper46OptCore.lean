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

public import Papers.other_five_squarings.Paper46Origins
public import Mathlib.Algebra.BigOperators.Fin

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Normalizing the optimizer's leading coefficients

Each of the eight zero contacts supplies a repeated root. We use both
copies, scaled by the same positive integer D, and bound the normalizing
denominator by products taken at the opposite ends of the root intervals.
No division of interval endpoints is required.
-/

namespace Paper46OptCore

open Polynomial Finset Paper46Bridge Paper46Scalar Paper46Factor Paper46Bounds

/-- Reduce a factor index modulo eight so that each root occurs twice. -/
def twice (j : Fin 16) : Fin 8 := Fin.ofNat 8 j.val

/-- Lower endpoint of the indexed root interval, with each root listed twice. -/
def lo (j : Fin 16) : ℤ := (rootBox (twice j)).lo
/-- Upper endpoint of the indexed root interval, with each root listed twice. -/
def hi (j : Fin 16) : ℤ := (rootBox (twice j)).hi

theorem lo_nonneg (i : Fin 16) : 0 ≤ lo i := by
  fin_cases i <;> decide +kernel

theorem hi_lt (i : Fin 16) : hi i < D := by
  fin_cases i <;> decide +kernel

/-- Product of the first n integer entries, starting at index zero. -/
def accumulate (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => accumulate g n * g n

private theorem accumulate_eq (g : ℕ → ℤ) (n : ℕ) :
    accumulate g n = ∏ j : Fin n, g j.val := by
  induction n with
  | zero => rw [accumulate, Fin.prod_univ_zero]
  | succ n ih =>
    rw [accumulate, ih]
    exact (Fin.prod_univ_castSucc (fun j : Fin (n + 1) => g j.val)).symm

/-- An executable integer product of the sixteen scaled distances from one. -/
def denominator (u : Fin 16 → ℤ) : ℤ :=
  accumulate (fun j => D - u (Fin.ofNat 16 j)) 16

private theorem denominator_eq (u : Fin 16 → ℤ) :
    (denominator u : ℝ) = ∏ i : Fin 16, ((D : ℝ) - u i) := by
  rw [denominator, accumulate_eq, Int.cast_prod]
  simp only [Fin.ofNat_val_eq_self, Int.cast_sub]

private theorem leftIndex (j : Fin 8) : twice (Fin.castAdd 8 j) = j := by
  fin_cases j <;> rfl

private theorem rightIndex (j : Fin 8) : twice (Fin.natAdd 8 j) = j := by
  fin_cases j <;> rfl

theorem octic_twice (z : Fin 33 → ℝ) :
    (∏ i : Fin 16, (X - C (root z (twice i)))) = (octic z) ^ 2 := by
  rw [Fin.prod_univ_add (a := 8) (b := 8) (fun i => X - C (root z (twice i))), pow_two, octic]
  simp only [leftIndex, rightIndex]

theorem root_intervals {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100)) (i : Fin 16) :
    (lo i : ℝ) ≤ (D : ℝ) * root z (twice i) ∧ (D : ℝ) * root z (twice i) ≤ hi i :=
  rootBox_mem z hz (twice i)

/-- The scaled value at one is positive throughout the entire cube. -/
theorem normalization {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100)) :
    let v := (D : ℝ) ^ 16 * ((octic z).eval 1) ^ 2
    0 < v ∧ (denominator hi : ℝ) ≤ v ∧ v ≤ (denominator lo : ℝ) := by
  dsimp only
  have hpos (i : Fin 16) : 0 < (D : ℝ) - hi i :=
    sub_pos.mpr (by exact_mod_cast hi_lt i)
  have hlo (i : Fin 16) : (D : ℝ) - hi i ≤ D - (D : ℝ) * root z (twice i) :=
    sub_le_sub_left (root_intervals hz i).2 _
  have hhi (i : Fin 16) : (D : ℝ) - D * root z (twice i) ≤ (D : ℝ) - lo i :=
    sub_le_sub_left (root_intervals hz i).1 _
  have he : (D : ℝ) ^ 16 * ((octic z).eval 1) ^ 2 =
      ∏ i : Fin 16, ((D : ℝ) - D * root z (twice i)) := by
    rw [← eval_pow, ← octic_twice, eval_prod]
    have hD : (D : ℝ) ^ 16 = ∏ _i : Fin 16, (D : ℝ) := by
      rw [prod_const, card_univ, Fintype.card_fin]
    rw [hD, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [eval_sub, eval_X, eval_C, mul_sub, mul_one]
  rw [he, denominator_eq, denominator_eq]
  exact ⟨prod_pos fun i _ => (hpos i).trans_le (hlo i),
    prod_le_prod₀ (fun i _ => (hpos i).le) (fun i _ => hlo i),
    prod_le_prod₀ (fun i _ => (hpos i).le.trans (hlo i)) (fun i _ => hhi i)⟩

/-- Recover a normalized coordinate from integer cross multiplications.
Here c is the normalizer, v its scaled reciprocal and w the numerator scale. -/
theorem rescale {a b d e l u v w c s t x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hv : 0 < v) (hw : 0 < w) (hc : c * v = t)
    (hd : d ≤ v) (he : v ≤ e)
    (hl : l ≤ w * x) (hu : w * x ≤ u)
    (ha' : a * (e * w) ≤ s * (t * l))
    (hb' : s * (t * u) ≤ b * (d * w)) :
    a ≤ s * (c * x) ∧ s * (c * x) ≤ b := by
  have h : s * (t * (w * x)) = s * (c * x) * (v * w) := by rw [← hc]; ring
  have hp := mul_pos hv hw
  constructor
  · apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ a * (e * w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hw.le) ha
      _ ≤ s * (t * l) := ha'
      _ ≤ s * (t * (w * x)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl ht) hs
      _ = _ := h
  · apply le_of_mul_le_mul_right _ hp
    calc
      _ = s * (t * (w * x)) := h.symm
      _ ≤ s * (t * u) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu ht) hs
      _ ≤ b * (d * w) := hb'
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hw.le) hb

end Paper46OptCore

end

end Papers.other_five_squarings
