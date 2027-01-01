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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Centering a quartic by adding a cubic

For a monic quartic B and a cubic R, one can choose a multiple of R
so that B + βR is a quadratic in a single translated square.
-/

namespace Paper46Cubic

open Polynomial

private theorem monic_cubic_root (u v w : ℝ) :
    ∃ t : ℝ, t ^ 3 + u * t ^ 2 + v * t + w = 0 := by
  let r := |u| + |v| + |w| + 1
  have hr : 1 ≤ r := by
    unfold r
    linarith [abs_nonneg u, abs_nonneg v, abs_nonneg w]
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hr₂ : r ≤ r ^ 2 := by nlinarith
  have bound (x : ℝ) (hx : |x| = r) : |u * x ^ 2 + v * x + w| ≤ r ^ 3 := by
    calc
      _ ≤ |u * x ^ 2 + v * x| + |w| := abs_add_le _ _
      _ ≤ |u * x ^ 2| + |v * x| + |w| := add_le_add_left (abs_add_le _ _) _
      _ = |u| * r ^ 2 + |v| * r + |w| := by rw [abs_mul, abs_mul, abs_pow, hx]
      _ ≤ |u| * r ^ 2 + |v| * r ^ 2 + |w| * r ^ 2 := by
        have hv := mul_le_mul_of_nonneg_left hr₂ (abs_nonneg v)
        have hw := mul_le_mul_of_nonneg_left (hr.trans hr₂) (abs_nonneg w)
        linarith only [hv, hw]
      _ = (r - 1) * r ^ 2 := by unfold r; ring
      _ ≤ _ := by linarith only [sq_nonneg r]
  have hl := (abs_le.mp (bound (-r) (by rw [abs_neg, abs_of_nonneg hr₀]))).2
  have hu := (abs_le.mp (bound r (abs_of_nonneg hr₀))).1
  have hc : Continuous (fun t : ℝ => t ^ 3 + u * t ^ 2 + v * t + w) := by fun_prop
  apply intermediate_value_univ (-r) r hc
  constructor <;> linarith only [hl, hu]

/-- Kill both odd coefficients after translating the origin to t. -/
theorem exists_center (a b c e f g : ℝ) (he : e ≠ 0) :
    ∃ t β : ℝ, 4 * t + a + β * e = 0 ∧
      4 * t ^ 3 + 3 * a * t ^ 2 + 2 * b * t + c +
        β * (3 * e * t ^ 2 + 2 * f * t + g) = 0 := by
  obtain ⟨t, ht⟩ := monic_cubic_root (f / e)
    ((2 * a * f + 4 * g - 2 * b * e) / (8 * e)) ((a * g - c * e) / (8 * e))
  refine ⟨t, -(4 * t + a) / e, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ he]
    ring
  · calc
      _ = -8 * (t ^ 3 + f / e * t ^ 2 +
          (2 * a * f + 4 * g - 2 * b * e) / (8 * e) * t +
          (a * g - c * e) / (8 * e)) := by field_simp; ring
      _ = 0 := by rw [ht, mul_zero]

/-- A quartic plus a suitable multiple of a cubic is quadratic in a translated square. -/
theorem center_poly (a b c d e f g h : ℝ) (he : e ≠ 0) :
    ∃ t β j k : ℝ,
      X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d +
        C β * (C e * X ^ 3 + C f * X ^ 2 + C g * X + C h) =
      ((X - C t) ^ 2) ^ 2 + C j * (X - C t) ^ 2 + C k := by
  obtain ⟨t, β, h₃, h₁⟩ := exists_center a b c e f g he
  let j := b + β * f - 6 * t ^ 2
  have hl : c + β * g + 4 * t ^ 3 + 2 * j * t = 0 := by
    unfold j
    linear_combination h₁ - 3 * t ^ 2 * h₃
  refine ⟨t, β, j, d + β * h - t ^ 4 - j * t ^ 2, ?_⟩
  have h₃' := congrArg (C : ℝ →+* ℝ[X]) h₃
  have hl' := congrArg (C : ℝ →+* ℝ[X]) hl
  unfold j at hl' ⊢
  simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero] at h₃' hl' ⊢
  linear_combination X ^ 3 * h₃' + X * hl'


end Paper46Cubic

end

end Papers.other_five_squarings
