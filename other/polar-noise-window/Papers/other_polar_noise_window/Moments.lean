/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, A Sharp Noise Window for Polar Filtering (28 December 2026).
https://hexagonmath.org/2612.10473
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Adapted from the author's Apache-2.0 Lean companion at revision
f06f1b53e7cf86419853ef92a98382425479cbe9 in https://github.com/SamPetkov/polar-noise-window.
Changes include module boundaries, imports, namespaces, visibility and documentation.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Cubic moment inequality and equality case

Sections 3 and 4 use positive weights for which the means of a positive coordinate and
its reciprocal agree. The two cubic excesses are `U` and `V`. The tangent remainder
bounds their product, and the equality condition forces reciprocal levels.
-/

namespace Papers.other_polar_noise_window

@[expose] public section

namespace SpectralTight

/-- Weighted third-moment excess `U = ∑ i, w i * (x i) ^ 3 - c ^ 3`. -/
noncomputable def U {T : ℕ} (x w : Fin T → ℝ) (c : ℝ) : ℝ :=
  (∑ i, w i * (x i) ^ 3) - c ^ 3

/-- Reciprocal weighted third-moment excess `V = ∑ i, w i * (1 / x i) ^ 3 - c ^ 3`. -/
noncomputable def V {T : ℕ} (x w : Fin T → ℝ) (c : ℝ) : ℝ :=
  (∑ i, w i * (1 / x i) ^ 3) - c ^ 3

private lemma eq_zero_of_sum_eq_zero {T : ℕ} {f : Fin T → ℝ}
    (hnonneg : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = 0) (i : Fin T) : f i = 0 := by
  have hle : ∑ j : Fin T, (if j = i then f j else 0) ≤ ∑ j : Fin T, f j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact hnonneg j
  have hite : (∑ j : Fin T, (if j = i then f j else 0)) = f i := by simp
  rw [hite, hsum] at hle
  linarith [hnonneg i]

private lemma add_cube_sub_three_mul {a b : ℝ} (h : a * b = 1) :
    (a + b) ^ 3 - 3 * (a + b) = a ^ 3 + b ^ 3 := by
  calc (a + b) ^ 3 - 3 * (a + b)
      = a ^ 3 + b ^ 3 + 3 * (a + b) * (a * b - 1) := by ring
    _ = a ^ 3 + b ^ 3 := by rw [h]; ring

private lemma scale_master_expr {u v m r : ℝ} (hr : r ≠ 0) :
    u * r ^ 3 * (r ^ 3 * u + (1 / r) ^ 3 * v - (r + 1 / r) * m) =
      u ^ 2 * r ^ 6 - u * m * r ^ 4 - u * m * r ^ 2 + u * v := by
  have hr1 : r * (1 / r) = 1 := by rw [one_div, mul_inv_cancel₀ hr]
  calc u * r ^ 3 * (r ^ 3 * u + (1 / r) ^ 3 * v - (r + 1 / r) * m)
      = u ^ 2 * r ^ 6 + u * v * (r * (1 / r)) ^ 3 -
          u * m * r ^ 4 - u * m * r ^ 2 * (r * (1 / r)) := by ring
    _ = u ^ 2 * r ^ 6 - u * m * r ^ 4 - u * m * r ^ 2 + u * v := by rw [hr1]; ring

private lemma cube_of_add_inv_eq {a c : ℝ} (ha : a ≠ 0) (h : a + 1 / a = 2 * c) :
    a ^ 3 = (4 * c ^ 2 - 1) * a - 2 * c := by
  have ha1 : a * (1 / a) = 1 := by rw [one_div, mul_inv_cancel₀ ha]
  have hquad : a ^ 2 - 2 * c * a + 1 = 0 := by
    calc a ^ 2 - 2 * c * a + 1
        = a * (a + 1 / a - 2 * c) + (1 - a * (1 / a)) := by ring
      _ = a * (2 * c - 2 * c) + (1 - 1) := by rw [h, ha1]
      _ = 0 := by ring
  calc a ^ 3
      = (4 * c ^ 2 - 1) * a - 2 * c + (a + 2 * c) * (a ^ 2 - 2 * c * a + 1) := by ring
    _ = (4 * c ^ 2 - 1) * a - 2 * c := by rw [hquad]; ring

private lemma div_eq_iff_of_ne_zero {a b d : ℝ} (hb : b ≠ 0) : a / b = d ↔ a = d * b := by
  constructor
  · intro h
    calc a = a * (b⁻¹ * b) := by rw [mul_comm b⁻¹, mul_inv_cancel₀ hb, mul_one]
      _ = (a / b) * b := by rw [div_eq_mul_inv, mul_assoc]
      _ = d * b := by rw [h]
  · intro h
    rw [h, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hb, mul_one]

/-- Explicit cubic-remainder identity for `U` around the weighted mean `c`. -/
theorem U_eq_cubic_remainder (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hw_sum : ∑ i, w i = 1) (hwx : ∑ i, w i * x i = c) :
    U x w c = ∑ i, w i * (x i - c) ^ 2 * (x i + 2 * c) := by
  have hsum_lin : ∑ i, (-3 * c ^ 2) * (w i * x i) = -3 * c ^ 3 := by
    rw [← Finset.mul_sum, hwx]; ring
  have hsum_const : ∑ i, (2 * c ^ 3) * w i = 2 * c ^ 3 := by
    rw [← Finset.mul_sum, hw_sum, mul_one]
  symm
  calc ∑ i, w i * (x i - c) ^ 2 * (x i + 2 * c)
      = ∑ i, (w i * (x i) ^ 3 + ((-3 * c ^ 2) * (w i * x i) + (2 * c ^ 3) * w i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ = (∑ i, w i * (x i) ^ 3) +
          ((∑ i, (-3 * c ^ 2) * (w i * x i)) + ∑ i, (2 * c ^ 3) * w i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ i, w i * (x i) ^ 3) + (-3 * c ^ 3 + 2 * c ^ 3) := by
          rw [hsum_lin, hsum_const]
    _ = U x w c := by dsimp [U]; ring

/-- Explicit cubic-remainder identity for `V` around the weighted mean `c`. -/
theorem V_eq_cubic_remainder (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hw_sum : ∑ i, w i = 1) (hwinv : ∑ i, w i / x i = c) :
    V x w c = ∑ i, w i * (1 / x i - c) ^ 2 * (1 / x i + 2 * c) := by
  have hwy : ∑ i, w i * (1 / x i) = c := by
    calc ∑ i, w i * (1 / x i)
        = ∑ i, w i / x i := Finset.sum_congr rfl fun i _ => by rw [one_div, div_eq_mul_inv]
      _ = c := hwinv
  exact U_eq_cubic_remainder T (fun i => 1 / x i) w c hw_sum hwy

/-- Strict positivity of the cubic excess from the tangent remainder. -/
theorem U_pos (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c) (hc : 1 < c) :
    0 < U x w c := by
  have hc_pos : 0 < c := by linarith
  have hU_eq := U_eq_cubic_remainder T x w c hw_sum hwx
  have hterm_nonneg : ∀ i, 0 ≤ w i * (x i - c) ^ 2 * (x i + 2 * c) := fun i =>
    mul_nonneg (mul_nonneg (le_of_lt (hw i)) (sq_nonneg _)) (by linarith [hx i])
  have hU_nonneg : 0 ≤ U x w c := by
    rw [hU_eq]
    exact Finset.sum_nonneg fun i _ => hterm_nonneg i
  refine lt_of_le_of_ne hU_nonneg ?_
  intro hU_zero
  have hsum_zero : ∑ i, w i * (x i - c) ^ 2 * (x i + 2 * c) = 0 := by
    rw [← hU_eq, ← hU_zero]
  have hxc : ∀ i, x i = c := by
    intro i
    have hti := eq_zero_of_sum_eq_zero hterm_nonneg hsum_zero i
    have hpos2 : 0 < x i + 2 * c := by linarith [hx i]
    have hsq : (x i - c) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hti with h1 | h2
      · rcases mul_eq_zero.mp h1 with hw0 | hsq0
        · exact absurd hw0 (ne_of_gt (hw i))
        · exact hsq0
      · exact absurd h2 (ne_of_gt hpos2)
    rw [sq] at hsq
    rcases mul_eq_zero.mp hsq with h | h <;> linarith
  have hinv_eq : ∑ i, w i / x i = 1 / c := by
    calc ∑ i, w i / x i
        = ∑ i, (1 / c) * w i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hxc i, div_eq_mul_inv, one_div, mul_comm]
      _ = (1 / c) * ∑ i, w i := by rw [← Finset.mul_sum]
      _ = 1 / c := by rw [hw_sum, mul_one]
  have hc_eq : c = 1 / c := hwinv.symm.trans hinv_eq
  have hc_sq : c * c = 1 := by
    calc c * c = c * (1 / c) := congrArg (c * ·) hc_eq
      _ = 1 := by rw [one_div, mul_inv_cancel₀ (ne_of_gt hc_pos)]
  nlinarith

/-- Strict positivity `V > 0`, derived symmetrically from `U_pos`. -/
theorem V_pos (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c) (hc : 1 < c) :
    0 < V x w c := by
  have hy : ∀ i, 0 < 1 / x i := fun i => div_pos zero_lt_one (hx i)
  have hwy : ∑ i, w i * (1 / x i) = c := by
    calc ∑ i, w i * (1 / x i)
        = ∑ i, w i / x i := Finset.sum_congr rfl fun i _ => by rw [one_div, div_eq_mul_inv]
      _ = c := hwinv
  have hwyinv : ∑ i, w i / (1 / x i) = c := by
    calc ∑ i, w i / (1 / x i)
        = ∑ i, w i * x i := Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, one_div, inv_inv]
      _ = c := hwx
  exact U_pos T (fun i => 1 / x i) w c hy hw hw_sum hwy hwyinv hc

/-- Exact cubic-tangent remainder identity for every scaling parameter `r > 0`. -/
theorem master_cubic_identity (T : ℕ) (x w : Fin T → ℝ) (c r : ℝ)
    (hx : ∀ i, 0 < x i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c) (hr : 0 < r) :
    r ^ 3 * U x w c + (1 / r) ^ 3 * V x w c - 3 * (r + 1 / r) * c * (c ^ 2 - 1) =
      ∑ i, w i * (r * x i + (1 / r) * (1 / x i) - (r + 1 / r) * c) ^ 2 *
        (r * x i + (1 / r) * (1 / x i) + 2 * ((r + 1 / r) * c)) := by
  let z : Fin T → ℝ := fun i => r * x i + (1 / r) * (1 / x i)
  let zbar : ℝ := (r + 1 / r) * c
  have hwinv' : ∑ i, w i * (1 / x i) = c := by
    calc ∑ i, w i * (1 / x i)
        = ∑ i, w i / x i := Finset.sum_congr rfl fun i _ => by rw [one_div, div_eq_mul_inv]
      _ = c := hwinv
  have hr1 : r * (1 / r) = 1 := by rw [one_div, mul_inv_cancel₀ (ne_of_gt hr)]
  have hr_cube : (r + 1 / r) ^ 3 - 3 * (r + 1 / r) = r ^ 3 + (1 / r) ^ 3 :=
    add_cube_sub_three_mul hr1
  have hzbar : ∑ i, w i * z i = zbar := by
    have h1 : ∑ i, r * (w i * x i) = r * c := by rw [← Finset.mul_sum, hwx]
    have h2 : ∑ i, (1 / r) * (w i * (1 / x i)) = (1 / r) * c := by rw [← Finset.mul_sum, hwinv']
    calc ∑ i, w i * z i
        = ∑ i, (r * (w i * x i) + (1 / r) * (w i * (1 / x i))) := by
            refine Finset.sum_congr rfl fun i _ => ?_; dsimp [z]; ring
      _ = (∑ i, r * (w i * x i)) + ∑ i, (1 / r) * (w i * (1 / x i)) :=
            Finset.sum_add_distrib
      _ = r * c + (1 / r) * c := by rw [h1, h2]
      _ = zbar := by dsimp [zbar]; ring
  have hsum_z3 : ∑ i, w i * (z i ^ 3 - 3 * z i) =
      r ^ 3 * (U x w c + c ^ 3) + (1 / r) ^ 3 * (V x w c + c ^ 3) := by
    have h1 : ∑ i, r ^ 3 * (w i * (x i) ^ 3) = r ^ 3 * (U x w c + c ^ 3) := by
      rw [← Finset.mul_sum]; dsimp [U]; ring
    have h2 : ∑ i, (1 / r) ^ 3 * (w i * (1 / x i) ^ 3) = (1 / r) ^ 3 * (V x w c + c ^ 3) := by
      rw [← Finset.mul_sum]; dsimp [V]; ring
    calc ∑ i, w i * (z i ^ 3 - 3 * z i)
        = ∑ i, (r ^ 3 * (w i * (x i) ^ 3) + (1 / r) ^ 3 * (w i * (1 / x i) ^ 3)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hxi1 : x i * (1 / x i) = 1 := by
              rw [one_div, mul_inv_cancel₀ (ne_of_gt (hx i))]
            have hprod : (r * x i) * ((1 / r) * (1 / x i)) = 1 := by
              calc (r * x i) * ((1 / r) * (1 / x i))
                  = (r * (1 / r)) * (x i * (1 / x i)) := by ring
                _ = 1 * 1 := by rw [hr1, hxi1]
                _ = 1 := one_mul 1
            have hcube : z i ^ 3 - 3 * z i =
                (r * x i) ^ 3 + ((1 / r) * (1 / x i)) ^ 3 :=
              add_cube_sub_three_mul hprod
            rw [hcube]; ring
      _ = (∑ i, r ^ 3 * (w i * (x i) ^ 3)) + ∑ i, (1 / r) ^ 3 * (w i * (1 / x i) ^ 3) :=
            Finset.sum_add_distrib
      _ = r ^ 3 * (U x w c + c ^ 3) + (1 / r) ^ 3 * (V x w c + c ^ 3) := by rw [h1, h2]
  have hsum_lin : ∑ i, (3 - 3 * zbar ^ 2) * (w i * z i) = (3 - 3 * zbar ^ 2) * zbar := by
    rw [← Finset.mul_sum, hzbar]
  have hsum_const : ∑ i, (2 * zbar ^ 3) * w i = 2 * zbar ^ 3 := by
    rw [← Finset.mul_sum, hw_sum, mul_one]
  symm
  change ∑ i, w i * (z i - zbar) ^ 2 * (z i + 2 * zbar) = _
  calc ∑ i, w i * (z i - zbar) ^ 2 * (z i + 2 * zbar)
      = ∑ i, (w i * (z i ^ 3 - 3 * z i) +
          ((3 - 3 * zbar ^ 2) * (w i * z i) + (2 * zbar ^ 3) * w i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ = (∑ i, w i * (z i ^ 3 - 3 * z i)) +
          ((∑ i, (3 - 3 * zbar ^ 2) * (w i * z i)) + ∑ i, (2 * zbar ^ 3) * w i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = r ^ 3 * (U x w c + c ^ 3) + (1 / r) ^ 3 * (V x w c + c ^ 3) +
          ((3 - 3 * zbar ^ 2) * zbar + 2 * zbar ^ 3) := by
          rw [hsum_z3, hsum_lin, hsum_const]
    _ = r ^ 3 * U x w c + (1 / r) ^ 3 * V x w c +
          ((r ^ 3 + (1 / r) ^ 3) - (r + 1 / r) ^ 3) * c ^ 3 + 3 * (r + 1 / r) * c := by
          dsimp [zbar]; ring
    _ = r ^ 3 * U x w c + (1 / r) ^ 3 * V x w c - 3 * (r + 1 / r) * c * (c ^ 2 - 1) := by
          rw [← hr_cube]; ring

/-- Nonnegativity of the scaled cubic-tangent excess for every `r > 0`. -/
theorem master_cubic_nonneg (T : ℕ) (x w : Fin T → ℝ) (c r : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c)
    (hc : 1 < c) (hr : 0 < r) :
    0 ≤ r ^ 3 * U x w c + (1 / r) ^ 3 * V x w c - 3 * (r + 1 / r) * c * (c ^ 2 - 1) := by
  rw [master_cubic_identity T x w c r hx hw_sum hwx hwinv hr]
  refine Finset.sum_nonneg fun i _ => ?_
  have hz_pos : 0 < r * x i + (1 / r) * (1 / x i) :=
    add_pos (mul_pos hr (hx i)) (mul_pos (div_pos zero_lt_one hr) (div_pos zero_lt_one (hx i)))
  have hzbar_pos : 0 < (r + 1 / r) * c :=
    mul_pos (add_pos hr (div_pos zero_lt_one hr)) (by linarith)
  exact mul_nonneg (mul_nonneg (le_of_lt (hw i)) (sq_nonneg _)) (by linarith)

/-- Universal non-strict lower bound `(3 * c * (c ^ 2 - 1)) ^ 2 ≤ U * V`. -/
theorem uv_lower_bound (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c) (hc : 1 < c) :
    (3 * c * (c ^ 2 - 1)) ^ 2 ≤ U x w c * V x w c := by
  let M : ℝ := 3 * c * (c ^ 2 - 1)
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have hM_pos : 0 < M := mul_pos (by linarith) hc2
  have hU_pos : 0 < U x w c := U_pos T x w c hx hw hw_sum hwx hwinv hc
  let r : ℝ := Real.sqrt (M / U x w c)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hM_pos hU_pos)
  have hr_sq : r ^ 2 = M / U x w c := Real.sq_sqrt (le_of_lt (div_pos hM_pos hU_pos))
  have hUr2 : U x w c * r ^ 2 = M := by
    rw [hr_sq, div_eq_mul_inv, mul_comm M, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hU_pos), one_mul]
  have hmaster := master_cubic_nonneg T x w c r hx hw hw_sum hwx hwinv hc hr_pos
  have hrew : 3 * (r + 1 / r) * c * (c ^ 2 - 1) = (r + 1 / r) * M := by dsimp [M]; ring
  rw [hrew] at hmaster
  have hprod_nonneg :
      0 ≤ U x w c * r ^ 3 * (r ^ 3 * U x w c + (1 / r) ^ 3 * V x w c - (r + 1 / r) * M) :=
    mul_nonneg (le_of_lt (mul_pos hU_pos (pow_pos hr_pos 3))) hmaster
  have hval :
      U x w c * r ^ 3 * (r ^ 3 * U x w c + (1 / r) ^ 3 * V x w c - (r + 1 / r) * M) =
        U x w c * V x w c - M ^ 2 := by
    rw [scale_master_expr (ne_of_gt hr_pos)]
    calc U x w c ^ 2 * r ^ 6 - U x w c * M * r ^ 4 - U x w c * M * r ^ 2 + U x w c * V x w c
        = (U x w c * r ^ 2 - M) * (U x w c * r ^ 4) -
            (U x w c * r ^ 2) * M + U x w c * V x w c := by ring
      _ = (M - M) * (U x w c * r ^ 4) - M * M + U x w c * V x w c := by rw [hUr2]
      _ = U x w c * V x w c - M ^ 2 := by ring
  rw [hval] at hprod_nonneg
  change M ^ 2 ≤ U x w c * V x w c
  linarith

/-- Under equality `U * V = (3 * c * (c ^ 2 - 1)) ^ 2`, both factors equal `3 * c * (c ^ 2 - 1)`. -/
theorem U_eq_and_V_eq_of_uv_eq (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c) (hc : 1 < c)
    (heq : U x w c * V x w c = (3 * c * (c ^ 2 - 1)) ^ 2) :
    U x w c = 3 * c * (c ^ 2 - 1) ∧ V x w c = 3 * c * (c ^ 2 - 1) := by
  let M : ℝ := 3 * c * (c ^ 2 - 1)
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have hM_pos : 0 < M := mul_pos (by linarith) hc2
  have hU_pos : 0 < U x w c := U_pos T x w c hx hw hw_sum hwx hwinv hc
  let t : ℝ := Real.sqrt (M / U x w c)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hM_pos hU_pos)
  have ht_sq : t ^ 2 = M / U x w c := Real.sq_sqrt (le_of_lt (div_pos hM_pos hU_pos))
  have hM_eq : M = U x w c * t ^ 2 := by
    rw [ht_sq, div_eq_mul_inv, mul_comm M, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hU_pos), one_mul]
  let s : ℝ := (t ^ 2 + t) / 2
  have hs_pos : 0 < s := by
    have ht2 : 0 < t ^ 2 := pow_pos ht_pos 2
    dsimp [s]; linarith
  have hs2 : 2 * s = t ^ 2 + t := by
    dsimp [s]
    rw [div_eq_mul_inv, mul_comm (t ^ 2 + t), ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  let r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_sq : r ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
  have hmaster := master_cubic_nonneg T x w c r hx hw hw_sum hwx hwinv hc hr_pos
  have hrew : 3 * (r + 1 / r) * c * (c ^ 2 - 1) = (r + 1 / r) * M := by dsimp [M]; ring
  rw [hrew] at hmaster
  have hprod_nonneg :
      0 ≤ 8 * (U x w c * r ^ 3 * (r ^ 3 * U x w c + (1 / r) ^ 3 * V x w c - (r + 1 / r) * M)) :=
    mul_nonneg (by linarith) (mul_nonneg (le_of_lt (mul_pos hU_pos (pow_pos hr_pos 3))) hmaster)
  have heqM : U x w c * V x w c = M ^ 2 := heq
  have hval :
      8 * (U x w c * r ^ 3 * (r ^ 3 * U x w c + (1 / r) ^ 3 * V x w c - (r + 1 / r) * M)) =
        -(U x w c ^ 2 * t ^ 3 * (1 - t) ^ 2 * (t + 3)) := by
    rw [scale_master_expr (ne_of_gt hr_pos)]
    calc 8 * (U x w c ^ 2 * r ^ 6 - U x w c * M * r ^ 4 -
            U x w c * M * r ^ 2 + U x w c * V x w c)
        = 8 * (U x w c ^ 2 * (r ^ 2) ^ 3 - U x w c * M * (r ^ 2) ^ 2 -
            U x w c * M * (r ^ 2) + M ^ 2) := by rw [heqM]; ring
      _ = 8 * (U x w c ^ 2 * s ^ 3 - U x w c * (U x w c * t ^ 2) * s ^ 2 -
            U x w c * (U x w c * t ^ 2) * s + (U x w c * t ^ 2) ^ 2) := by rw [hr_sq, hM_eq]
      _ = U x w c ^ 2 * (2 * s) ^ 3 - 2 * U x w c ^ 2 * t ^ 2 * (2 * s) ^ 2 -
            4 * U x w c ^ 2 * t ^ 2 * (2 * s) + 8 * U x w c ^ 2 * t ^ 4 := by ring
      _ = U x w c ^ 2 * (t ^ 2 + t) ^ 3 - 2 * U x w c ^ 2 * t ^ 2 * (t ^ 2 + t) ^ 2 -
            4 * U x w c ^ 2 * t ^ 2 * (t ^ 2 + t) + 8 * U x w c ^ 2 * t ^ 4 := by rw [hs2]
      _ = -(U x w c ^ 2 * t ^ 3 * (1 - t) ^ 2 * (t + 3)) := by ring
  rw [hval] at hprod_nonneg
  have hneg_le : U x w c ^ 2 * t ^ 3 * (1 - t) ^ 2 * (t + 3) ≤ 0 := by linarith
  have hfac_pos : 0 < U x w c ^ 2 * t ^ 3 * (t + 3) :=
    mul_pos (mul_pos (pow_pos hU_pos 2) (pow_pos ht_pos 3)) (by linarith)
  have h1mt_sq_nonpos : (1 - t) ^ 2 ≤ 0 := by
    by_contra hle
    have hgt : 0 < (1 - t) ^ 2 := not_le.mp hle
    have hpos : 0 < U x w c ^ 2 * t ^ 3 * (1 - t) ^ 2 * (t + 3) := by
      have hrearr : U x w c ^ 2 * t ^ 3 * (1 - t) ^ 2 * (t + 3) =
          (U x w c ^ 2 * t ^ 3 * (t + 3)) * (1 - t) ^ 2 := by ring
      rw [hrearr]
      exact mul_pos hfac_pos hgt
    linarith
  have h1mt_sq : (1 - t) ^ 2 = 0 := le_antisymm h1mt_sq_nonpos (sq_nonneg _)
  have ht_eq_one : t = 1 := by
    rw [sq] at h1mt_sq
    rcases mul_eq_zero.mp h1mt_sq with h | h <;> linarith
  have hU_eq : U x w c = M := by
    calc U x w c = U x w c * 1 ^ 2 := by ring
      _ = U x w c * t ^ 2 := by rw [ht_eq_one]
      _ = M := hM_eq.symm
  have hV_eq : V x w c = M := by
    have hMV : M * (V x w c - M) = 0 := by
      calc M * (V x w c - M) = U x w c * V x w c - M ^ 2 := by rw [hU_eq]; ring
        _ = 0 := by rw [heqM]; ring
    rcases mul_eq_zero.mp hMV with hM0 | hdiff
    · exact absurd hM0 (ne_of_gt hM_pos)
    · linarith
  exact ⟨hU_eq, hV_eq⟩

/-- Under `∀ i, x i + 1 / x i = 2 * c`, the excess `U` evaluates to `3 * c * (c ^ 2 - 1)`. -/
theorem U_eq_of_add_inv_eq (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw_sum : ∑ i, w i = 1) (hwx : ∑ i, w i * x i = c)
    (hsum_eq : ∀ i, x i + 1 / x i = 2 * c) :
    U x w c = 3 * c * (c ^ 2 - 1) := by
  have hsum_x3 : ∑ i, w i * (x i) ^ 3 = 4 * c ^ 3 - 3 * c := by
    have h1 : ∑ i, (4 * c ^ 2 - 1) * (w i * x i) = (4 * c ^ 2 - 1) * c := by
      rw [← Finset.mul_sum, hwx]
    have h2 : ∑ i, (2 * c) * w i = 2 * c := by
      rw [← Finset.mul_sum, hw_sum, mul_one]
    calc ∑ i, w i * (x i) ^ 3
        = ∑ i, ((4 * c ^ 2 - 1) * (w i * x i) - (2 * c) * w i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [cube_of_add_inv_eq (ne_of_gt (hx i)) (hsum_eq i)]; ring
      _ = (∑ i, (4 * c ^ 2 - 1) * (w i * x i)) - ∑ i, (2 * c) * w i :=
            by rw [Finset.sum_sub_distrib]
      _ = (4 * c ^ 2 - 1) * c - 2 * c := by rw [h1, h2]
      _ = 4 * c ^ 3 - 3 * c := by ring
  dsimp [U]
  rw [hsum_x3]
  ring

/-- The reciprocal excess at equality is `3 * c * (c ^ 2 - 1)`. -/
theorem V_eq_of_add_inv_eq (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw_sum : ∑ i, w i = 1) (hwinv : ∑ i, w i / x i = c)
    (hsum_eq : ∀ i, x i + 1 / x i = 2 * c) :
    V x w c = 3 * c * (c ^ 2 - 1) := by
  have hy : ∀ i, 0 < 1 / x i := fun i => div_pos zero_lt_one (hx i)
  have hwy : ∑ i, w i * (1 / x i) = c := by
    calc ∑ i, w i * (1 / x i)
        = ∑ i, w i / x i := Finset.sum_congr rfl fun i _ => by rw [one_div, div_eq_mul_inv]
      _ = c := hwinv
  have hy_eq : ∀ i, (1 / x i) + 1 / (1 / x i) = 2 * c := by
    intro i
    have hinv : 1 / (1 / x i) = x i := by rw [one_div, one_div, inv_inv]
    rw [hinv, add_comm]
    exact hsum_eq i
  exact U_eq_of_add_inv_eq T (fun i => 1 / x i) w c hy hw_sum hwy hy_eq

/-- Main sharpness equivalence: `U * V = (3 * c * (c ^ 2 - 1)) ^ 2` holds if and only if
`x i + 1 / x i = 2 * c` for every coordinate `i`. -/
theorem uv_eq_iff (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c) (hc : 1 < c) :
    U x w c * V x w c = (3 * c * (c ^ 2 - 1)) ^ 2 ↔
      ∀ i, x i + 1 / x i = 2 * c := by
  constructor
  · intro heq
    obtain ⟨hU_eq, hV_eq⟩ := U_eq_and_V_eq_of_uv_eq T x w c hx hw hw_sum hwx hwinv hc heq
    have hsum_zero :
        ∑ i, w i * (x i + 1 / x i - 2 * c) ^ 2 * (x i + 1 / x i + 4 * c) = 0 := by
      have h1 := master_cubic_identity T x w c 1 hx hw_sum hwx hwinv zero_lt_one
      have hLHS :
          (1 : ℝ) ^ 3 * U x w c + (1 / 1) ^ 3 * V x w c -
            3 * (1 + 1 / 1) * c * (c ^ 2 - 1) = 0 := by
        rw [div_one, hU_eq, hV_eq]; ring
      have hRHS :
          (∑ i, w i * (1 * x i + (1 / 1) * (1 / x i) - (1 + 1 / 1) * c) ^ 2 *
            (1 * x i + (1 / 1) * (1 / x i) + 2 * ((1 + 1 / 1) * c))) =
          ∑ i, w i * (x i + 1 / x i - 2 * c) ^ 2 * (x i + 1 / x i + 4 * c) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_one]; ring
      exact hRHS.symm.trans (h1.symm.trans hLHS)
    have hpos2 : ∀ i, 0 < x i + 1 / x i + 4 * c := fun i => by
      have hinv_pos : 0 < 1 / x i := div_pos zero_lt_one (hx i)
      linarith [hx i]
    have hterm_nonneg : ∀ i,
        0 ≤ w i * (x i + 1 / x i - 2 * c) ^ 2 * (x i + 1 / x i + 4 * c) := fun i =>
      mul_nonneg (mul_nonneg (le_of_lt (hw i)) (sq_nonneg _)) (le_of_lt (hpos2 i))
    intro i
    have hti := eq_zero_of_sum_eq_zero hterm_nonneg hsum_zero i
    have hsq : (x i + 1 / x i - 2 * c) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hti with h1 | h2
      · rcases mul_eq_zero.mp h1 with hw0 | hsq0
        · exact absurd hw0 (ne_of_gt (hw i))
        · exact hsq0
      · exact absurd h2 (ne_of_gt (hpos2 i))
    rw [sq] at hsq
    rcases mul_eq_zero.mp hsq with h | h <;> linarith
  · intro hsum_eq
    have hU := U_eq_of_add_inv_eq T x w c hx hw_sum hwx hsum_eq
    have hV := V_eq_of_add_inv_eq T x w c hx hw_sum hwinv hsum_eq
    rw [hU, hV]; ring

/-- Normalized 9x ratio lower bound in weighted coordinates. -/
theorem nine_ratio_ge_nine (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c) (hc : 1 < c) :
    9 ≤ (U x w c * V x w c) / (c ^ 2 * (c ^ 2 - 1) ^ 2) := by
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have hden_pos : 0 < c ^ 2 * (c ^ 2 - 1) ^ 2 :=
    mul_pos (pow_pos (by linarith) 2) (pow_pos hc2 2)
  have hlb := uv_lower_bound T x w c hx hw hw_sum hwx hwinv hc
  have h9 : 9 * (c ^ 2 * (c ^ 2 - 1) ^ 2) ≤ U x w c * V x w c := by
    have hrew : 9 * (c ^ 2 * (c ^ 2 - 1) ^ 2) = (3 * c * (c ^ 2 - 1)) ^ 2 := by ring
    linarith
  have hinv_pos : 0 < (c ^ 2 * (c ^ 2 - 1) ^ 2)⁻¹ := by
    rw [← one_div]
    exact div_pos zero_lt_one hden_pos
  have hmul := mul_le_mul_of_nonneg_right h9 (le_of_lt hinv_pos)
  rw [mul_assoc 9, mul_inv_cancel₀ (ne_of_gt hden_pos), mul_one, ← div_eq_mul_inv] at hmul
  exact hmul

/-- Normalized 9x ratio equality characterization in weighted coordinates. -/
theorem nine_ratio_eq_iff (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c) (hc : 1 < c) :
    (U x w c * V x w c) / (c ^ 2 * (c ^ 2 - 1) ^ 2) = 9 ↔
      ∀ i, x i + 1 / x i = 2 * c := by
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have hden_ne : c ^ 2 * (c ^ 2 - 1) ^ 2 ≠ 0 :=
    ne_of_gt (mul_pos (pow_pos (by linarith) 2) (pow_pos hc2 2))
  rw [div_eq_iff_of_ne_zero hden_ne]
  have h9 : 9 * (c ^ 2 * (c ^ 2 - 1) ^ 2) = (3 * c * (c ^ 2 - 1)) ^ 2 := by ring
  rw [h9]
  exact uv_eq_iff T x w c hx hw hw_sum hwx hwinv hc

/-- Equality forces every coordinate `x i` onto the two-point support `{u, 1 / u}`
where `u = c + Real.sqrt (c ^ 2 - 1) > 1`. -/
theorem two_point_support_of_uv_eq (T : ℕ) (x w : Fin T → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwx : ∑ i, w i * x i = c) (hwinv : ∑ i, w i / x i = c) (hc : 1 < c)
    (heq : U x w c * V x w c = (3 * c * (c ^ 2 - 1)) ^ 2) :
    1 < c + Real.sqrt (c ^ 2 - 1) ∧
      ∀ i, x i = c + Real.sqrt (c ^ 2 - 1) ∨ x i = 1 / (c + Real.sqrt (c ^ 2 - 1)) := by
  let u : ℝ := c + Real.sqrt (c ^ 2 - 1)
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (c ^ 2 - 1) := Real.sqrt_pos.mpr hc2
  have hsqrt_sq : Real.sqrt (c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (le_of_lt hc2)
  have hu_gt : 1 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hu_inv : 1 / u = c - Real.sqrt (c ^ 2 - 1) := by
    have hprod : u * (c - Real.sqrt (c ^ 2 - 1)) = 1 := by
      calc u * (c - Real.sqrt (c ^ 2 - 1))
          = c ^ 2 - Real.sqrt (c ^ 2 - 1) ^ 2 := by dsimp [u]; ring
        _ = c ^ 2 - (c ^ 2 - 1) := by rw [hsqrt_sq]
        _ = 1 := by ring
    calc 1 / u = (u * (c - Real.sqrt (c ^ 2 - 1))) / u := by rw [hprod]
      _ = c - Real.sqrt (c ^ 2 - 1) := by
          rw [div_eq_mul_inv, mul_comm u, mul_assoc, mul_inv_cancel₀ (ne_of_gt hu_pos), mul_one]
  refine ⟨hu_gt, fun i => ?_⟩
  have hadd : x i + 1 / x i = 2 * c :=
    (uv_eq_iff T x w c hx hw hw_sum hwx hwinv hc).mp heq i
  have hxi1 : x i * (1 / x i) = 1 := by rw [one_div, mul_inv_cancel₀ (ne_of_gt (hx i))]
  have hfac : (x i - u) * (x i - (c - Real.sqrt (c ^ 2 - 1))) = 0 := by
    calc (x i - u) * (x i - (c - Real.sqrt (c ^ 2 - 1)))
        = (x i) ^ 2 - 2 * c * x i + c ^ 2 - Real.sqrt (c ^ 2 - 1) ^ 2 := by dsimp [u]; ring
      _ = (x i) ^ 2 - 2 * c * x i + c ^ 2 - (c ^ 2 - 1) := by rw [hsqrt_sq]
      _ = x i * (x i + 1 / x i - 2 * c) + (1 - x i * (1 / x i)) := by ring
      _ = x i * (2 * c - 2 * c) + (1 - 1) := by rw [hadd, hxi1]
      _ = 0 := by ring
  change x i = u ∨ x i = 1 / u
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linarith
  · right; linarith [hu_inv]

end SpectralTight

/-! ## Applying the weighted inequality to a mean-one spectrum -/

namespace SpectralTight.Unweighted

/-- Square-root spectral coordinate `x i = √(lam i)`. -/
noncomputable def x {T : ℕ} (lam : Fin T → ℝ) (i : Fin T) : ℝ :=
  Real.sqrt (lam i)

/-- Empirical mean of square roots `m = (∑ i, x i) / T`. -/
noncomputable def m {T : ℕ} (lam : Fin T → ℝ) : ℝ :=
  (∑ i, x lam i) / (T : ℝ)

/-- Empirical second moment `m₂ = (∑ i, (lam i) ^ 2) / T`. -/
noncomputable def m₂ {T : ℕ} (lam : Fin T → ℝ) : ℝ :=
  (∑ i, (lam i) ^ 2) / (T : ℝ)

/-- Empirical mean reciprocal `mneg = (∑ i, 1 / lam i) / T`. -/
noncomputable def mneg {T : ℕ} (lam : Fin T → ℝ) : ℝ :=
  (∑ i, 1 / lam i) / (T : ℝ)

/-- Reciprocal mean-root parameter `c = 1 / m`. -/
noncomputable def c {T : ℕ} (lam : Fin T → ℝ) : ℝ :=
  1 / m lam

/-- Induced positive weights `w i = x i / (T * m)`. -/
noncomputable def w {T : ℕ} (lam : Fin T → ℝ) (i : Fin T) : ℝ :=
  x lam i / ((T : ℝ) * m lam)

private lemma inv_mul_eq_mul_inv_of_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc (a * b) * (a⁻¹ * b⁻¹)
        = (a * a⁻¹) * (b * b⁻¹) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
      _ = 1 := one_mul 1
  calc (a * b)⁻¹
      = (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) := by rw [h1, mul_one]
    _ = ((a * b)⁻¹ * (a * b)) * (a⁻¹ * b⁻¹) := by ring
    _ = ((a * b) * (a * b)⁻¹) * (a⁻¹ * b⁻¹) := by rw [mul_comm (a * b)⁻¹]
    _ = a⁻¹ * b⁻¹ := by rw [mul_inv_cancel₀ hab, one_mul]

private lemma mul_div_mul_cancel_left {k a b : ℝ} (hk : k ≠ 0) (hb : b ≠ 0) :
    (k * a) / (k * b) = a / b := by
  calc (k * a) / (k * b)
      = (k * a) * (k * b)⁻¹ := div_eq_mul_inv (k * a) (k * b)
    _ = (k * a) * (k⁻¹ * b⁻¹) := by rw [inv_mul_eq_mul_inv_of_ne_zero hk hb]
    _ = (k * k⁻¹) * (a * b⁻¹) := by ring
    _ = 1 * (a * b⁻¹) := by rw [mul_inv_cancel₀ hk]
    _ = a / b := by rw [one_mul, ← div_eq_mul_inv]

private lemma sum_one_fin (T : ℕ) : (∑ _i : Fin T, (1 : ℝ)) = (T : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma single_le_sum {T : ℕ} {f : Fin T → ℝ}
    (hnonneg : ∀ i, 0 ≤ f i) (i : Fin T) : f i ≤ ∑ j : Fin T, f j := by
  have hle : ∑ j : Fin T, (if j = i then f j else 0) ≤ ∑ j : Fin T, f j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact hnonneg j
  have hite : (∑ j : Fin T, (if j = i then f j else 0)) = f i := by simp
  linarith

private lemma mul_m_eq_sum {T : ℕ} (lam : Fin T → ℝ) (hT : 0 < T) :
    (T : ℝ) * m lam = ∑ i, x lam i := by
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hT)
  dsimp [m]
  rw [div_eq_mul_inv, mul_comm (∑ i, x lam i), ← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]

/-- Strict positivity of square-root coordinates `x i = √(lam i)`. -/
theorem x_pos (T : ℕ) (lam : Fin T → ℝ) (hlam_pos : ∀ i, 0 < lam i) :
    ∀ i, 0 < x lam i := fun i =>
  Real.sqrt_pos.mpr (hlam_pos i)

/-- Squaring identity `(x i) ^ 2 = lam i` for positive `lam`. -/
theorem x_sq (T : ℕ) (lam : Fin T → ℝ) (hlam_pos : ∀ i, 0 < lam i) (i : Fin T) :
    (x lam i) ^ 2 = lam i :=
  Real.sq_sqrt (le_of_lt (hlam_pos i))

/-- Strict positivity `0 < m` for `T > 0` and positive `lam`. -/
theorem m_pos (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) :
    0 < m lam := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hx : ∀ i, 0 < x lam i := x_pos T lam hlam_pos
  have hsum_pos : 0 < ∑ i, x lam i := by
    let i₀ : Fin T := ⟨0, hT⟩
    have hle : x lam i₀ ≤ ∑ i : Fin T, x lam i :=
      single_le_sum (fun i => le_of_lt (hx i)) i₀
    exact lt_of_lt_of_le (hx i₀) hle
  exact div_pos hsum_pos hT_pos

/-- Exact quadratic-deficit identity `∑ i, (x i - 1) ^ 2 = 2 * T * (1 - m)`. -/
theorem sum_x_sub_one_sq (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ)) :
    ∑ i, (x lam i - 1) ^ 2 = 2 * (T : ℝ) * (1 - m lam) := by
  have hTm : (T : ℝ) * m lam = ∑ i, x lam i := mul_m_eq_sum lam hT
  calc ∑ i, (x lam i - 1) ^ 2
      = ∑ i, ((lam i + (1 : ℝ)) - 2 * x lam i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← x_sq T lam hlam_pos i]; ring
    _ = (∑ i, (lam i + (1 : ℝ))) - ∑ i, 2 * x lam i := by rw [Finset.sum_sub_distrib]
    _ = ((∑ i, lam i) + ∑ _i : Fin T, (1 : ℝ)) - 2 * ∑ i, x lam i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ((T : ℝ) + (T : ℝ)) - 2 * ((T : ℝ) * m lam) := by
          rw [hlam_sum, sum_one_fin T, ← hTm]
    _ = 2 * (T : ℝ) * (1 - m lam) := by ring

/-- Strict bounds `0 < m < 1`, derived from positivity and `∑ i, (x i - 1) ^ 2 > 0`. -/
theorem m_pos_and_lt_one (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_ne : ∃ i, lam i ≠ 1) :
    0 < m lam ∧ m lam < 1 := by
  refine ⟨m_pos T lam hT hlam_pos, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  obtain ⟨i₁, hi₁⟩ := hlam_ne
  have hx_ne : x lam i₁ ≠ 1 := by
    intro h1
    apply hi₁
    calc lam i₁ = (x lam i₁) ^ 2 := (x_sq T lam hlam_pos i₁).symm
      _ = 1 ^ 2 := by rw [h1]
      _ = 1 := by ring
  have hsq_pos : 0 < (x lam i₁ - 1) ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) ?_
    intro hzero
    have hsq0 : (x lam i₁ - 1) ^ 2 = 0 := hzero.symm
    rw [sq] at hsq0
    rcases mul_eq_zero.mp hsq0 with h | h <;> exact hx_ne (by linarith)
  have hsum_pos : 0 < ∑ i, (x lam i - 1) ^ 2 := by
    have hle : (x lam i₁ - 1) ^ 2 ≤ ∑ i : Fin T, (x lam i - 1) ^ 2 :=
      single_le_sum (fun i => sq_nonneg (x lam i - 1)) i₁
    exact lt_of_lt_of_le hsq_pos hle
  rw [sum_x_sub_one_sq T lam hT hlam_pos hlam_sum] at hsum_pos
  nlinarith

/-- Strict positivity of induced weights `w i = x i / (T * m)`. -/
theorem w_pos (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) :
    ∀ i, 0 < w lam i := by
  have hTm_pos : 0 < (T : ℝ) * m lam :=
    mul_pos (Nat.cast_pos.mpr hT) (m_pos T lam hT hlam_pos)
  intro i
  exact div_pos (x_pos T lam hlam_pos i) hTm_pos

/-- Normalization `∑ i, w i = 1`. -/
theorem w_sum (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) :
    ∑ i, w lam i = 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : 0 < m lam := m_pos T lam hT hlam_pos
  have hTm_ne : (T : ℝ) * m lam ≠ 0 := ne_of_gt (mul_pos hT_pos hm_pos)
  have hTm : (T : ℝ) * m lam = ∑ i, x lam i := mul_m_eq_sum lam hT
  calc ∑ i, w lam i
      = ∑ i, ((T : ℝ) * m lam)⁻¹ * x lam i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [w]; rw [div_eq_mul_inv]; ring
    _ = ((T : ℝ) * m lam)⁻¹ * ∑ i, x lam i := by rw [← Finset.mul_sum]
    _ = ((T : ℝ) * m lam)⁻¹ * ((T : ℝ) * m lam) := by rw [← hTm]
    _ = 1 := by rw [mul_comm ((T : ℝ) * m lam)⁻¹, mul_inv_cancel₀ hTm_ne]

/-- Weighted first-moment identity `∑ i, w i * x i = c`. -/
theorem sum_w_mul_x (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ)) :
    ∑ i, w lam i * x lam i = c lam := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : 0 < m lam := m_pos T lam hT hlam_pos
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hm_ne : m lam ≠ 0 := ne_of_gt hm_pos
  calc ∑ i, w lam i * x lam i
      = ∑ i, ((T : ℝ) * m lam)⁻¹ * lam i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [w]
          rw [div_eq_mul_inv, ← x_sq T lam hlam_pos i]; ring
    _ = ((T : ℝ) * m lam)⁻¹ * ∑ i, lam i := by rw [← Finset.mul_sum]
    _ = ((T : ℝ)⁻¹ * (m lam)⁻¹) * (T : ℝ) := by
          rw [inv_mul_eq_mul_inv_of_ne_zero hT_ne hm_ne, hlam_sum]
    _ = ((T : ℝ) * (T : ℝ)⁻¹) * (m lam)⁻¹ := by ring
    _ = (m lam)⁻¹ := by rw [mul_inv_cancel₀ hT_ne, one_mul]
    _ = c lam := by dsimp [c]; rw [one_div]

/-- Weighted reciprocal-moment identity `∑ i, w i / x i = c`. -/
theorem sum_w_div_x (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) :
    ∑ i, w lam i / x lam i = c lam := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : 0 < m lam := m_pos T lam hT hlam_pos
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hm_ne : m lam ≠ 0 := ne_of_gt hm_pos
  calc ∑ i, w lam i / x lam i
      = ∑ _i : Fin T, ((T : ℝ) * m lam)⁻¹ * (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hxi_ne : x lam i ≠ 0 := ne_of_gt (x_pos T lam hlam_pos i)
          dsimp [w]
          calc x lam i / ((T : ℝ) * m lam) / x lam i
              = (x lam i * ((T : ℝ) * m lam)⁻¹) * (x lam i)⁻¹ := by
                  rw [div_eq_mul_inv _ (x lam i), div_eq_mul_inv (x lam i)]
            _ = (x lam i * (x lam i)⁻¹) * ((T : ℝ) * m lam)⁻¹ := by ring
            _ = ((T : ℝ) * m lam)⁻¹ * (1 : ℝ) := by rw [mul_inv_cancel₀ hxi_ne]; ring
    _ = ((T : ℝ) * m lam)⁻¹ * ∑ _i : Fin T, (1 : ℝ) := by rw [← Finset.mul_sum]
    _ = ((T : ℝ)⁻¹ * (m lam)⁻¹) * (T : ℝ) := by
          rw [inv_mul_eq_mul_inv_of_ne_zero hT_ne hm_ne, sum_one_fin T]
    _ = ((T : ℝ) * (T : ℝ)⁻¹) * (m lam)⁻¹ := by ring
    _ = (m lam)⁻¹ := by rw [mul_inv_cancel₀ hT_ne, one_mul]
    _ = c lam := by dsimp [c]; rw [one_div]

/-- Strict inequality `1 < c = 1 / m`. -/
theorem one_lt_c (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_ne : ∃ i, lam i ≠ 1) :
    1 < c lam := by
  obtain ⟨hm_pos, hm_lt⟩ := m_pos_and_lt_one T lam hT hlam_pos hlam_sum hlam_ne
  have hmc : m lam * c lam = 1 := by
    dsimp [c]
    rw [one_div, mul_inv_cancel₀ (ne_of_gt hm_pos)]
  nlinarith

/-- Exact evaluation `U = m₂ / m - c ^ 3`. -/
theorem U_eq (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) :
    SpectralTight.U (x lam) (w lam) (c lam) = m₂ lam / m lam - (c lam) ^ 3 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : 0 < m lam := m_pos T lam hT hlam_pos
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hm_ne : m lam ≠ 0 := ne_of_gt hm_pos
  have hsum : ∑ i, w lam i * (x lam i) ^ 3 = m₂ lam / m lam := by
    calc ∑ i, w lam i * (x lam i) ^ 3
        = ∑ i, ((T : ℝ) * m lam)⁻¹ * (lam i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [w]
            rw [div_eq_mul_inv, ← x_sq T lam hlam_pos i]; ring
      _ = ((T : ℝ) * m lam)⁻¹ * ∑ i, (lam i) ^ 2 := by rw [← Finset.mul_sum]
      _ = ((T : ℝ)⁻¹ * (m lam)⁻¹) * ∑ i, (lam i) ^ 2 := by
            rw [inv_mul_eq_mul_inv_of_ne_zero hT_ne hm_ne]
      _ = ((∑ i, (lam i) ^ 2) * (T : ℝ)⁻¹) * (m lam)⁻¹ := by ring
      _ = m₂ lam / m lam := by
            dsimp [m₂]
            rw [div_eq_mul_inv _ (m lam), div_eq_mul_inv _ (T : ℝ)]
  dsimp [SpectralTight.U]
  rw [hsum]

/-- Exact evaluation `V = mneg / m - c ^ 3`. -/
theorem V_eq (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T) (hlam_pos : ∀ i, 0 < lam i) :
    SpectralTight.V (x lam) (w lam) (c lam) = mneg lam / m lam - (c lam) ^ 3 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : 0 < m lam := m_pos T lam hT hlam_pos
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hm_ne : m lam ≠ 0 := ne_of_gt hm_pos
  have hsum : ∑ i, w lam i * (1 / x lam i) ^ 3 = mneg lam / m lam := by
    calc ∑ i, w lam i * (1 / x lam i) ^ 3
        = ∑ i, ((T : ℝ) * m lam)⁻¹ * (1 / lam i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hxi_ne : x lam i ≠ 0 := ne_of_gt (x_pos T lam hlam_pos i)
            have hlam_ne_i : lam i ≠ 0 := ne_of_gt (hlam_pos i)
            have hxi1 : x lam i * (1 / x lam i) = 1 := by
              rw [one_div, mul_inv_cancel₀ hxi_ne]
            have hxi_cube : x lam i * (1 / x lam i) ^ 3 = 1 / lam i := by
              have hprod : lam i * (x lam i * (1 / x lam i) ^ 3) = 1 := by
                calc lam i * (x lam i * (1 / x lam i) ^ 3)
                    = (x lam i) ^ 2 * (x lam i * (1 / x lam i) ^ 3) := by
                        rw [← x_sq T lam hlam_pos i]
                  _ = (x lam i * (1 / x lam i)) ^ 3 := by ring
                  _ = 1 ^ 3 := by rw [hxi1]
                  _ = 1 := by ring
              calc x lam i * (1 / x lam i) ^ 3
                  = (lam i)⁻¹ * (lam i * (x lam i * (1 / x lam i) ^ 3)) := by
                      rw [← mul_assoc, mul_comm (lam i)⁻¹, mul_inv_cancel₀ hlam_ne_i, one_mul]
                _ = (lam i)⁻¹ * 1 := by rw [hprod]
                _ = 1 / lam i := by rw [mul_one, one_div]
            dsimp [w]
            rw [div_eq_mul_inv (x lam i) ((T : ℝ) * m lam), ← hxi_cube]; ring
      _ = ((T : ℝ) * m lam)⁻¹ * ∑ i, (1 / lam i) := by rw [← Finset.mul_sum]
      _ = ((T : ℝ)⁻¹ * (m lam)⁻¹) * ∑ i, (1 / lam i) := by
            rw [inv_mul_eq_mul_inv_of_ne_zero hT_ne hm_ne]
      _ = ((∑ i, 1 / lam i) * (T : ℝ)⁻¹) * (m lam)⁻¹ := by ring
      _ = mneg lam / m lam := by
            dsimp [mneg]
            rw [div_eq_mul_inv _ (m lam), div_eq_mul_inv _ (T : ℝ)]
  dsimp [SpectralTight.V]
  rw [hsum]

/-- The unweighted ratio agrees with the weighted ratio in `SpectralTight`. -/
theorem unweighted_ratio_eq_weighted_ratio (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_ne : ∃ i, lam i ≠ 1) :
    (((m lam) ^ 2 * m₂ lam - 1) * ((m lam) ^ 2 * mneg lam - 1)) / (1 - (m lam) ^ 2) ^ 2 =
      (SpectralTight.U (x lam) (w lam) (c lam) * SpectralTight.V (x lam) (w lam) (c lam)) /
        ((c lam) ^ 2 * ((c lam) ^ 2 - 1) ^ 2) := by
  have hm_pos : 0 < m lam := m_pos T lam hT hlam_pos
  have hm_ne : m lam ≠ 0 := ne_of_gt hm_pos
  have hc_gt : 1 < c lam := one_lt_c T lam hT hlam_pos hlam_sum hlam_ne
  have hmc : m lam * c lam = 1 := by
    dsimp [c]
    rw [one_div, mul_inv_cancel₀ hm_ne]
  have hU_eq : SpectralTight.U (x lam) (w lam) (c lam) = m₂ lam / m lam - (c lam) ^ 3 :=
    U_eq T lam hT hlam_pos
  have hV_eq : SpectralTight.V (x lam) (w lam) (c lam) = mneg lam / m lam - (c lam) ^ 3 :=
    V_eq T lam hT hlam_pos
  have hm3U : (m lam) ^ 3 * SpectralTight.U (x lam) (w lam) (c lam) = (m lam) ^ 2 * m₂ lam - 1 := by
    calc (m lam) ^ 3 * SpectralTight.U (x lam) (w lam) (c lam)
        = (m lam) ^ 3 * (m₂ lam * (m lam)⁻¹ - (c lam) ^ 3) := by
            rw [hU_eq, div_eq_mul_inv]
      _ = (m lam) ^ 2 * m₂ lam * (m lam * (m lam)⁻¹) - (m lam * c lam) ^ 3 := by ring
      _ = (m lam) ^ 2 * m₂ lam * 1 - 1 ^ 3 := by rw [mul_inv_cancel₀ hm_ne, hmc]
      _ = (m lam) ^ 2 * m₂ lam - 1 := by ring
  have hm3V : (m lam) ^ 3 * SpectralTight.V (x lam) (w lam) (c lam) =
      (m lam) ^ 2 * mneg lam - 1 := by
    calc (m lam) ^ 3 * SpectralTight.V (x lam) (w lam) (c lam)
        = (m lam) ^ 3 * (mneg lam * (m lam)⁻¹ - (c lam) ^ 3) := by
            rw [hV_eq, div_eq_mul_inv]
      _ = (m lam) ^ 2 * mneg lam * (m lam * (m lam)⁻¹) - (m lam * c lam) ^ 3 := by ring
      _ = (m lam) ^ 2 * mneg lam * 1 - 1 ^ 3 := by rw [mul_inv_cancel₀ hm_ne, hmc]
      _ = (m lam) ^ 2 * mneg lam - 1 := by ring
  have hnum :
      ((m lam) ^ 2 * m₂ lam - 1) * ((m lam) ^ 2 * mneg lam - 1) =
        (m lam) ^ 6 * (SpectralTight.U (x lam) (w lam) (c lam) *
          SpectralTight.V (x lam) (w lam) (c lam)) := by
    calc ((m lam) ^ 2 * m₂ lam - 1) * ((m lam) ^ 2 * mneg lam - 1)
        = ((m lam) ^ 3 * SpectralTight.U (x lam) (w lam) (c lam)) *
            ((m lam) ^ 3 * SpectralTight.V (x lam) (w lam) (c lam)) := by rw [hm3U, hm3V]
      _ = (m lam) ^ 6 * (SpectralTight.U (x lam) (w lam) (c lam) *
            SpectralTight.V (x lam) (w lam) (c lam)) := by ring
  have hden :
      (1 - (m lam) ^ 2) ^ 2 = (m lam) ^ 6 * ((c lam) ^ 2 * ((c lam) ^ 2 - 1) ^ 2) := by
    calc (1 - (m lam) ^ 2) ^ 2
        = (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 - (m lam) ^ 2) ^ 2 := by ring
      _ = (m lam * c lam) ^ 2 * ((m lam * c lam) ^ 2 - (m lam) ^ 2) ^ 2 := by rw [hmc]
      _ = (m lam) ^ 6 * ((c lam) ^ 2 * ((c lam) ^ 2 - 1) ^ 2) := by ring
  have hc2 : 0 < (c lam) ^ 2 - 1 := by nlinarith
  have hden_c_ne : (c lam) ^ 2 * ((c lam) ^ 2 - 1) ^ 2 ≠ 0 :=
    ne_of_gt (mul_pos (pow_pos (by linarith) 2) (pow_pos hc2 2))
  have hm6_ne : (m lam) ^ 6 ≠ 0 := ne_of_gt (pow_pos hm_pos 6)
  calc (((m lam) ^ 2 * m₂ lam - 1) * ((m lam) ^ 2 * mneg lam - 1)) / (1 - (m lam) ^ 2) ^ 2
      = ((m lam) ^ 6 * (SpectralTight.U (x lam) (w lam) (c lam) *
            SpectralTight.V (x lam) (w lam) (c lam))) /
          ((m lam) ^ 6 * ((c lam) ^ 2 * ((c lam) ^ 2 - 1) ^ 2)) := by rw [hnum, hden]
    _ = (SpectralTight.U (x lam) (w lam) (c lam) * SpectralTight.V (x lam) (w lam) (c lam)) /
          ((c lam) ^ 2 * ((c lam) ^ 2 - 1) ^ 2) :=
        mul_div_mul_cancel_left hm6_ne hden_c_ne

/-- Finite unweighted mean-one 9x spectral lower bound. -/
theorem unweighted_nine_ratio_ge_nine (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_ne : ∃ i, lam i ≠ 1) :
    (((m lam) ^ 2 * m₂ lam - 1) * ((m lam) ^ 2 * mneg lam - 1)) / (1 - (m lam) ^ 2) ^ 2 ≥ 9 := by
  rw [unweighted_ratio_eq_weighted_ratio T lam hT hlam_pos hlam_sum hlam_ne]
  exact SpectralTight.nine_ratio_ge_nine T (x lam) (w lam) (c lam)
    (x_pos T lam hlam_pos)
    (w_pos T lam hT hlam_pos)
    (w_sum T lam hT hlam_pos)
    (sum_w_mul_x T lam hT hlam_pos hlam_sum)
    (sum_w_div_x T lam hT hlam_pos)
    (one_lt_c T lam hT hlam_pos hlam_sum hlam_ne)

/-- Finite unweighted mean-one 9x spectral equality characterization. -/
theorem unweighted_nine_ratio_eq_iff (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_ne : ∃ i, lam i ≠ 1) :
    (((m lam) ^ 2 * m₂ lam - 1) * ((m lam) ^ 2 * mneg lam - 1)) / (1 - (m lam) ^ 2) ^ 2 = 9 ↔
      ∀ i, x lam i + 1 / x lam i = 2 * c lam := by
  rw [unweighted_ratio_eq_weighted_ratio T lam hT hlam_pos hlam_sum hlam_ne]
  exact SpectralTight.nine_ratio_eq_iff T (x lam) (w lam) (c lam)
    (x_pos T lam hlam_pos)
    (w_pos T lam hT hlam_pos)
    (w_sum T lam hT hlam_pos)
    (sum_w_mul_x T lam hT hlam_pos hlam_sum)
    (sum_w_div_x T lam hT hlam_pos)
    (one_lt_c T lam hT hlam_pos hlam_sum hlam_ne)

/-- Complete finite unweighted mean-one spectral tightness theorem:
both the universal `≥ 9` lower bound and the exact equality characterization. -/
theorem unweighted_spectral_theorem (T : ℕ) (lam : Fin T → ℝ) (hT : 0 < T)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = (T : ℝ))
    (hlam_ne : ∃ i, lam i ≠ 1) :
    (((m lam) ^ 2 * m₂ lam - 1) * ((m lam) ^ 2 * mneg lam - 1)) / (1 - (m lam) ^ 2) ^ 2 ≥ 9 ∧
      ((((m lam) ^ 2 * m₂ lam - 1) * ((m lam) ^ 2 * mneg lam - 1)) / (1 - (m lam) ^ 2) ^ 2 = 9 ↔
        ∀ i, x lam i + 1 / x lam i = 2 * c lam) :=
  ⟨unweighted_nine_ratio_ge_nine T lam hT hlam_pos hlam_sum hlam_ne,
    unweighted_nine_ratio_eq_iff T lam hT hlam_pos hlam_sum hlam_ne⟩

end SpectralTight.Unweighted

end

end Papers.other_polar_noise_window
