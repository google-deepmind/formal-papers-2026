/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.PSeries

/-!
# A stability lemma for the recurrence `y_{d+1} = (2 + 3/(4d²)) y_d − y_{d−1}`

Let `Y` be a solution with `Y_d ≍ d^{3/2}`, and let `e` solve the inhomogeneous recurrence
with forcing `g_d = O(d^{−σ})`, `σ ≥ 4`. If `√d · e_d → 0`, which excludes the homogeneous
mode `≍ d^{−1/2}`, then `e_d = O(√d / d^{σ−2})`. The proof uses the Casoratian
`W_d = Y_d e_{d+1} − Y_{d+1} e_d`, which satisfies `W_d − W_{d−1} = Y_d g_d`, and
`e_{d+1}/Y_{d+1} − e_d/Y_d = W_d/(Y_d Y_{d+1})`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology
/-- `√x ≤ x` for `x ≥ 1`. -/
private lemma stab_sqrt_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have h2 := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ x)
  nlinarith

/-- Telescoping: increments `≤ A/(j+1)²` from `k` on give `|f (n+k) − f k| ≤ A/k`. -/
private lemma stab_tele (f : ℕ → ℝ) (A : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ j ≥ k, |f (j + 1) - f j| ≤ A / ((j : ℝ) + 1) ^ 2) :
    ∀ n, |f (n + k) - f k| ≤ A / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : 0 ≤ A := by
    by_contra hA
    push Not at hA
    have h1 := h k le_rfl
    have h2 : A / ((k : ℝ) + 1) ^ 2 < 0 := div_neg_of_neg_of_pos hA (by positivity)
    linarith [abs_nonneg (f (k + 1) - f k)]
  have key : ∀ n : ℕ, |f (n + k) - f k| ≤ A * (1 / k - 1 / ((n : ℝ) + k)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm : (1 : ℝ) ≤ (n : ℝ) + k := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h1 := h (n + k) (by omega)
      rw [show n + 1 + k = n + k + 1 by omega]
      push_cast at h1 ⊢
      have h2 : 1 / ((n : ℝ) + k + 1) ^ 2 ≤ 1 / ((n : ℝ) + k) - 1 / ((n : ℝ) + k + 1) := by
        rw [div_sub_div _ _ (by linarith : (0 : ℝ) < n + k).ne' (by linarith),
          div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      have h3 : A / ((n : ℝ) + k + 1) ^ 2 ≤
          A * (1 / ((n : ℝ) + k) - 1 / ((n : ℝ) + k + 1)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h2 hA
      have h4 : (n : ℝ) + 1 + k = n + k + 1 := by ring
      rw [h4]
      calc |f (n + k + 1) - f k| ≤ |f (n + k + 1) - f (n + k)| + |f (n + k) - f k| :=
            abs_sub_le _ _ _
        _ ≤ A * (1 / k - 1 / ((n : ℝ) + k + 1)) := by linarith
  intro n
  have h5 : 0 ≤ A * (1 / ((n : ℝ) + k)) := mul_nonneg hA (by positivity)
  calc |f (n + k) - f k| ≤ A * (1 / k - 1 / ((n : ℝ) + k)) := key n
    _ ≤ A / k := by rw [mul_sub, mul_one_div]; linarith

/-- If `f → 0` and `|f (n+k) − f k| ≤ B` for all `n`, then `|f k| ≤ B`. -/
private lemma stab_lim_bound (f : ℕ → ℝ) (B : ℝ) (k : ℕ) (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ n, |f (n + k) - f k| ≤ B) : |f k| ≤ B := by
  have h1 : Tendsto (fun n ↦ |f (n + k) - f k|) atTop (𝓝 |0 - f k|) :=
    (((tendsto_add_atTop_iff_nat k).mpr hf).sub_const (f k)).abs
  have h2 := le_of_tendsto' h1 h
  rwa [zero_sub, abs_neg] at h2

/-- The upper constant `a2` is positive and the forcing constant `G` is nonnegative. -/
private lemma stab_consts {Y g : ℕ → ℝ} {a1 a2 G : ℝ} {d0 σ : ℕ} (hd0 : 1 ≤ d0)
    (ha1 : 0 < a1) (hYlo : ∀ d ≥ d0, a1 * ((d : ℝ) * Real.sqrt d) ≤ Y d)
    (hYhi : ∀ d ≥ d0, Y d ≤ a2 * ((d : ℝ) * Real.sqrt d))
    (hg : ∀ d ≥ d0, |g d| ≤ G / (d : ℝ) ^ σ) : 0 < a2 ∧ 0 ≤ G := by
  have hd : (1 : ℝ) ≤ d0 := by exact_mod_cast hd0
  have h3 : 0 < (d0 : ℝ) * Real.sqrt d0 :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨?_, ?_⟩
  · have h1 := hYlo d0 le_rfl
    have h2 := hYhi d0 le_rfl
    have h4 := mul_pos ha1 h3
    by_contra h
    push Not at h
    nlinarith
  · by_contra h
    push Not at h
    have h1 := hg d0 le_rfl
    have h2 : G / (d0 : ℝ) ^ σ < 0 := div_neg_of_neg_of_pos h (pow_pos (by linarith) _)
    linarith [abs_nonneg (g d0)]

/-- Two-sided bound `a1² j³ ≤ Y_j Y_{j+1} ≤ a2² (j+1)³` from `Y_d ≍ d^{3/2}`. -/
private lemma stab_Yprod {Y : ℕ → ℝ} {a1 a2 : ℝ} {d0 : ℕ} (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hYlo : ∀ d ≥ d0, a1 * ((d : ℝ) * Real.sqrt d) ≤ Y d)
    (hYhi : ∀ d ≥ d0, Y d ≤ a2 * ((d : ℝ) * Real.sqrt d)) (hYpos : ∀ d ≥ d0, 0 < Y d)
    {j : ℕ} (hj : j ≥ d0) :
    a1 ^ 2 * (j : ℝ) ^ 3 ≤ Y j * Y (j + 1) ∧ Y j * Y (j + 1) ≤ a2 ^ 2 * ((j : ℝ) + 1) ^ 3 := by
  have h1 := hYlo j hj
  have h2 := hYlo (j + 1) (by omega)
  have h3 := hYhi j hj
  have h4 := hYhi (j + 1) (by omega)
  push_cast at h2 h4
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have hs1 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
  have hsq : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hmono : (j : ℝ) * Real.sqrt j ≤ ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) :=
    mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)
  have hp0 : 0 ≤ (j : ℝ) * Real.sqrt j := by positivity
  have hY0 := hYpos j hj
  have hY1 := hYpos (j + 1) (by omega)
  constructor
  · calc a1 ^ 2 * (j : ℝ) ^ 3
          = (a1 * ((j : ℝ) * Real.sqrt j)) * (a1 * ((j : ℝ) * Real.sqrt j)) := by
          linear_combination (-(a1 ^ 2 * (j : ℝ) ^ 2)) * hs
      _ ≤ Y j * Y (j + 1) :=
          mul_le_mul h1 ((mul_le_mul_of_nonneg_left hmono ha1.le).trans h2)
            (mul_nonneg ha1.le hp0) hY0.le
  · calc Y j * Y (j + 1) ≤ (a2 * (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) *
            (a2 * (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) :=
          mul_le_mul (h3.trans (mul_le_mul_of_nonneg_left hmono ha2.le)) h4 hY1.le
            (mul_nonneg ha2.le (by positivity))
      _ = a2 ^ 2 * ((j : ℝ) + 1) ^ 3 := by
          linear_combination (a2 ^ 2 * ((j : ℝ) + 1) ^ 2) * hs1

/-- Casoratian identities: `W_{j+1} − W_j = Y_{j+1} g_{j+1}` and
`u_{j+1} − u_j = W_j/(Y_j Y_{j+1})`, where `W_d = Y_d e_{d+1} − Y_{d+1} e_d` and `u = e/Y`. -/
private lemma stab_casoratian {Y e g W u : ℕ → ℝ} {d0 : ℕ}
    (hY : ∀ d ≥ d0, Y (d + 1) = (2 + 3 / (4 * (d : ℝ) ^ 2)) * Y d - Y (d - 1))
    (he : ∀ d ≥ d0, e (d + 1) = (2 + 3 / (4 * (d : ℝ) ^ 2)) * e d - e (d - 1) + g d)
    (hYpos : ∀ d ≥ d0, 0 < Y d)
    (hW : ∀ d, W d = Y d * e (d + 1) - Y (d + 1) * e d) (hu : ∀ d, u d = e d / Y d) :
    (∀ j ≥ d0, W (j + 1) - W j = Y (j + 1) * g (j + 1)) ∧
      ∀ j ≥ d0, u (j + 1) - u j = W j / (Y j * Y (j + 1)) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have h1 := hY (j + 1) (by omega)
    have h2 := he (j + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [hW, hW, h1, h2]
    ring
  · have h0 := (hYpos j hj).ne'
    have h1 := (hYpos (j + 1) (by omega)).ne'
    rw [hu, hu, hW]
    field_simp

/-- Increment bound `|W_{j+1} − W_j| ≤ a2 G k^{−s} (j+1)^{−2}` for `j ≥ k ≥ d0`. -/
private lemma stab_Wj {Y g W : ℕ → ℝ} {a2 G : ℝ} {d0 s : ℕ} (hd0 : 1 ≤ d0) (ha2 : 0 < a2)
    (hG : 0 ≤ G) (hYpos : ∀ d ≥ d0, 0 < Y d)
    (hYhi : ∀ d ≥ d0, Y d ≤ a2 * ((d : ℝ) * Real.sqrt d))
    (hg : ∀ d ≥ d0, |g d| ≤ G / (d : ℝ) ^ (s + 4))
    (hWstep : ∀ j ≥ d0, W (j + 1) - W j = Y (j + 1) * g (j + 1))
    {k : ℕ} (hk : k ≥ d0) {j : ℕ} (hj : j ≥ k) :
    |W (j + 1) - W j| ≤ a2 * G / (k : ℝ) ^ s / ((j : ℝ) + 1) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans hd0 hk
  have hkx : (k : ℝ) ≤ (j : ℝ) + 1 := by
    have : (k : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hx1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have hx0 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [hWstep j (le_trans hk hj), abs_mul, abs_of_pos (hYpos (j + 1) (by omega))]
  have hY1 := hYhi (j + 1) (by omega)
  have hg1 := hg (j + 1) (by omega)
  push_cast at hY1 hg1
  have hY2 : Y (j + 1) ≤ a2 * ((j : ℝ) + 1) ^ 2 := by
    refine hY1.trans (mul_le_mul_of_nonneg_left ?_ ha2.le)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (stab_sqrt_le hx1) (by linarith)
  calc Y (j + 1) * |g (j + 1)| ≤ a2 * ((j : ℝ) + 1) ^ 2 * (G / ((j : ℝ) + 1) ^ (s + 4)) :=
        mul_le_mul hY2 hg1 (abs_nonneg _) (mul_nonneg ha2.le (sq_nonneg _))
    _ = a2 * G / (((j : ℝ) + 1) ^ s * ((j : ℝ) + 1) ^ 2) := by
        field_simp
        ring
    _ ≤ a2 * G / ((k : ℝ) ^ s * ((j : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg ha2.le hG)
          (mul_pos (pow_pos (by linarith) _) (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hkx s) (sq_nonneg _))
    _ = a2 * G / (k : ℝ) ^ s / ((j : ℝ) + 1) ^ 2 := by rw [div_div]

/-- `d² |u_d| ≤ |√d e_d| / a1` when `u_d = e_d/Y_d` and `Y_d ≥ a1 d^{3/2}`. -/
private lemma stab_u_t {Y e u : ℕ → ℝ} {a1 : ℝ} {d : ℕ} (ha1 : 0 < a1) (hYd : 0 < Y d)
    (h1 : a1 * ((d : ℝ) * Real.sqrt d) ≤ Y d) (hu : u d = e d / Y d) :
    (d : ℝ) ^ 2 * |u d| ≤ |Real.sqrt d * e d| / a1 := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  rw [hu, abs_div, abs_of_pos hYd, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_div_assoc', div_le_div_iff₀ hYd ha1]
  have h2 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (abs_nonneg (e d)))
  have h3 : (d : ℝ) ^ 2 * |e d| * a1 =
      Real.sqrt d * |e d| * (a1 * ((d : ℝ) * Real.sqrt d)) := by
    linear_combination (-(a1 * (d : ℝ) * |e d|)) * hs
  rw [h3]
  exact h2

/-- For `i < d`, the weight `1/(Y_{d+i} Y_{d+i+1})` lies between `1/(8 a2² d³)` and
`1/(a1² d³)`. -/
private lemma stab_inv_prod {Y : ℕ → ℝ} {a1 a2 : ℝ} {d0 d : ℕ} (ha1 : 0 < a1)
    (hYpos : ∀ d ≥ d0, 0 < Y d)
    (hYprod : ∀ j ≥ d0, a1 ^ 2 * (j : ℝ) ^ 3 ≤ Y j * Y (j + 1) ∧
      Y j * Y (j + 1) ≤ a2 ^ 2 * ((j : ℝ) + 1) ^ 3)
    (hd : d ≥ d0) (hdpos : (0 : ℝ) < d) {i : ℕ} (hi : i ∈ range d) :
    1 / (8 * a2 ^ 2 * (d : ℝ) ^ 3) ≤ 1 / (Y (d + i) * Y (d + i + 1)) ∧
      1 / (Y (d + i) * Y (d + i + 1)) ≤ 1 / (a1 ^ 2 * (d : ℝ) ^ 3) := by
  rw [Finset.mem_range] at hi
  have hir : (i : ℝ) + 1 ≤ d := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨hlo, hhi⟩ := hYprod (d + i) (by omega)
  push_cast at hlo hhi
  have hP := mul_pos (hYpos (d + i) (by omega)) (hYpos (d + i + 1) (by omega))
  constructor
  · apply one_div_le_one_div_of_le hP
    refine hhi.trans ?_
    have : (d : ℝ) + i + 1 ≤ 2 * d := by linarith
    calc a2 ^ 2 * ((d : ℝ) + i + 1) ^ 3 ≤ a2 ^ 2 * (2 * d) ^ 3 := by gcongr
      _ = 8 * a2 ^ 2 * (d : ℝ) ^ 3 := by ring
  · apply one_div_le_one_div_of_le (mul_pos (pow_pos ha1 2) (pow_pos hdpos 3))
    refine le_trans ?_ hlo
    gcongr
    linarith

/-- Error of replacing `W_{d+i}` by `W_d` in `u_{2d} − u_d = ∑_{i<d} W_{d+i} q_i`. -/
private lemma stab_avg_err {W u q : ℕ → ℝ} {a1 a2 G : ℝ} {d s : ℕ} (hB : 0 ≤ a2 * G)
    (hd1 : (1 : ℝ) ≤ d) (hsum : u (d + d) - u d = ∑ i ∈ range d, W (d + i) * q i)
    (hq : ∀ i ∈ range d,
      1 / (8 * a2 ^ 2 * (d : ℝ) ^ 3) ≤ q i ∧ q i ≤ 1 / (a1 ^ 2 * (d : ℝ) ^ 3))
    (hWt : ∀ n, |W (n + d) - W d| ≤ a2 * G / (d : ℝ) ^ s / d) :
    |W d * (∑ i ∈ range d, q i) - (u (d + d) - u d)| ≤ a2 * G / (a1 ^ 2 * (d : ℝ) ^ 3) := by
  have hdpos : (0 : ℝ) < d := by linarith
  rw [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ range d, |W d * q i - W (d + i) * q i| ≤
      a2 * G / d * (1 / (a1 ^ 2 * (d : ℝ) ^ 3)) := by
    intro i hi
    obtain ⟨hq1, hq2⟩ := hq i hi
    have hq0 : 0 ≤ q i := (by positivity : (0 : ℝ) ≤ 1 / (8 * a2 ^ 2 * (d : ℝ) ^ 3)).trans hq1
    rw [← sub_mul, abs_mul, abs_of_nonneg hq0]
    have hW1 := hWt i
    rw [abs_sub_comm, add_comm] at hW1
    have hW2 : a2 * G / (d : ℝ) ^ s / d ≤ a2 * G / d :=
      div_le_div_of_nonneg_right (div_le_self hB (one_le_pow₀ hd1)) hdpos.le
    exact mul_le_mul (hW1.trans hW2) hq2 hq0 (div_nonneg hB hdpos.le)
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [card_range, nsmul_eq_mul]
  apply le_of_eq
  field_simp

/-- Averaging bound: `|W_d|` is controlled by `d² |u_{2d}|`, `d² |u_d|` and `a2 G/(a1² d)`. -/
private lemma stab_W_avg {W u q : ℕ → ℝ} {a1 a2 G : ℝ} {d s : ℕ} (ha1 : 0 < a1)
    (ha2 : 0 < a2) (hB : 0 ≤ a2 * G) (hd1 : (1 : ℝ) ≤ d)
    (hsum : u (d + d) - u d = ∑ i ∈ range d, W (d + i) * q i)
    (hq : ∀ i ∈ range d,
      1 / (8 * a2 ^ 2 * (d : ℝ) ^ 3) ≤ q i ∧ q i ≤ 1 / (a1 ^ 2 * (d : ℝ) ^ 3))
    (hWt : ∀ n, |W (n + d) - W d| ≤ a2 * G / (d : ℝ) ^ s / d) :
    |W d| ≤ 8 * a2 ^ 2 * ((d : ℝ) ^ 2 * |u (d + d)| + (d : ℝ) ^ 2 * |u d| +
      a2 * G / a1 ^ 2 / d) := by
  have hdpos : (0 : ℝ) < d := by linarith
  have hSlo : 1 / (8 * a2 ^ 2 * (d : ℝ) ^ 2) ≤ ∑ i ∈ range d, q i := by
    have h := Finset.card_nsmul_le_sum (range d) q _ (fun i hi ↦ (hq i hi).left)
    rw [card_range, nsmul_eq_mul] at h
    calc 1 / (8 * a2 ^ 2 * (d : ℝ) ^ 2) = (d : ℝ) * (1 / (8 * a2 ^ 2 * (d : ℝ) ^ 3)) := by
          field_simp
      _ ≤ _ := h
  have herr := stab_avg_err hB hd1 hsum hq hWt
  have hS0 : 0 ≤ ∑ i ∈ range d, q i := le_trans (by positivity) hSlo
  have hWS : |W d| * (∑ i ∈ range d, q i) ≤
      |u (d + d)| + |u d| + a2 * G / (a1 ^ 2 * (d : ℝ) ^ 3) := by
    rw [← abs_of_nonneg hS0, ← abs_mul]
    have h1 := abs_sub_abs_le_abs_sub (W d * (∑ i ∈ range d, q i)) (u (d + d) - u d)
    have h2 := abs_sub_le (u (d + d)) 0 (u d)
    simp only [sub_zero, zero_sub, abs_neg] at h2
    linarith
  have h8 : 0 < 8 * a2 ^ 2 * (d : ℝ) ^ 2 := by positivity
  have hWle : |W d| ≤ 8 * a2 ^ 2 * (d : ℝ) ^ 2 *
      (|u (d + d)| + |u d| + a2 * G / (a1 ^ 2 * (d : ℝ) ^ 3)) := by
    have h1 := mul_le_mul_of_nonneg_left hSlo (abs_nonneg (W d))
    rw [mul_one_div, div_le_iff₀ h8] at h1
    have h2 := mul_le_mul_of_nonneg_right hWS h8.le
    linarith
  calc |W d| ≤ _ := hWle
    _ = _ := by field_simp

/-- The Casoratian tends to zero: the averaging bound together with `√d e_d → 0`. -/
private lemma stab_W_tendsto {Y e W u : ℕ → ℝ} {a1 a2 G : ℝ} {d0 s : ℕ} (hd0 : 1 ≤ d0)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hB : 0 ≤ a2 * G) (hYpos : ∀ d ≥ d0, 0 < Y d)
    (hYprod : ∀ j ≥ d0, a1 ^ 2 * (j : ℝ) ^ 3 ≤ Y j * Y (j + 1) ∧
      Y j * Y (j + 1) ≤ a2 ^ 2 * ((j : ℝ) + 1) ^ 3)
    (hustep : ∀ j ≥ d0, u (j + 1) - u j = W j / (Y j * Y (j + 1)))
    (hWtele : ∀ k ≥ d0, ∀ n, |W (n + k) - W k| ≤ a2 * G / (k : ℝ) ^ s / k)
    (hu_t : ∀ d ≥ d0, (d : ℝ) ^ 2 * |u d| ≤ |Real.sqrt d * e d| / a1)
    (ht : Tendsto (fun d : ℕ ↦ |Real.sqrt d * e d| / a1) atTop (𝓝 0)) :
    Tendsto W atTop (𝓝 0) := by
  have hWd : ∀ d ≥ d0, |W d| ≤ 8 * a2 ^ 2 * (|Real.sqrt ((d + d : ℕ) : ℝ) * e (d + d)| / a1 +
      |Real.sqrt d * e d| / a1 + a2 * G / a1 ^ 2 / d) := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast le_trans hd0 hd
    have hsum : u (d + d) - u d =
        ∑ i ∈ range d, W (d + i) * (1 / (Y (d + i) * Y (d + i + 1))) := by
      have h := Finset.sum_range_sub (fun i ↦ u (d + i)) d
      simp only [add_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_assoc, hustep (d + i) (by omega), div_eq_mul_one_div]
    have hA := stab_W_avg (q := fun i ↦ 1 / (Y (d + i) * Y (d + i + 1))) ha1 ha2 hB hd1 hsum
      (fun i hi ↦ stab_inv_prod ha1 hYpos hYprod hd (by linarith) hi) (hWtele d hd)
    have hud := hu_t d hd
    have hdd : (d : ℝ) ^ 2 * |u (d + d)| ≤ ((d + d : ℕ) : ℝ) ^ 2 * |u (d + d)| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      push_cast
      nlinarith
    have hdd2 := hdd.trans (hu_t (d + d) (by omega))
    refine hA.trans ?_
    gcongr
  have hb : Tendsto (fun d : ℕ ↦ 8 * a2 ^ 2 *
      (|Real.sqrt ((d + d : ℕ) : ℝ) * e (d + d)| / a1 +
      |Real.sqrt d * e d| / a1 + a2 * G / a1 ^ 2 / d)) atTop (𝓝 0) := by
    have h2d : Tendsto (fun d : ℕ ↦ d + d) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_add_left n n) tendsto_id
    have := (((ht.comp h2d).add ht).add
      (tendsto_const_div_atTop_nhds_zero_nat (a2 * G / a1 ^ 2))).const_mul (8 * a2 ^ 2)
    simpa only [add_zero, mul_zero, Function.comp_def] using this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop d0] with d hd
  rw [Real.norm_eq_abs]
  exact hWd d hd

/-- Increment bound for `u` from the bound `|W_j| ≤ a2 G j^{−s−1}`. -/
private lemma stab_uj {Y W u : ℕ → ℝ} {a1 a2 G : ℝ} {d0 s : ℕ} (hd0 : 1 ≤ d0)
    (ha1 : 0 < a1) (hB : 0 ≤ a2 * G) (hYpos : ∀ d ≥ d0, 0 < Y d)
    (hYprod : ∀ j ≥ d0, a1 ^ 2 * (j : ℝ) ^ 3 ≤ Y j * Y (j + 1) ∧
      Y j * Y (j + 1) ≤ a2 ^ 2 * ((j : ℝ) + 1) ^ 3)
    (hustep : ∀ j ≥ d0, u (j + 1) - u j = W j / (Y j * Y (j + 1)))
    (hWbd : ∀ k ≥ d0, |W k| ≤ a2 * G / (k : ℝ) ^ s / k) {k : ℕ} (hk : k ≥ d0)
    {j : ℕ} (hj : j ≥ k) :
    |u (j + 1) - u j| ≤ 4 * (a2 * G) / (a1 ^ 2 * (k : ℝ) ^ (s + 2)) / ((j : ℝ) + 1) ^ 2 := by
  have hjd : j ≥ d0 := le_trans hk hj
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans hd0 hk
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hd0 hjd
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have ha10 : a1 ≠ 0 := ha1.ne'
  have hkj : (k : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨hlo, -⟩ := hYprod j hjd
  have hP := mul_pos (hYpos j hjd) (hYpos (j + 1) (by omega))
  rw [hustep j hjd, abs_div, abs_of_pos hP]
  calc |W j| / (Y j * Y (j + 1)) ≤ a2 * G / (j : ℝ) ^ s / j / (a1 ^ 2 * (j : ℝ) ^ 3) :=
        div_le_div₀ (div_nonneg (div_nonneg hB (by positivity)) (by positivity)) (hWbd j hjd)
          (mul_pos (pow_pos ha1 2) (pow_pos (by linarith) 3)) hlo
    _ = 4 * (a2 * G) / a1 ^ 2 / (4 * ((j : ℝ) ^ (s + 2) * (j : ℝ) ^ 2)) := by
        field_simp
        ring
    _ ≤ 4 * (a2 * G) / a1 ^ 2 / ((k : ℝ) ^ (s + 2) * ((j : ℝ) + 1) ^ 2) := by
        apply div_le_div_of_nonneg_left (div_nonneg (by linarith) (sq_nonneg _))
          (mul_pos (pow_pos (by linarith) _) (by positivity))
        calc (k : ℝ) ^ (s + 2) * ((j : ℝ) + 1) ^ 2 ≤ (j : ℝ) ^ (s + 2) * (4 * (j : ℝ) ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) hkj _) (by nlinarith) (by positivity)
                (by positivity)
          _ = _ := by ring
    _ = _ := by rw [div_div, div_div, mul_assoc]

/-- Converting the bound on `u_d = e_d/Y_d` into the final bound on `e_d`. -/
private lemma stab_final {Y e u : ℕ → ℝ} {a1 a2 G : ℝ} {s d : ℕ} (ha1 : 0 < a1)
    (hB : 0 ≤ a2 * G) (hd1 : (1 : ℝ) ≤ d) (hYd : 0 < Y d)
    (hYhi : Y d ≤ a2 * ((d : ℝ) * Real.sqrt d)) (hu : u d = e d / Y d)
    (hub : |u d| ≤ 4 * (a2 * G) / (a1 ^ 2 * (d : ℝ) ^ (s + 2)) / d) :
    |e d| ≤ 4 * a2 * (a2 * G) / a1 ^ 2 * Real.sqrt d / (d : ℝ) ^ (s + 2) := by
  have hd0' : (d : ℝ) ≠ 0 := by positivity
  have ha10 : a1 ≠ 0 := ha1.ne'
  have hed : e d = u d * Y d := by rw [hu, div_mul_cancel₀ _ hYd.ne']
  rw [hed, abs_mul, abs_of_pos hYd]
  calc |u d| * Y d ≤ 4 * (a2 * G) / (a1 ^ 2 * (d : ℝ) ^ (s + 2)) / d *
        (a2 * ((d : ℝ) * Real.sqrt d)) :=
        mul_le_mul hub hYhi hYd.le
          (div_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity))
    _ = 4 * a2 * (a2 * G) / a1 ^ 2 * Real.sqrt d / (d : ℝ) ^ (s + 2) := by
        field_simp

/-- **Stability lemma.** -/
theorem stability_bound {Y e g : ℕ → ℝ} {a1 a2 G : ℝ} {d0 σ : ℕ}
    (hd0 : 1 ≤ d0) (ha1 : 0 < a1) (hσ : 4 ≤ σ)
    (hYlo : ∀ d ≥ d0, a1 * ((d : ℝ) * Real.sqrt d) ≤ Y d)
    (hYhi : ∀ d ≥ d0, Y d ≤ a2 * ((d : ℝ) * Real.sqrt d))
    (hY : ∀ d ≥ d0, Y (d + 1) = (2 + 3 / (4 * (d : ℝ) ^ 2)) * Y d - Y (d - 1))
    (he : ∀ d ≥ d0, e (d + 1) = (2 + 3 / (4 * (d : ℝ) ^ 2)) * e d - e (d - 1) + g d)
    (hg : ∀ d ≥ d0, |g d| ≤ G / (d : ℝ) ^ σ)
    (hlim : Tendsto (fun d : ℕ ↦ Real.sqrt d * e d) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ d : ℕ in atTop, |e d| ≤ C * Real.sqrt d / (d : ℝ) ^ (σ - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, σ = s + 4 := ⟨σ - 4, by omega⟩
  rw [show s + 4 - 2 = s + 2 by omega]
  have hcast1 : ∀ d ≥ d0, (1 : ℝ) ≤ d := fun d hd ↦ by exact_mod_cast le_trans hd0 hd
  have hYpos : ∀ d ≥ d0, 0 < Y d := fun d hd ↦ by
    have := hcast1 d hd
    exact lt_of_lt_of_le (mul_pos ha1 (mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))))
      (hYlo d hd)
  obtain ⟨ha2, hG⟩ := stab_consts hd0 ha1 hYlo hYhi hg
  have hB : 0 ≤ a2 * G := mul_nonneg ha2.le hG
  have hYprod := fun j (hj : j ≥ d0) ↦ stab_Yprod ha1 ha2 hYlo hYhi hYpos hj
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ d, W d = Y d * e (d + 1) - Y (d + 1) * e d :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ d, u d = e d / Y d := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨hWstep, hustep⟩ := stab_casoratian hY he hYpos hW hu
  have hWtele : ∀ k ≥ d0, ∀ n, |W (n + k) - W k| ≤ a2 * G / (k : ℝ) ^ s / k := fun k hk ↦
    stab_tele W _ k (le_trans hd0 hk) fun _ hj ↦ stab_Wj hd0 ha2 hG hYpos hYhi hg hWstep hk hj
  have hu_t : ∀ d ≥ d0, (d : ℝ) ^ 2 * |u d| ≤ |Real.sqrt d * e d| / a1 := fun d hd ↦
    stab_u_t ha1 (hYpos d hd) (hYlo d hd) (hu d)
  have ht : Tendsto (fun d : ℕ ↦ |Real.sqrt d * e d| / a1) atTop (𝓝 0) := by
    have := hlim.abs.div_const a1
    rwa [abs_zero, zero_div] at this
  have hulim : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop d0] with d hd
    rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (hcast1 d hd))).trans (hu_t d hd)
  have hWlim := stab_W_tendsto hd0 ha1 ha2 hB hYpos hYprod hustep hWtele hu_t ht
  have hWbd : ∀ k ≥ d0, |W k| ≤ a2 * G / (k : ℝ) ^ s / k :=
    fun k hk ↦ stab_lim_bound W _ k hWlim (hWtele k hk)
  refine ⟨4 * a2 * (a2 * G) / a1 ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop d0] with d hd
  have hub := stab_lim_bound u _ d hulim (stab_tele u _ d (le_trans hd0 hd)
    fun _ hj ↦ stab_uj hd0 ha1 hB hYpos hYprod hustep hWbd hd hj)
  exact stab_final ha1 hB (hcast1 d hd) (hYpos d hd) (hYhi d hd) (hu d) hub

end Papers.arxiv_2609_07802
