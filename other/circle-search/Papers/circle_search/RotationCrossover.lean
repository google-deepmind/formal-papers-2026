module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Papers.circle_search.RotationCrossover1

/-!
# RotationCrossover

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Filter
open CircleMultiRound
open RotationSearch

namespace RotationCrossover

/-! ## Upper Bound for Equation `(cross)` -/

private lemma crossover_upper_choose_b {p q M : ℕ} {αN c t B δ₁ ξ : ℝ}
    (hq3 : 3 ≤ q) (hcop : Nat.Coprime p q) (hq_odd : Odd q)
    (hc0 : 0 ≤ c) (ht : 0 < t) (hB_pos : 0 < B) (hirrN : Irrational αN)
    (htc : t * c ≤ 1 / (2 * (q : ℝ)))
    (hδ₁_pos : 0 < δ₁) (hδ₁_le_17 : δ₁ ≤ 1 / 7) (hξ_le : ξ ≤ δ₁ / (2 * t))
    (hBerr_dist : |B * |αN - (p : ℝ) / (q : ℝ)| - c| < ξ)
    (herr_lt_c1B : |αN - (p : ℝ) / (q : ℝ)| < (c + 1) / B)
    (hB_ge_d1 : 2 * ((q : ℝ) + 1) * (c + 1) / δ₁ + 1 ≤ B)
    (htB_le_M : t * B ≤ (M : ℝ)) (hM_lt : (M : ℝ) < t * B + 1) :
    ∃ b : ℕ, M ≤ b ∧ b < M + q ∧
      max (Int.fract ((b : ℝ) * αN)) (1 - Int.fract ((b : ℝ) * αN)) ≤
        (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) - t * c + δ₁ := by
  rcases hq_odd with ⟨k_q, hq_eq⟩
  have hq : 0 < q := by omega
  have hq_odd' : Odd q := ⟨k_q, hq_eq⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set A : ℝ := (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)
  set pq : ℝ := (p : ℝ) / (q : ℝ)
  have hA_sub : A - 1 / 2 = 1 / (2 * (q : ℝ)) := odd_A_sub_half hq_odd'
  have hA_le_23 : A ≤ 2 / 3 := by
    have hR : 3 * (((q + 1) / 2 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
      exact_mod_cast (show 3 * ((q + 1) / 2) ≤ 2 * q by omega)
    have hmul : (3 * (q : ℝ)) * A ≤ (3 * (q : ℝ)) * (2 / 3) := by
      have hl : (3 * (q : ℝ)) * A = 3 * (((q + 1) / 2 : ℕ) : ℝ) := by
        dsimp only [A]; field_simp [ne_of_gt hqpos]
      have hr' : (3 * (q : ℝ)) * (2 / 3) = 2 * (q : ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  have htc_nn : 0 ≤ t * c := mul_nonneg (le_of_lt ht) hc0
  have hAtc_ge_half : 1 / 2 ≤ A - t * c := by linarith
  have hAtc_le_23 : A - t * c ≤ 2 / 3 := by linarith
  have h1Atc_ge_13 : 1 / 3 ≤ 1 - A + t * c := by linarith
  have h1Atc_le_half : 1 - A + t * c ≤ 1 / 2 := by linarith
  have hα_ne_pq : αN ≠ pq := fun heq =>
    hirrN ⟨(p : ℚ) / (q : ℚ), by push_cast; exact heq.symm⟩
  have herr_for_b : ∀ b : ℕ, M ≤ b → b < M + q → |(b : ℝ) * |αN - pq| - t * c| < δ₁ := by
    intro b hMb hbM
    have hrb_nn : 0 ≤ (b : ℝ) - t * B := by
      have : (M : ℝ) ≤ (b : ℝ) := by exact_mod_cast hMb
      linarith
    have hrb_lt : (b : ℝ) - t * B < (q : ℝ) + 1 := by
      have : (b : ℝ) < (M : ℝ) + (q : ℝ) := by exact_mod_cast hbM
      linarith
    have hsplit : (b : ℝ) * |αN - pq| - t * c =
        t * (B * |αN - pq| - c) + ((b : ℝ) - t * B) * |αN - pq| := by ring
    rw [hsplit]
    have htri := abs_add_le (t * (B * |αN - pq| - c)) (((b : ℝ) - t * B) * |αN - pq|)
    have hpart1 : |t * (B * |αN - pq| - c)| < δ₁ / 2 := by
      rw [abs_mul, abs_of_pos ht]
      have h1 : |B * |αN - pq| - c| < δ₁ / (2 * t) := lt_of_lt_of_le hBerr_dist hξ_le
      have hmul := mul_lt_mul_of_pos_left h1 ht
      have h2t0 : 2 * t ≠ 0 := by linarith
      have heq : t * (δ₁ / (2 * t)) = δ₁ / 2 := by field_simp [ne_of_gt ht, h2t0]
      linarith
    have hpart2 : abs (((b : ℝ) - t * B) * |αN - pq|) < δ₁ / 2 := by
      rw [abs_of_nonneg (mul_nonneg hrb_nn (abs_nonneg _))]
      have h1 : ((b : ℝ) - t * B) * |αN - pq| ≤ ((q : ℝ) + 1) * ((c + 1) / B) := by
        calc ((b : ℝ) - t * B) * |αN - pq|
            ≤ ((q : ℝ) + 1) * |αN - pq| :=
              mul_le_mul_of_nonneg_right (le_of_lt hrb_lt) (abs_nonneg _)
          _ ≤ ((q : ℝ) + 1) * ((c + 1) / B) :=
              mul_le_mul_of_nonneg_left (le_of_lt herr_lt_c1B) (by linarith)
      have h2 : ((q : ℝ) + 1) * ((c + 1) / B) < δ₁ / 2 := by
        have hmul := mul_lt_mul_of_pos_left
          (by linarith : 2 * ((q : ℝ) + 1) * (c + 1) / δ₁ < B) (show 0 < δ₁ / 2 by linarith)
        have heq : (δ₁ / 2) * (2 * ((q : ℝ) + 1) * (c + 1) / δ₁) =
            ((q : ℝ) + 1) * (c + 1) := by field_simp [ne_of_gt hδ₁_pos]
        have h3 : B * (((q : ℝ) + 1) * ((c + 1) / B)) < B * (δ₁ / 2) := by
          have hl : B * (((q : ℝ) + 1) * ((c + 1) / B)) = ((q : ℝ) + 1) * (c + 1) := by
            field_simp [ne_of_gt hB_pos]
          have hr' : B * (δ₁ / 2) = (δ₁ / 2) * B := by ring
          linarith
        exact lt_of_mul_lt_mul_left h3 (le_of_lt hB_pos)
      linarith
    linarith
  rcases lt_or_gt_of_ne hα_ne_pq with hlt_pq | hgt_pq
  · rcases exists_cong_in_window hq hcop M ((q + 1) / 2) (by omega) with ⟨b, hMb, hbM, hb_cong⟩
    refine ⟨b, hMb, hbM, ?_⟩
    have herr := herr_for_b b hMb hbM
    have habs_neg : |αN - pq| = pq - αN := by rw [abs_of_neg (by linarith)]; ring
    set e : ℝ := (b : ℝ) * |αN - pq| - t * c
    have hdiv := Nat.div_add_mod (b * p) q
    rw [hb_cong] at hdiv
    set z : ℤ := ((b * p / q : ℕ) : ℤ)
    have hdecomp : (b : ℝ) * αN = (A - t * c - e) + (z : ℝ) := by
      have hbpR : (q : ℝ) * ((b * p / q : ℕ) : ℝ) + (((q + 1) / 2 : ℕ) : ℝ) =
          (b : ℝ) * (p : ℝ) := by exact_mod_cast hdiv
      have hbpq : (b : ℝ) * pq = A + (z : ℝ) := by
        dsimp only [pq, A, z]
        have hmul : (q : ℝ) * ((b : ℝ) * ((p : ℝ) / (q : ℝ))) =
            (q : ℝ) * ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) + ((b * p / q : ℕ) : ℝ)) := by
          have hl : (q : ℝ) * ((b : ℝ) * ((p : ℝ) / (q : ℝ))) = (b : ℝ) * (p : ℝ) := by
            field_simp [ne_of_gt hqpos]
          have hr' : (q : ℝ) * ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) + ((b * p / q : ℕ) : ℝ)) =
              (q : ℝ) * ((b * p / q : ℕ) : ℝ) + (((q + 1) / 2 : ℕ) : ℝ) := by
            field_simp [ne_of_gt hqpos]; ring
          linarith
        exact mul_left_cancel₀ (ne_of_gt hqpos) (by rw [Int.cast_natCast]; exact hmul)
      have hdist : (b : ℝ) * (pq - αN) = (b : ℝ) * pq - (b : ℝ) * αN := by ring
      dsimp only [e]; rw [habs_neg]; linarith
    rcases abs_lt.mp herr with ⟨hl, hr_lt⟩
    have hf_eq : Int.fract ((b : ℝ) * αN) = A - t * c - e := by
      rw [hdecomp, fract_add_int]; exact fract_eq_self_of_mem (by linarith) (by linarith)
    rw [hf_eq]; exact max_le (by linarith) (by linarith)
  · rcases exists_cong_in_window hq hcop M k_q (by omega) with ⟨b, hMb, hbM, hb_cong⟩
    refine ⟨b, hMb, hbM, ?_⟩
    have herr := herr_for_b b hMb hbM
    have habs_pos : |αN - pq| = αN - pq := abs_of_pos (by linarith)
    set e : ℝ := (b : ℝ) * |αN - pq| - t * c
    have hdiv := Nat.div_add_mod (b * p) q
    rw [hb_cong] at hdiv
    set z : ℤ := ((b * p / q : ℕ) : ℤ)
    have h1A_eq : (k_q : ℝ) / (q : ℝ) = 1 - A := by
      have hsum : (((q + 1) / 2 : ℕ) : ℝ) + (k_q : ℝ) = (q : ℝ) := by
        exact_mod_cast (show (q + 1) / 2 + k_q = q by omega)
      dsimp only [A]
      have hmul : (q : ℝ) * ((k_q : ℝ) / (q : ℝ)) =
          (q : ℝ) * (1 - (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) := by
        have hl : (q : ℝ) * ((k_q : ℝ) / (q : ℝ)) = (k_q : ℝ) := by field_simp [ne_of_gt hqpos]
        have hr' : (q : ℝ) * (1 - (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) =
            (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) := by field_simp [ne_of_gt hqpos]
        linarith
      exact mul_left_cancel₀ (ne_of_gt hqpos) hmul
    have hdecomp : (b : ℝ) * αN = (1 - A + t * c + e) + (z : ℝ) := by
      have hbpR : (q : ℝ) * ((b * p / q : ℕ) : ℝ) + (k_q : ℝ) = (b : ℝ) * (p : ℝ) := by
        exact_mod_cast hdiv
      have hbpq : (b : ℝ) * pq = (1 - A) + (z : ℝ) := by
        rw [← h1A_eq]; dsimp only [pq, z]
        have hmul : (q : ℝ) * ((b : ℝ) * ((p : ℝ) / (q : ℝ))) =
            (q : ℝ) * ((k_q : ℝ) / (q : ℝ) + ((b * p / q : ℕ) : ℝ)) := by
          have hl : (q : ℝ) * ((b : ℝ) * ((p : ℝ) / (q : ℝ))) = (b : ℝ) * (p : ℝ) := by
            field_simp [ne_of_gt hqpos]
          have hr' : (q : ℝ) * ((k_q : ℝ) / (q : ℝ) + ((b * p / q : ℕ) : ℝ)) =
              (q : ℝ) * ((b * p / q : ℕ) : ℝ) + (k_q : ℝ) := by
            field_simp [ne_of_gt hqpos]; ring
          linarith
        exact mul_left_cancel₀ (ne_of_gt hqpos) (by rw [Int.cast_natCast]; exact hmul)
      have hdist : (b : ℝ) * (αN - pq) = (b : ℝ) * αN - (b : ℝ) * pq := by ring
      dsimp only [e]; rw [habs_pos]; linarith
    rcases abs_lt.mp herr with ⟨hl, hr_lt⟩
    have hf_eq : Int.fract ((b : ℝ) * αN) = 1 - A + t * c + e := by
      rw [hdecomp, fract_add_int]; exact fract_eq_self_of_mem (by linarith) (by linarith)
    rw [hf_eq]; exact max_le (by linarith) (by linarith)

private lemma crossover_upper_cov_step {u N b : ℕ} {αN t B α_lo : ℝ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hb_pos : (0 : ℝ) < (b : ℝ))
    (ht : 0 < t) (hB_split : B * B ^ u = (N : ℝ)) (hBu_ge1 : 1 ≤ B ^ u)
    (hα_lo_pos : 0 < α_lo) (hα_gt_lo : α_lo < αN)
    (hB_ge_cov : (3 / t + 3) / α_lo ≤ B) (htB_le_b : t * B ≤ (b : ℝ)) :
    1 ≤ Nat.floor ((N : ℝ) * αN) ∧
      (N : ℝ) / (b : ℝ) ≤ B ^ u / t ∧
      (N + b - 1) / b ≤ Nat.floor ((N : ℝ) * αN) := by
  have hNα_ge_lo : (α_lo * B) * B ^ u ≤ (N : ℝ) * αN := by
    have h1 : (N : ℝ) * α_lo ≤ (N : ℝ) * αN :=
      mul_le_mul_of_nonneg_left (le_of_lt hα_gt_lo) (le_of_lt hN_pos)
    have h2 : (N : ℝ) * α_lo = (α_lo * B) * B ^ u := by rw [← hB_split]; ring
    linarith
  have hαB_ge_cov : 3 / t + 3 ≤ α_lo * B := by
    have hmul := mul_le_mul_of_nonneg_left hB_ge_cov (le_of_lt hα_lo_pos)
    have heq : α_lo * ((3 / t + 3) / α_lo) = 3 / t + 3 := by field_simp [ne_of_gt hα_lo_pos]
    linarith
  have ha_pos : 1 ≤ Nat.floor ((N : ℝ) * αN) := by
    apply one_le_nat_floor_of_one_le
    have h3t : 0 < 3 / t := div_pos (by norm_num) ht
    have h1 : 1 ≤ (α_lo * B) * B ^ u := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ 1 * B ^ u := mul_le_mul_of_nonneg_left hBu_ge1 (by norm_num)
        _ ≤ (α_lo * B) * B ^ u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hNb_le : (N : ℝ) / (b : ℝ) ≤ B ^ u / t := by
    have hmul : (t * (b : ℝ)) * ((N : ℝ) / (b : ℝ)) ≤ (t * (b : ℝ)) * (B ^ u / t) := by
      have h1 : (t * (b : ℝ)) * ((N : ℝ) / (b : ℝ)) = (t * B) * B ^ u := by
        rw [← hB_split]; field_simp [ne_of_gt hb_pos]
      have h2 : (t * (b : ℝ)) * (B ^ u / t) = (b : ℝ) * B ^ u := by field_simp [ne_of_gt ht]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right htB_le_b (by linarith)
    exact le_of_mul_le_mul_left hmul (mul_pos ht hb_pos)
  have hcov_step : (N + b - 1) / b ≤ Nat.floor ((N : ℝ) * αN) := by
    have hdivR : (b : ℝ) * (((N + b - 1) / b : ℕ) : ℝ) ≤ (N : ℝ) + (b : ℝ) := by
      exact_mod_cast (show b * ((N + b - 1) / b) ≤ N + b by
        have := Nat.div_add_mod (N + b - 1) b; omega)
    have hq_le : (((N + b - 1) / b : ℕ) : ℝ) ≤ (N : ℝ) / (b : ℝ) + 1 := by
      have hmul : (b : ℝ) * (((N + b - 1) / b : ℕ) : ℝ) ≤ (b : ℝ) * ((N : ℝ) / (b : ℝ) + 1) := by
        have heq : (b : ℝ) * ((N : ℝ) / (b : ℝ) + 1) = (N : ℝ) + (b : ℝ) := by
          field_simp [ne_of_gt hb_pos]
        linarith
      exact le_of_mul_le_mul_left hmul hb_pos
    have hfl := Nat.lt_floor_add_one ((N : ℝ) * αN)
    have hdiff_ge2 : 2 ≤ α_lo * B - 1 / t := by
      have : 0 < 1 / t := div_pos (by norm_num) ht
      have h31 : 3 / t = 3 * (1 / t) := by ring
      linarith
    have hBu_t : B ^ u / t = (1 / t) * B ^ u := by ring
    have h2_le : 2 ≤ (α_lo * B - 1 / t) * B ^ u := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * B ^ u := mul_le_mul_of_nonneg_left hBu_ge1 (by norm_num)
        _ ≤ (α_lo * B - 1 / t) * B ^ u := mul_le_mul_of_nonneg_right hdiff_ge2 (by linarith)
    have hdist : (α_lo * B - 1 / t) * B ^ u = (α_lo * B) * B ^ u - (1 / t) * B ^ u := by ring
    have hstrict : (((N + b - 1) / b : ℕ) : ℝ) < (Nat.floor ((N : ℝ) * αN) : ℝ) + 1 := by linarith
    have hlt_nat : (N + b - 1) / b < Nat.floor ((N : ℝ) * αN) + 1 := by exact_mod_cast hstrict
    omega
  exact ⟨ha_pos, hNb_le, hcov_step⟩

private lemma crossover_upper_grid_finish {r q N b : ℕ} {αN c t ε B α_lo δ : ℝ}
    (hr : 2 ≤ r) (hN2 : 2 ≤ N) (hb1 : 1 ≤ b) (hbN : b < N)
    (hirrN : Irrational αN) (hα0 : 0 < αN) (hα1 : αN < 1 / 2)
    (ht : 0 < t) (hε : 0 < ε) (hB_pos : 0 < B)
    (hB_split : B * B ^ (r - 1) = (N : ℝ)) (hBu_ge1 : 1 ≤ B ^ (r - 1))
    (hα_lo_pos : 0 < α_lo) (hα_gt_lo : α_lo < αN)
    (ha_pos : 1 ≤ Nat.floor ((N : ℝ) * αN))
    (hcov_step : (N + b - 1) / b ≤ Nat.floor ((N : ℝ) * αN))
    (hg_eq2 : crossoverG q c t = ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) - t * c) / t)
    (hg_pos : 0 < crossoverG q c t)
    (hδ_def : δ = ε / (4 * ((r - 1 : ℕ) : ℝ) * (crossoverG q c t) ^ (1 / ((r - 1 : ℕ) : ℝ))))
    (hδ_pos : 0 < δ)
    (hB_ge_eps : 2 * ((q : ℝ) + 1) / ε + 1 ≤ B)
    (hB_ge_del : (4 / δ + 1) / (crossoverG q c t) ^ (1 / ((r - 1 : ℕ) : ℝ)) ≤ B)
    (hB_ge_a : (crossoverG q c t * (1 + 2 * δ) + 1) / α_lo ≤ B)
    (hb_lt : (b : ℝ) < t * B + (q : ℝ) + 1)
    (hNb_le : (N : ℝ) / (b : ℝ) ≤ B ^ (r - 1) / t)
    (hmax_le : max (Int.fract ((b : ℝ) * αN)) (1 - Int.fract ((b : ℝ) * αN)) ≤
      ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) - t * c) * (1 + δ)) :
    (rotCost r N αN : ℝ) / B < crossoverObj r q c t + ε := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  set A : ℝ := (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)
  set g : ℝ := crossoverG q c t
  set γ : ℝ := g ^ (1 / (u : ℝ))
  have hγ_pos : 0 < γ := rpow_inv_nat_pos hu hg_pos
  have hγ_pow : γ ^ u = g := rpow_inv_nat_pow hu (le_of_lt hg_pos)
  set f : ℝ := Int.fract ((b : ℝ) * αN)
  set M_ideal : ℝ := ((N : ℝ) / (b : ℝ)) * max f (1 - f)
  have hmax_nn : 0 ≤ max f (1 - f) := le_trans (Int.fract_nonneg _) (le_max_left _ _)
  have hM_nn : 0 ≤ M_ideal :=
    mul_nonneg (div_nonneg (le_of_lt hN_pos) (le_of_lt hb_pos)) hmax_nn
  have hM_le : M_ideal ≤ (γ * B) ^ u * (1 + δ) := by
    have hstep1 : M_ideal ≤ (B ^ u / t) * ((A - t * c) * (1 + δ)) := by
      calc M_ideal = ((N : ℝ) / (b : ℝ)) * max f (1 - f) := rfl
        _ ≤ (B ^ u / t) * max f (1 - f) := mul_le_mul_of_nonneg_right hNb_le hmax_nn
        _ ≤ (B ^ u / t) * ((A - t * c) * (1 + δ)) :=
            mul_le_mul_of_nonneg_left hmax_le (div_nonneg (by linarith) (le_of_lt ht))
    have hident : (B ^ u / t) * ((A - t * c) * (1 + δ)) = (γ * B) ^ u * (1 + δ) := by
      rw [mul_pow, hγ_pow, hg_eq2]; field_simp [ne_of_gt ht]
    linarith
  set G : ℕ := Nat.floor M_ideal + 4
  have hγB_ge : 4 / δ + 1 ≤ γ * B := by
    have hmul := mul_le_mul_of_nonneg_left hB_ge_del (le_of_lt hγ_pos)
    have heq : γ * ((4 / δ + 1) / γ) = 4 / δ + 1 := by field_simp [ne_of_gt hγ_pos]
    linarith
  have hγB_ge1 : 1 ≤ γ * B := by have : 0 < 4 / δ := div_pos (by norm_num) hδ_pos; linarith
  have h4_le : 4 ≤ δ * (γ * B) ^ u := by
    have hγBu_ge : γ * B ≤ (γ * B) ^ u := le_pow_self_of_one_le hγB_ge1 hu
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 4 / δ ≤ (γ * B) ^ u) (le_of_lt hδ_pos)
    have heq : δ * (4 / δ) = 4 := by field_simp [ne_of_gt hδ_pos]
    linarith
  have hG_le_real : (G : ℝ) ≤ (γ * B) ^ u * (1 + 2 * δ) := by
    have hfl : (Nat.floor M_ideal : ℝ) ≤ M_ideal := Nat.floor_le hM_nn
    have hGR : (G : ℝ) = (Nat.floor M_ideal : ℝ) + 4 := by dsimp only [G]; push_cast; ring
    have hcomb : (γ * B) ^ u * (1 + δ) + δ * (γ * B) ^ u = (γ * B) ^ u * (1 + 2 * δ) := by ring
    linarith
  have hG_le_a : G ≤ Nat.floor ((N : ℝ) * αN) := by
    have hG_le_gBu : (G : ℝ) ≤ (g * (1 + 2 * δ)) * B ^ u := by
      have heq : (γ * B) ^ u * (1 + 2 * δ) = (g * (1 + 2 * δ)) * B ^ u := by
        rw [mul_pow, hγ_pow]; ring
      linarith
    have hαB_ge : g * (1 + 2 * δ) + 1 ≤ α_lo * B := by
      have hmul := mul_le_mul_of_nonneg_left hB_ge_a (le_of_lt hα_lo_pos)
      have heq : α_lo * ((g * (1 + 2 * δ) + 1) / α_lo) = g * (1 + 2 * δ) + 1 := by
        field_simp [ne_of_gt hα_lo_pos]
      linarith
    have hNα_ge_lo : (α_lo * B) * B ^ u ≤ (N : ℝ) * αN := by
      have h1 : (N : ℝ) * α_lo ≤ (N : ℝ) * αN :=
        mul_le_mul_of_nonneg_left (le_of_lt hα_gt_lo) (le_of_lt hN_pos)
      have h2 : (N : ℝ) * α_lo = (α_lo * B) * B ^ u := by rw [← hB_split]; ring
      linarith
    have hfl := Nat.lt_floor_add_one ((N : ℝ) * αN)
    have h1 : (g * (1 + 2 * δ) + 1) * B ^ u ≤ (α_lo * B) * B ^ u :=
      mul_le_mul_of_nonneg_right hαB_ge (by linarith)
    have hsplit : (g * (1 + 2 * δ)) * B ^ u + B ^ u = (g * (1 + 2 * δ) + 1) * B ^ u := by ring
    have hstrict : (G : ℝ) < (Nat.floor ((N : ℝ) * αN) : ℝ) + 1 := by linarith
    have hlt_nat : G < Nat.floor ((N : ℝ) * αN) + 1 := by exact_mod_cast hstrict
    omega
  set K : ℕ := Nat.floor (γ * B * (1 + 2 * δ))
  have hK_nn : 0 ≤ γ * B * (1 + 2 * δ) :=
    mul_nonneg (mul_nonneg (le_of_lt hγ_pos) (le_of_lt hB_pos)) (by linarith)
  have hK_le : (K : ℝ) ≤ γ * B * (1 + 2 * δ) := Nat.floor_le hK_nn
  have hK1_gt : γ * B * (1 + 2 * δ) < ((K + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (γ * B * (1 + 2 * δ)); push_cast; exact this
  have hG_pow : G ≤ (K + 1) ^ u := by
    have h12_le : 1 + 2 * δ ≤ (1 + 2 * δ) ^ u := le_pow_self_of_one_le (by linarith) hu
    have hR : (G : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ u := by
      calc (G : ℝ) ≤ (γ * B) ^ u * (1 + 2 * δ) := hG_le_real
        _ ≤ (γ * B) ^ u * (1 + 2 * δ) ^ u :=
            mul_le_mul_of_nonneg_left h12_le (pow_nonneg (by linarith) u)
        _ = (γ * B * (1 + 2 * δ)) ^ u := (mul_pow _ _ u).symm
        _ ≤ ((K + 1 : ℕ) : ℝ) ^ u := pow_le_pow_nn hK_nn (le_of_lt hK1_gt) u
    exact_mod_cast hR
  have hcost_le : rotCost r N αN ≤ b + u * K :=
    rotCost_grid_upper (N := N) (r := r) (b := b) (K := K) (α := αN)
      hN2 hr hb1 hbN hirrN hα0 hα1 ha_pos hcov_step hG_le_a hG_pow
  have hcost_R : (rotCost r N αN : ℝ) ≤ (b : ℝ) + (u : ℝ) * (K : ℝ) := by exact_mod_cast hcost_le
  have huK : (u : ℝ) * (K : ℝ) ≤ (u : ℝ) * (γ * B * (1 + 2 * δ)) :=
    mul_le_mul_of_nonneg_left hK_le (le_of_lt hupos)
  have h2uγδ : 2 * (u : ℝ) * γ * δ = ε / 2 := by
    have h4uγ_pos : 0 < 4 * (u : ℝ) * γ := mul_pos (by linarith) hγ_pos
    rw [hδ_def]; field_simp [ne_of_gt hupos, ne_of_gt hγ_pos, ne_of_gt h4uγ_pos]; ring
  have hq_lt : (q : ℝ) + 1 < (ε / 2) * B := by
    have hmul := mul_lt_mul_of_pos_left (by linarith : 2 * ((q : ℝ) + 1) / ε < B)
      (show 0 < ε / 2 by linarith)
    have heq : (ε / 2) * (2 * ((q : ℝ) + 1) / ε) = (q : ℝ) + 1 := by field_simp [ne_of_gt hε]
    linarith
  have hobj_eq : crossoverObj r q c t = t + (u : ℝ) * γ := rfl
  have hnum : (rotCost r N αN : ℝ) < (crossoverObj r q c t + ε) * B := by
    rw [hobj_eq]
    have hcomb : t * B + (u : ℝ) * (γ * B * (1 + 2 * δ)) =
        (t + (u : ℝ) * γ) * B + (2 * (u : ℝ) * γ * δ) * B := by ring
    rw [h2uγδ] at hcomb
    have hrhs : (t + (u : ℝ) * γ) * B + (ε / 2) * B + (ε / 2) * B =
        (t + (u : ℝ) * γ + ε) * B := by ring
    linarith
  exact div_lt_of_lt_mul_right hB_pos hnum

/-- Asymptotic upper bound for Equation `(cross)` at any `t > 0` with `t * c ≤ 1 / (2 * q)`. -/
theorem rotCost_crossover_upper_eventually {r p q : ℕ}
    (hr : 2 ≤ r) (hp : 0 < p) (h2p : 2 * p < q) (hcop : Nat.Coprime p q) (hq_odd : Odd q)
    {c : ℝ} (hc0 : 0 ≤ c)
    {α : ℕ → ℝ}
    (hirr : ∀ᶠ N in atTop, Irrational (α N))
    (hlim : Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds c))
    {t : ℝ} (ht : 0 < t) (htc : t * c ≤ 1 / (2 * (q : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (rotCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) < crossoverObj r q c t + ε := by
  have hq3 : 3 ≤ q := by omega
  have hq : 0 < q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  set A : ℝ := (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)
  have hA_sub : A - 1 / 2 = 1 / (2 * (q : ℝ)) := odd_A_sub_half hq_odd
  have hAtc_ge_half : 1 / 2 ≤ A - t * c := by linarith
  set g : ℝ := crossoverG q c t
  have hg_eq : g = A / t - c := crossoverG_eq_of_tc_le hq_odd ht htc
  have hg_eq2 : g = (A - t * c) / t := by rw [hg_eq]; field_simp [ne_of_gt ht]
  have hg_pos : 0 < g := by rw [hg_eq2]; exact div_pos (by linarith) ht
  set γ : ℝ := g ^ (1 / (u : ℝ))
  have hγ_pos : 0 < γ := rpow_inv_nat_pos hu hg_pos
  set pq : ℝ := (p : ℝ) / (q : ℝ)
  have hpq_pos : 0 < pq := div_pos hppos hqpos
  have hpq_lt_half : pq < 1 / 2 := by
    have h2pR : 2 * (p : ℝ) < (q : ℝ) := by exact_mod_cast h2p
    have hmul : (q : ℝ) * pq < (q : ℝ) * (1 / 2) := by
      have heq : (q : ℝ) * pq = (p : ℝ) := by dsimp only [pq]; field_simp [ne_of_gt hqpos]
      linarith
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hqpos)
  set α_lo : ℝ := pq / 2
  have hα_lo_pos : 0 < α_lo := by dsimp only [α_lo]; linarith
  set δ_slope : ℝ := min (pq / 2) ((1 / 2 - pq) / 2)
  have hδ_slope_pos : 0 < δ_slope := lt_min (by linarith) (by linarith)
  set δ : ℝ := ε / (4 * (u : ℝ) * γ)
  have h4uγ_pos : 0 < 4 * (u : ℝ) * γ := mul_pos (by linarith) hγ_pos
  have hδ_pos : 0 < δ := div_pos hε h4uγ_pos
  set δ₁ : ℝ := min (1 / 7 : ℝ) ((A - t * c) * δ)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (mul_pos (by linarith) hδ_pos)
  set ξ : ℝ := min 1 (δ₁ / (2 * t))
  have hξ_pos : 0 < ξ := lt_min (by norm_num) (div_pos hδ₁_pos (by linarith))
  rcases eventually_atTop.mp hirr with ⟨N_irr, hN_irr⟩
  rcases eventually_slope_dist_lt hlim hξ_pos with ⟨N_lim, hN_lim⟩
  set B₁ : ℝ := max 3 (t + (q : ℝ) + 3)
  set B₂ : ℝ := max ((c + 1) / δ_slope) (2 * ((q : ℝ) + 1) * (c + 1) / δ₁ + 1)
  set B₃ : ℝ := max (2 * ((q : ℝ) + 1) / ε + 1) ((4 / δ + 1) / γ)
  set B₄ : ℝ := max ((3 / t + 3) / α_lo) ((g * (1 + 2 * δ) + 1) / α_lo)
  set B_min : ℝ := max (max B₁ B₂) (max B₃ B₄)
  refine ⟨max (max N_irr N_lim) ((Nat.ceil B_min) ^ r + 2), ?_⟩
  intro N hN
  have hN_ge_irr : N_irr ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge_lim : N_lim ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_ge_pow : (Nat.ceil B_min) ^ r + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hirrN : Irrational (α N) := hN_irr N hN_ge_irr
  set B : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_ge_min : B_min ≤ B := rpow_ge_of_nat_ge (by omega) B_min (by omega)
  have hB_ge_12 : max B₁ B₂ ≤ B := le_trans (le_max_left _ _) hB_ge_min
  have hB_ge_34 : max B₃ B₄ ≤ B := le_trans (le_max_right _ _) hB_ge_min
  have hB_ge_B1 : B₁ ≤ B := le_trans (le_max_left _ _) hB_ge_12
  have hB_ge_B2 : B₂ ≤ B := le_trans (le_max_right _ _) hB_ge_12
  have hB_ge_B3 : B₃ ≤ B := le_trans (le_max_left _ _) hB_ge_34
  have hB_ge_B4 : B₄ ≤ B := le_trans (le_max_right _ _) hB_ge_34
  have hB_ge3 : 3 ≤ B := le_trans (le_max_left _ _) hB_ge_B1
  have hB_getq : t + (q : ℝ) + 3 ≤ B := le_trans (le_max_right _ _) hB_ge_B1
  have hB_ge_sl : (c + 1) / δ_slope ≤ B := le_trans (le_max_left _ _) hB_ge_B2
  have hB_ge_d1 : 2 * ((q : ℝ) + 1) * (c + 1) / δ₁ + 1 ≤ B := le_trans (le_max_right _ _) hB_ge_B2
  have hB_ge_eps : 2 * ((q : ℝ) + 1) / ε + 1 ≤ B := le_trans (le_max_left _ _) hB_ge_B3
  have hB_ge_del : (4 / δ + 1) / γ ≤ B := le_trans (le_max_right _ _) hB_ge_B3
  have hB_ge_cov : (3 / t + 3) / α_lo ≤ B := le_trans (le_max_left _ _) hB_ge_B4
  have hB_ge_a : (g * (1 + 2 * δ) + 1) / α_lo ≤ B := le_trans (le_max_right _ _) hB_ge_B4
  have hB_pos : 0 < B := by linarith
  have hB_pow : B ^ r = (N : ℝ) := rpow_inv_nat_pow (by omega) (le_of_lt hN_pos)
  have hB_split : B * B ^ u = (N : ℝ) := by rw [← pow_succ', hru, hB_pow]
  have hBu_ge_B : B ≤ B ^ u := le_pow_self_of_one_le (by linarith) hu
  have hBu_ge1 : 1 ≤ B ^ u := by linarith
  have hBerr_dist : |B * |α N - pq| - c| < ξ := hN_lim N hN_ge_lim
  have hBerr_lt_c1 : B * |α N - pq| < c + 1 := by
    have h1 : ξ ≤ 1 := min_le_left _ _
    rcases abs_lt.mp hBerr_dist with ⟨_, hr_lt⟩; linarith
  have herr_lt_c1B : |α N - pq| < (c + 1) / B := (lt_div_iff₀ hB_pos).mpr (by
    have hcomm : (c + 1) / B * B = c + 1 := by field_simp [ne_of_gt hB_pos]
    have hcomm2 : B * |α N - pq| = |α N - pq| * B := by ring
    linarith)
  have herr_lt_sl : |α N - pq| < δ_slope := by
    have h1 : (c + 1) / B ≤ δ_slope := by
      have hmul := mul_le_mul_of_nonneg_left hB_ge_sl (le_of_lt hδ_slope_pos)
      have heq : δ_slope * ((c + 1) / δ_slope) = c + 1 := by field_simp [ne_of_gt hδ_slope_pos]
      have h2 : B * ((c + 1) / B) ≤ B * δ_slope := by
        have hl : B * ((c + 1) / B) = c + 1 := by field_simp [ne_of_gt hB_pos]
        have hr' : B * δ_slope = δ_slope * B := by ring
        linarith
      exact le_of_mul_le_mul_left h2 hB_pos
    linarith
  have hα_gt_lo : α_lo < α N := by
    have h1 : |α N - pq| < pq / 2 := lt_of_lt_of_le herr_lt_sl (min_le_left _ _)
    rcases abs_lt.mp h1 with ⟨hl, _⟩; dsimp only [α_lo]; linarith
  have hα0 : 0 < α N := lt_trans hα_lo_pos hα_gt_lo
  have hα1 : α N < 1 / 2 := by
    have h1 : |α N - pq| < (1 / 2 - pq) / 2 := lt_of_lt_of_le herr_lt_sl (min_le_right _ _)
    rcases abs_lt.mp h1 with ⟨_, hr_lt⟩; linarith
  set M : ℕ := Nat.ceil (t * B)
  have htB_le_M : t * B ≤ (M : ℝ) := Nat.le_ceil (t * B)
  have hM_lt : (M : ℝ) < t * B + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (le_of_lt ht) (le_of_lt hB_pos))
  rcases crossover_upper_choose_b hq3 hcop hq_odd hc0 ht hB_pos hirrN htc hδ₁_pos
      (min_le_left _ _) (min_le_right _ _) hBerr_dist herr_lt_c1B hB_ge_d1 htB_le_M hM_lt with
    ⟨b, hMb, hbM, hmax_raw⟩
  have htB_le_b : t * B ≤ (b : ℝ) := le_trans htB_le_M (by exact_mod_cast hMb)
  have hb_lt : (b : ℝ) < t * B + (q : ℝ) + 1 := by
    have : (b : ℝ) < (M : ℝ) + (q : ℝ) := by exact_mod_cast hbM
    linarith
  have hb1 : 1 ≤ b := by
    have htB_pos : 0 < t * B := mul_pos ht hB_pos
    have hM1 : 1 ≤ M := by
      by_contra h0; have hM0 : M = 0 := by omega
      have hle := htB_le_M; rw [hM0] at hle; norm_num at hle; linarith
    omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbN : b < N := by
    have hlt : (b : ℝ) < (N : ℝ) := by
      have h1 : t * B + (q : ℝ) + 1 < B * B := by
        have hprod : 3 * ((q : ℝ) + 3) ≤ B * (B - t) := by
          calc 3 * ((q : ℝ) + 3) ≤ 3 * (B - t) :=
                mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
            _ ≤ B * (B - t) := mul_le_mul_of_nonneg_right hB_ge3 (by linarith)
        have hdist : B * (B - t) = B * B - t * B := by ring
        linarith
      have h2 : B * B ≤ B * B ^ u := mul_le_mul_of_nonneg_left hBu_ge_B (le_of_lt hB_pos)
      linarith
    exact_mod_cast hlt
  rcases crossover_upper_cov_step hN_pos hb_pos ht hB_split hBu_ge1 hα_lo_pos hα_gt_lo
      hB_ge_cov htB_le_b with ⟨ha_pos, hNb_le, hcov_step⟩
  have hmax_le : max (Int.fract ((b : ℝ) * α N)) (1 - Int.fract ((b : ℝ) * α N)) ≤
      (A - t * c) * (1 + δ) := by
    have hδ₁_le : δ₁ ≤ (A - t * c) * δ := min_le_right _ _
    have hdist : (A - t * c) + (A - t * c) * δ = (A - t * c) * (1 + δ) := by ring
    linarith
  exact crossover_upper_grid_finish hr hN2 hb1 hbN hirrN hα0 hα1 ht hε hB_pos hB_split hBu_ge1
    hα_lo_pos hα_gt_lo ha_pos hcov_step hg_eq2 hg_pos rfl hδ_pos hB_ge_eps hB_ge_del hB_ge_a
    hb_lt hNb_le hmax_le

/-! ## Lower Bound for Equation `(cross)` -/

private lemma crossover_lower_cap_bounds {r q N s : ℕ} {αN B α_lo C_ub C_cap : ℝ}
    (hr : 2 ≤ r) (hq : 0 < q) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hB_ge2 : 2 ≤ B) (hB_split : B * B ^ (r - 1) = (N : ℝ)) (hBu_ge1 : 1 ≤ B ^ (r - 1))
    (hα0 : 0 < αN) (hα1 : αN < 1 / 2) (hα_gt_lo : α_lo < αN)
    (hαB_ge : C_cap + 1 ≤ α_lo * B) (hB_geqC : (q : ℝ) * C_cap ≤ B)
    (hC_cap_def : C_cap = (((r - 1 : ℕ) : ℝ) + C_ub) ^ (r - 1))
    (hs_le : (s : ℝ) ≤ C_ub * B) :
    capF (r - 1) s ≤ Nat.floor ((N : ℝ) * αN) ∧
      capF (r - 1) s ≤ N - (Nat.floor ((N : ℝ) * αN) + 1) ∧
      q * capF (r - 1) s ≤ N := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcap_R : (capF u s : ℝ) ≤ C_cap * B ^ u := by
    have hcap_pow : (u : ℝ) ^ u * (capF u s : ℝ) ≤ ((u + s : ℕ) : ℝ) ^ u := by
      exact_mod_cast capF_pow_le hu s
    have hu_pow_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ u := by
      have h1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      simpa using pow_le_pow_nn (by norm_num : (0 : ℝ) ≤ 1) h1 u
    have hus_le : ((u + s : ℕ) : ℝ) ≤ ((u : ℝ) + C_ub) * B := by
      have hu_le_uB : (u : ℝ) ≤ (u : ℝ) * B := by
        calc (u : ℝ) = (u : ℝ) * 1 := (mul_one _).symm
          _ ≤ (u : ℝ) * B := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hupos)
      have hcomb : (u : ℝ) * B + C_ub * B = ((u : ℝ) + C_ub) * B := by ring
      push_cast; linarith
    calc (capF u s : ℝ) = 1 * (capF u s : ℝ) := (one_mul _).symm
      _ ≤ (u : ℝ) ^ u * (capF u s : ℝ) :=
          mul_le_mul_of_nonneg_right hu_pow_ge1 (Nat.cast_nonneg _)
      _ ≤ ((u + s : ℕ) : ℝ) ^ u := hcap_pow
      _ ≤ (((u : ℝ) + C_ub) * B) ^ u := pow_le_pow_nn (Nat.cast_nonneg _) hus_le u
      _ = C_cap * B ^ u := by rw [hC_cap_def, mul_pow]
  have hNα_ge_lo : (α_lo * B) * B ^ u ≤ (N : ℝ) * αN := by
    have h1 : (N : ℝ) * α_lo ≤ (N : ℝ) * αN :=
      mul_le_mul_of_nonneg_left (le_of_lt hα_gt_lo) (le_of_lt hN_pos)
    have h2 : (N : ℝ) * α_lo = (α_lo * B) * B ^ u := by rw [← hB_split]; ring
    linarith
  have hcap_le_a : capF u s ≤ Nat.floor ((N : ℝ) * αN) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) * αN)
    have h1 : (C_cap + 1) * B ^ u ≤ (α_lo * B) * B ^ u :=
      mul_le_mul_of_nonneg_right hαB_ge (by linarith)
    have hdist : C_cap * B ^ u + B ^ u = (C_cap + 1) * B ^ u := by ring
    have hstrict : (capF u s : ℝ) < (Nat.floor ((N : ℝ) * αN) : ℝ) + 1 := by linarith
    have hlt_nat : capF u s < Nat.floor ((N : ℝ) * αN) + 1 := by exact_mod_cast hstrict
    omega
  have h2a1 : 2 * Nat.floor ((N : ℝ) * αN) + 1 ≤ N := by
    have hfl := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_of_lt hα0))
    have hhalf : (N : ℝ) * αN < (N : ℝ) * (1 / 2) := mul_lt_mul_of_pos_left hα1 hN_pos
    have hlt : 2 * (Nat.floor ((N : ℝ) * αN) : ℝ) < (N : ℝ) := by linarith
    have hltN : 2 * Nat.floor ((N : ℝ) * αN) < N := by exact_mod_cast hlt
    omega
  have hqcap_le_N : q * capF u s ≤ N := by
    have hR : ((q * capF u s : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc (q : ℝ) * (capF u s : ℝ) ≤ (q : ℝ) * (C_cap * B ^ u) :=
            mul_le_mul_of_nonneg_left hcap_R (le_of_lt hqpos)
        _ = ((q : ℝ) * C_cap) * B ^ u := by ring
        _ ≤ B * B ^ u := mul_le_mul_of_nonneg_right hB_geqC (by linarith)
        _ = (N : ℝ) := hB_split
    exact_mod_cast hR
  exact ⟨hcap_le_a, by omega, hqcap_le_N⟩

private lemma crossover_lower_h_norm {u p q N b s : ℕ} {αN c B δ_g : ℝ}
    (hq : 0 < q) (hN_pos : (0 : ℝ) < (N : ℝ)) (hb_pos : (0 : ℝ) < (b : ℝ))
    (hB_pos : 0 < B) (hB_split : B * B ^ u = (N : ℝ))
    (hBu_ge_B : B ≤ B ^ u) (hBu_pos : 0 < B ^ u)
    (hδ_g_pos : 0 < δ_g)
    (hBerr_lt_dg : B * |αN - (p : ℝ) / (q : ℝ)| < c + δ_g / 2)
    (hB_ge_dg : 2 * (1 + (q : ℝ)) / δ_g + 1 ≤ B)
    (hbasic : N ≤ 2 * b * capF u s)
    (hproj : N * ((q + 1) / 2) ≤
      b * (q * capF u s + (Nat.ceil ((q : ℝ) * (N : ℝ) * |αN - (p : ℝ) / (q : ℝ)|) + q))) :
    crossoverG q c ((b : ℝ) / B) - δ_g ≤ (capF u s : ℝ) / B ^ u := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set m : ℕ := (q + 1) / 2
  set A : ℝ := (m : ℝ) / (q : ℝ)
  set pq : ℝ := (p : ℝ) / (q : ℝ)
  set tN : ℝ := (b : ℝ) / B
  set h_norm : ℝ := (capF u s : ℝ) / B ^ u
  set E : ℕ := Nat.ceil ((q : ℝ) * (N : ℝ) * |αN - pq|) + q
  have h_ge_half : 1 / (2 * tN) ≤ h_norm := by
    have hbasicR : (N : ℝ) ≤ 2 * (b : ℝ) * (capF u s : ℝ) := by exact_mod_cast hbasic
    have hmul : (2 * (b : ℝ) * B ^ u) * (1 / (2 * tN)) ≤ (2 * (b : ℝ) * B ^ u) * h_norm := by
      have h2tN0 : 2 * ((b : ℝ) / B) ≠ 0 :=
        ne_of_gt (mul_pos (by norm_num) (div_pos hb_pos hB_pos))
      have hl : (2 * (b : ℝ) * B ^ u) * (1 / (2 * tN)) = (N : ℝ) := by
        dsimp only [tN]; rw [← hB_split]
        field_simp [ne_of_gt hb_pos, ne_of_gt hB_pos, h2tN0]
      have hr' : (2 * (b : ℝ) * B ^ u) * h_norm = 2 * (b : ℝ) * (capF u s : ℝ) := by
        dsimp only [h_norm]; field_simp [ne_of_gt hBu_pos]
      linarith
    exact le_of_mul_le_mul_left hmul (mul_pos (by linarith) hBu_pos)
  have hE_norm_lt : (E : ℝ) / ((q : ℝ) * B ^ u) < c + δ_g := by
    have hnn : 0 ≤ (q : ℝ) * (N : ℝ) * |αN - pq| :=
      mul_nonneg (mul_nonneg (le_of_lt hqpos) (le_of_lt hN_pos)) (abs_nonneg _)
    have hceil := Nat.ceil_lt_add_one hnn
    have hER : (E : ℝ) = (Nat.ceil ((q : ℝ) * (N : ℝ) * |αN - pq|) : ℝ) + (q : ℝ) := by
      dsimp only [E]; push_cast; ring
    have hE_lt : (E : ℝ) < (q : ℝ) * (N : ℝ) * |αN - pq| + (1 + (q : ℝ)) := by linarith
    have h1q_lt : (1 + (q : ℝ)) < (δ_g / 2) * ((q : ℝ) * B ^ u) := by
      have hmul := mul_lt_mul_of_pos_left
        (by linarith : 2 * (1 + (q : ℝ)) / δ_g < B ^ u) (show 0 < δ_g / 2 by linarith)
      have heq : (δ_g / 2) * (2 * (1 + (q : ℝ)) / δ_g) = 1 + (q : ℝ) := by
        field_simp [ne_of_gt hδ_g_pos]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      have h2 : (δ_g / 2) * B ^ u ≤ (δ_g / 2) * ((q : ℝ) * B ^ u) := by
        have h3 : B ^ u ≤ (q : ℝ) * B ^ u := by
          calc B ^ u = 1 * B ^ u := (one_mul _).symm
            _ ≤ (q : ℝ) * B ^ u := mul_le_mul_of_nonneg_right hq1 (le_of_lt hBu_pos)
        exact mul_le_mul_of_nonneg_left h3 (by linarith)
      linarith
    have hfirst_lt : (q : ℝ) * (N : ℝ) * |αN - pq| < (c + δ_g / 2) * ((q : ℝ) * B ^ u) := by
      have hrearr : (q : ℝ) * (N : ℝ) * |αN - pq| = ((q : ℝ) * B ^ u) * (B * |αN - pq|) := by
        rw [← hB_split]; ring
      rw [hrearr]
      have hmul := mul_lt_mul_of_pos_left hBerr_lt_dg (mul_pos hqpos hBu_pos)
      have hcomm : ((q : ℝ) * B ^ u) * (c + δ_g / 2) = (c + δ_g / 2) * ((q : ℝ) * B ^ u) := by ring
      linarith
    have hE_num : (E : ℝ) < (c + δ_g) * ((q : ℝ) * B ^ u) := by
      have hdist : (c + δ_g / 2) * ((q : ℝ) * B ^ u) + (δ_g / 2) * ((q : ℝ) * B ^ u) =
          (c + δ_g) * ((q : ℝ) * B ^ u) := by ring
      linarith
    exact div_lt_of_lt_mul_right (mul_pos hqpos hBu_pos) hE_num
  have h_ge_proj : A / tN - c - δ_g ≤ h_norm := by
    have hprojR : (N : ℝ) * (m : ℝ) ≤ (b : ℝ) * ((q : ℝ) * (capF u s : ℝ) + (E : ℝ)) := by
      exact_mod_cast hproj
    have hqBu_pos : 0 < (q : ℝ) * B ^ u := mul_pos hqpos hBu_pos
    have hmul : ((b : ℝ) * ((q : ℝ) * B ^ u)) * (A / tN - (E : ℝ) / ((q : ℝ) * B ^ u)) ≤
        ((b : ℝ) * ((q : ℝ) * B ^ u)) * h_norm := by
      have hl : ((b : ℝ) * ((q : ℝ) * B ^ u)) * (A / tN - (E : ℝ) / ((q : ℝ) * B ^ u)) =
          (N : ℝ) * (m : ℝ) - (b : ℝ) * (E : ℝ) := by
        have hbB0 : (b : ℝ) / B ≠ 0 := ne_of_gt (div_pos hb_pos hB_pos)
        dsimp only [A, tN]; rw [← hB_split]
        field_simp [ne_of_gt hb_pos, ne_of_gt hB_pos, ne_of_gt hqpos, ne_of_gt hBu_pos,
          ne_of_gt hqBu_pos, hbB0]
      have hr' : ((b : ℝ) * ((q : ℝ) * B ^ u)) * h_norm =
          (b : ℝ) * ((q : ℝ) * (capF u s : ℝ)) := by
        dsimp only [h_norm]; field_simp [ne_of_gt hBu_pos]
      have hdist : (b : ℝ) * ((q : ℝ) * (capF u s : ℝ) + (E : ℝ)) =
          (b : ℝ) * ((q : ℝ) * (capF u s : ℝ)) + (b : ℝ) * (E : ℝ) := by ring
      linarith
    have h1 : A / tN - (E : ℝ) / ((q : ℝ) * B ^ u) ≤ h_norm :=
      le_of_mul_le_mul_left hmul (mul_pos hb_pos hqBu_pos)
    linarith
  have hmax : crossoverG q c tN ≤ h_norm + δ_g := by
    change max (1 / (2 * tN)) (A / tN - c) ≤ h_norm + δ_g
    exact max_le (by linarith) (by linarith)
  linarith

private lemma crossover_lower_obj_finish {r q N b s : ℕ} {αN c t_star ε B C_ub θ δ_g : ℝ}
    (hr : 2 ≤ r) (hb_pos : (0 : ℝ) < (b : ℝ)) (hB_pos : 0 < B) (hBu_pos : 0 < B ^ (r - 1))
    (hε : 0 < ε) (hM_opt_pos : 0 < crossoverObj r q c t_star)
    (hC_ub_pos : 0 < C_ub) (hθ_pos : 0 < θ) (hθ_le_half : θ ≤ 1 / 2)
    (hθ_le_eps : θ ≤ ε / (2 * crossoverObj r q c t_star))
    (hδ_g_def : δ_g = θ / (2 * C_ub))
    (hB_ge_eps : 2 * (r : ℝ) / ε + 1 ≤ B)
    (hmin : ∀ t : ℝ, 0 < t → crossoverObj r q c t_star ≤ crossoverObj r q c t)
    (hbs : b + s = rotCost r N αN)
    (htN_le_Cub : (b : ℝ) / B ≤ C_ub)
    (hgN_sub_le : crossoverG q c ((b : ℝ) / B) - δ_g ≤ (capF (r - 1) s : ℝ) / B ^ (r - 1)) :
    crossoverObj r q c t_star - ε < (rotCost r N αN : ℝ) / B := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  set M_opt : ℝ := crossoverObj r q c t_star
  set tN : ℝ := (b : ℝ) / B
  have htN_pos : 0 < tN := div_pos hb_pos hB_pos
  set h_norm : ℝ := (capF u s : ℝ) / B ^ u
  set gN : ℝ := crossoverG q c tN
  have hgN_ge : 1 / (2 * C_ub) ≤ gN := by
    have h1 : 1 / (2 * C_ub) ≤ 1 / (2 * tN) := by
      have hmul : (2 * tN * (2 * C_ub)) * (1 / (2 * C_ub)) ≤
          (2 * tN * (2 * C_ub)) * (1 / (2 * tN)) := by
        have h2C0 : 2 * C_ub ≠ 0 := by linarith
        have h2t0 : 2 * tN ≠ 0 := by linarith
        have hl : (2 * tN * (2 * C_ub)) * (1 / (2 * C_ub)) = 2 * tN := by
          field_simp [ne_of_gt hC_ub_pos, h2C0]
        have hr' : (2 * tN * (2 * C_ub)) * (1 / (2 * tN)) = 2 * C_ub := by
          field_simp [ne_of_gt htN_pos, h2t0]
        linarith
      exact le_of_mul_le_mul_left hmul (mul_pos (by linarith) (by linarith))
    exact le_trans h1 (le_max_left _ _)
  have hgN_pos : 0 < gN := lt_of_lt_of_le (div_pos (by norm_num) (by linarith)) hgN_ge
  have hgN_scaled : gN * (1 - θ) ≤ gN - δ_g := by
    have hδ_le : δ_g ≤ θ * gN := by
      have hmul := mul_le_mul_of_nonneg_left hgN_ge (le_of_lt hθ_pos)
      have heq : θ * (1 / (2 * C_ub)) = δ_g := by
        rw [hδ_g_def]; have h2C0 : 2 * C_ub ≠ 0 := by linarith
        field_simp [ne_of_gt hC_ub_pos, h2C0]
      linarith
    have hdist : gN * (1 - θ) = gN - θ * gN := by ring
    linarith
  have h1θ_nn : 0 ≤ 1 - θ := by linarith
  have h1θ_rpow : 1 - θ ≤ (1 - θ) ^ (1 / (u : ℝ)) :=
    self_le_rpow_inv_of_mem_Icc hu h1θ_nn (by linarith)
  have hroot_lb : (1 - θ) * gN ^ (1 / (u : ℝ)) ≤ h_norm ^ (1 / (u : ℝ)) := by
    have h1 : (gN * (1 - θ)) ^ (1 / (u : ℝ)) ≤ h_norm ^ (1 / (u : ℝ)) :=
      rpow_inv_nat_mono hu (mul_nonneg (le_of_lt hgN_pos) h1θ_nn) (le_trans hgN_scaled hgN_sub_le)
    rw [rpow_inv_nat_mul hu (le_of_lt hgN_pos) h1θ_nn] at h1
    have h2 : (1 - θ) * gN ^ (1 / (u : ℝ)) ≤ gN ^ (1 / (u : ℝ)) * (1 - θ) ^ (1 / (u : ℝ)) := by
      have hmul :=
        mul_le_mul_of_nonneg_left h1θ_rpow (Real.rpow_nonneg (le_of_lt hgN_pos) (1 / (u : ℝ)))
      have hcomm : gN ^ (1 / (u : ℝ)) * (1 - θ) = (1 - θ) * gN ^ (1 / (u : ℝ)) := by ring
      linarith
    exact le_trans h2 h1
  have hs_lb : (u : ℝ) * h_norm ^ (1 / (u : ℝ)) - (u : ℝ) / B ≤ (s : ℝ) / B := by
    have hcap_pow : (u : ℝ) ^ u * (capF u s : ℝ) ≤ ((u + s : ℕ) : ℝ) ^ u := by
      exact_mod_cast capF_pow_le hu s
    have hpow_le : ((u : ℝ) * B * h_norm ^ (1 / (u : ℝ))) ^ u ≤ ((u : ℝ) + (s : ℝ)) ^ u := by
      have hhn_nn : 0 ≤ h_norm := div_nonneg (Nat.cast_nonneg _) (le_of_lt hBu_pos)
      rw [mul_pow, mul_pow, rpow_inv_nat_pow hu hhn_nn]
      have hl : (u : ℝ) ^ u * B ^ u * h_norm = (u : ℝ) ^ u * (capF u s : ℝ) := by
        dsimp only [h_norm]; field_simp [ne_of_gt hBu_pos]
      rw [hl]; push_cast at hcap_pow; exact hcap_pow
    have hlin : (u : ℝ) * B * h_norm ^ (1 / (u : ℝ)) ≤ (u : ℝ) + (s : ℝ) :=
      le_of_pow_le_pow_nn hu
        (mul_nonneg (mul_nonneg (le_of_lt hupos) (le_of_lt hB_pos))
          (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hBu_pos)) _))
        (by have := Nat.cast_nonneg (α := ℝ) s; linarith) hpow_le
    have hmul : B * ((u : ℝ) * h_norm ^ (1 / (u : ℝ)) - (u : ℝ) / B) ≤ B * ((s : ℝ) / B) := by
      have hl : B * ((u : ℝ) * h_norm ^ (1 / (u : ℝ)) - (u : ℝ) / B) =
          (u : ℝ) * B * h_norm ^ (1 / (u : ℝ)) - (u : ℝ) := by
        field_simp [ne_of_gt hB_pos]
      have hr' : B * ((s : ℝ) / B) = (s : ℝ) := by field_simp [ne_of_gt hB_pos]
      linarith
    exact le_of_mul_le_mul_left hmul hB_pos
  have hobj_lb : M_opt - ε / 2 ≤ tN + (u : ℝ) * h_norm ^ (1 / (u : ℝ)) := by
    have hopt : M_opt ≤ tN + (u : ℝ) * gN ^ (1 / (u : ℝ)) := hmin tN htN_pos
    have htN_sc : (1 - θ) * tN ≤ tN := by
      simpa using mul_le_mul_of_nonneg_right (show 1 - θ ≤ 1 by linarith) (le_of_lt htN_pos)
    have hu_sc : (1 - θ) * ((u : ℝ) * gN ^ (1 / (u : ℝ))) ≤ (u : ℝ) * h_norm ^ (1 / (u : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hroot_lb (le_of_lt hupos)
      have hassoc : (1 - θ) * ((u : ℝ) * gN ^ (1 / (u : ℝ))) =
          (u : ℝ) * ((1 - θ) * gN ^ (1 / (u : ℝ))) := by ring
      linarith
    have h1θ_opt : (1 - θ) * M_opt ≤ (1 - θ) * (tN + (u : ℝ) * gN ^ (1 / (u : ℝ))) :=
      mul_le_mul_of_nonneg_left hopt h1θ_nn
    have hdist1 : (1 - θ) * (tN + (u : ℝ) * gN ^ (1 / (u : ℝ))) =
        (1 - θ) * tN + (1 - θ) * ((u : ℝ) * gN ^ (1 / (u : ℝ))) := by ring
    have hθM : θ * M_opt ≤ ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hθ_le_eps (le_of_lt hM_opt_pos)
      have h2M0 : 2 * M_opt ≠ 0 := by linarith
      have heq : M_opt * (ε / (2 * M_opt)) = ε / 2 := by field_simp [ne_of_gt hM_opt_pos, h2M0]
      have hcomm : M_opt * θ = θ * M_opt := by ring
      linarith
    have hdist2 : (1 - θ) * M_opt = M_opt - θ * M_opt := by ring
    linarith
  have huB_lt : (u : ℝ) / B < ε / 2 := by
    have hu_le_r : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show u ≤ r by omega)
    have hmul := mul_lt_mul_of_pos_left (by linarith : 2 * (r : ℝ) / ε < B)
      (show 0 < ε / 2 by linarith)
    have heq : (ε / 2) * (2 * (r : ℝ) / ε) = (r : ℝ) := by field_simp [ne_of_gt hε]
    exact div_lt_of_lt_mul_right hB_pos (by linarith)
  have hsum_eq : tN + (s : ℝ) / B = (rotCost r N αN : ℝ) / B := by
    have hbsR : (b : ℝ) + (s : ℝ) = (rotCost r N αN : ℝ) := by exact_mod_cast hbs
    dsimp only [tN]; rw [← add_div, hbsR]
  linarith

/-- Asymptotic lower bound for Equation `(cross)` against any global minimizer `t_star > 0`
    with `t_star * c ≤ 1 / (2 * q)`. -/
theorem rotCost_crossover_lower_eventually {r p q : ℕ}
    (hr : 2 ≤ r) (hp : 0 < p) (h2p : 2 * p < q) (hcop : Nat.Coprime p q) (hq_odd : Odd q)
    {c : ℝ} (hc0 : 0 ≤ c)
    {α : ℕ → ℝ}
    (hirr : ∀ᶠ N in atTop, Irrational (α N))
    (hlim : Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds c))
    {t_star : ℝ} (ht_star : 0 < t_star) (ht_star_c : t_star * c ≤ 1 / (2 * (q : ℝ)))
    (hmin : ∀ t : ℝ, 0 < t → crossoverObj r q c t_star ≤ crossoverObj r q c t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      crossoverObj r q c t_star - ε <
        (rotCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) := by
  have hq3 : 3 ≤ q := by omega
  have hq : 0 < q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  set M_opt : ℝ := crossoverObj r q c t_star
  have hM_opt_pos : 0 < M_opt := by
    dsimp only [M_opt, crossoverObj]
    have hg_nn : 0 ≤ crossoverG q c t_star :=
      le_trans (div_nonneg (by norm_num) (by linarith)) (le_max_left _ _)
    have h2 : 0 ≤ ((r - 1 : ℕ) : ℝ) * (crossoverG q c t_star) ^ (1 / ((r - 1 : ℕ) : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hg_nn _)
    linarith
  rcases rotCost_crossover_upper_eventually hr hp h2p hcop hq_odd hc0 hirr hlim
    ht_star ht_star_c (show (0 : ℝ) < 1 by norm_num) with ⟨N_up, hN_up⟩
  set C_ub : ℝ := M_opt + 1
  have hC_ub_pos : 0 < C_ub := by dsimp only [C_ub]; linarith
  set θ : ℝ := min (1 / 2 : ℝ) (ε / (2 * M_opt))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_le_eps : θ ≤ ε / (2 * M_opt) := min_le_right _ _
  set δ_g : ℝ := θ / (2 * C_ub)
  have hδ_g_pos : 0 < δ_g := div_pos hθ_pos (by linarith)
  set pq : ℝ := (p : ℝ) / (q : ℝ)
  have hpq_pos : 0 < pq := div_pos hppos hqpos
  have hpq_lt_half : pq < 1 / 2 := by
    have h2pR : 2 * (p : ℝ) < (q : ℝ) := by exact_mod_cast h2p
    have hmul : (q : ℝ) * pq < (q : ℝ) * (1 / 2) := by
      have heq : (q : ℝ) * pq = (p : ℝ) := by dsimp only [pq]; field_simp [ne_of_gt hqpos]
      linarith
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hqpos)
  set α_lo : ℝ := pq / 2
  have hα_lo_pos : 0 < α_lo := by dsimp only [α_lo]; linarith
  set δ_slope : ℝ := min (pq / 2) ((1 / 2 - pq) / 2)
  have hδ_slope_pos : 0 < δ_slope := lt_min (by linarith) (by linarith)
  set ξ : ℝ := min 1 (δ_g / 2)
  have hξ_pos : 0 < ξ := lt_min (by norm_num) (by linarith)
  rcases eventually_atTop.mp hirr with ⟨N_irr, hN_irr⟩
  rcases eventually_slope_dist_lt hlim hξ_pos with ⟨N_lim, hN_lim⟩
  set C_cap : ℝ := ((u : ℝ) + C_ub) ^ u
  have hC_cap_nn : 0 ≤ C_cap := pow_nonneg (by linarith) u
  set B₁ : ℝ := max 2 ((q : ℝ) * C_cap)
  set B₂ : ℝ := max ((C_cap + 1) / α_lo) ((c + 1) / δ_slope)
  set B₃ : ℝ := max (2 * (1 + (q : ℝ)) / δ_g + 1) (2 * (r : ℝ) / ε + 1)
  set B_min : ℝ := max B₁ (max B₂ B₃)
  refine ⟨max (max N_up (max N_irr N_lim)) ((Nat.ceil B_min) ^ r + 2), ?_⟩
  intro N hN
  have hN_left : max N_up (max N_irr N_lim) ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_up : N_up ≤ N := le_trans (le_max_left _ _) hN_left
  have hN_ge_irr : N_irr ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_left
  have hN_ge_lim : N_lim ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_left
  have hN_ge_pow : (Nat.ceil B_min) ^ r + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hirrN : Irrational (α N) := hN_irr N hN_ge_irr
  set B : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_ge_min : B_min ≤ B := rpow_ge_of_nat_ge (by omega) B_min (by omega)
  have hB_ge_B1 : B₁ ≤ B := le_trans (le_max_left _ _) hB_ge_min
  have hB_ge_B23 : max B₂ B₃ ≤ B := le_trans (le_max_right _ _) hB_ge_min
  have hB_ge_B2 : B₂ ≤ B := le_trans (le_max_left _ _) hB_ge_B23
  have hB_ge_B3 : B₃ ≤ B := le_trans (le_max_right _ _) hB_ge_B23
  have hB_ge2 : 2 ≤ B := le_trans (le_max_left _ _) hB_ge_B1
  have hB_geqC : (q : ℝ) * C_cap ≤ B := le_trans (le_max_right _ _) hB_ge_B1
  have hB_ge_cap : (C_cap + 1) / α_lo ≤ B := le_trans (le_max_left _ _) hB_ge_B2
  have hB_ge_sl : (c + 1) / δ_slope ≤ B := le_trans (le_max_right _ _) hB_ge_B2
  have hB_ge_dg : 2 * (1 + (q : ℝ)) / δ_g + 1 ≤ B := le_trans (le_max_left _ _) hB_ge_B3
  have hB_ge_eps : 2 * (r : ℝ) / ε + 1 ≤ B := le_trans (le_max_right _ _) hB_ge_B3
  have hB_pos : 0 < B := by linarith
  have hB_pow : B ^ r = (N : ℝ) := rpow_inv_nat_pow (by omega) (le_of_lt hN_pos)
  have hB_split : B * B ^ u = (N : ℝ) := by rw [← pow_succ', hru, hB_pow]
  have hBu_ge_B : B ≤ B ^ u := le_pow_self_of_one_le (by linarith) hu
  have hBu_ge1 : 1 ≤ B ^ u := by linarith
  have hBerr_dist : |B * |α N - pq| - c| < ξ := hN_lim N hN_ge_lim
  have hBerr_lt_dg : B * |α N - pq| < c + δ_g / 2 := by
    have h1 : ξ ≤ δ_g / 2 := min_le_right _ _
    rcases abs_lt.mp hBerr_dist with ⟨_, hr_lt⟩; linarith
  have hBerr_lt_c1 : B * |α N - pq| < c + 1 := by
    have h1 : ξ ≤ 1 := min_le_left _ _
    rcases abs_lt.mp hBerr_dist with ⟨_, hr_lt⟩; linarith
  have herr_lt_sl : |α N - pq| < δ_slope := by
    have h1 : |α N - pq| < (c + 1) / B := (lt_div_iff₀ hB_pos).mpr (by
      have heq : (c + 1) / B * B = c + 1 := by field_simp [ne_of_gt hB_pos]
      have hcomm : B * |α N - pq| = |α N - pq| * B := by ring
      linarith)
    have h2 : (c + 1) / B ≤ δ_slope := by
      have hmul := mul_le_mul_of_nonneg_left hB_ge_sl (le_of_lt hδ_slope_pos)
      have heq : δ_slope * ((c + 1) / δ_slope) = c + 1 := by field_simp [ne_of_gt hδ_slope_pos]
      have h3 : B * ((c + 1) / B) ≤ B * δ_slope := by
        have hl : B * ((c + 1) / B) = c + 1 := by field_simp [ne_of_gt hB_pos]
        have hr' : B * δ_slope = δ_slope * B := by ring
        linarith
      exact le_of_mul_le_mul_left h3 hB_pos
    linarith
  have hα_gt_lo : α_lo < α N := by
    have h1 : |α N - pq| < pq / 2 := lt_of_lt_of_le herr_lt_sl (min_le_left _ _)
    rcases abs_lt.mp h1 with ⟨hl, _⟩; dsimp only [α_lo]; linarith
  have hα0 : 0 < α N := lt_trans hα_lo_pos hα_gt_lo
  have hα1 : α N < 1 / 2 := by
    have h1 : |α N - pq| < (1 / 2 - pq) / 2 := lt_of_lt_of_le herr_lt_sl (min_le_right _ _)
    rcases abs_lt.mp h1 with ⟨_, hr_lt⟩; linarith
  have hαB_ge : C_cap + 1 ≤ α_lo * B := by
    have hmul := mul_le_mul_of_nonneg_left hB_ge_cap (le_of_lt hα_lo_pos)
    have heq : α_lo * ((C_cap + 1) / α_lo) = C_cap + 1 := by field_simp [ne_of_gt hα_lo_pos]
    linarith
  have ha_pos : 1 ≤ Nat.floor ((N : ℝ) * α N) := by
    apply one_le_nat_floor_of_one_le
    have hNα_ge_lo : (α_lo * B) * B ^ u ≤ (N : ℝ) * α N := by
      have h1 : (N : ℝ) * α_lo ≤ (N : ℝ) * α N :=
        mul_le_mul_of_nonneg_left (le_of_lt hα_gt_lo) (le_of_lt hN_pos)
      have h2 : (N : ℝ) * α_lo = (α_lo * B) * B ^ u := by rw [← hB_split]; ring
      linarith
    have h1 : 1 ≤ (α_lo * B) * B ^ u := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ 1 * B ^ u := mul_le_mul_of_nonneg_left hBu_ge1 (by norm_num)
        _ ≤ (α_lo * B) * B ^ u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  rcases rotCost_lower_bound (N := N) (r := r) (q := q) (p := p) (α := α N)
    hN2 (by omega) hq hirrN hα0 hα1 ha_pos with ⟨b, s, hb1, hbs, hlb⟩
  have hup : (rotCost r N (α N) : ℝ) / B < C_ub := hN_up N hN_ge_up
  have hcost_ub : (rotCost r N (α N) : ℝ) ≤ C_ub * B :=
    le_of_lt (lt_mul_of_div_lt_right hB_pos hup)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hs_le : (s : ℝ) ≤ C_ub * B := by
    have : (s : ℝ) ≤ (rotCost r N (α N) : ℝ) := by
      exact_mod_cast (show s ≤ rotCost r N (α N) by omega)
    linarith
  have htN_le_Cub : (b : ℝ) / B ≤ C_ub := by
    have hb_le : (b : ℝ) ≤ (rotCost r N (α N) : ℝ) := by
      exact_mod_cast (show b ≤ rotCost r N (α N) by omega)
    have hmul : B * ((b : ℝ) / B) ≤ B * C_ub := by
      have hl : B * ((b : ℝ) / B) = (b : ℝ) := by field_simp [ne_of_gt hB_pos]
      have hr' : B * C_ub = C_ub * B := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hB_pos
  rcases crossover_lower_cap_bounds hr hq hN_pos hB_ge2 hB_split hBu_ge1 hα0 hα1 hα_gt_lo
      hαB_ge hB_geqC rfl hs_le with ⟨hcap_le_a, hcap_le_Na, hqcap_le_N⟩
  have hboth := hlb hcap_le_a hcap_le_Na
  have hgN_sub_le := crossover_lower_h_norm hq hN_pos hb_pos hB_pos hB_split hBu_ge_B
    (by linarith) hδ_g_pos hBerr_lt_dg hB_ge_dg hboth.1 (hboth.2 hqcap_le_N)
  exact crossover_lower_obj_finish hr hb_pos hB_pos (by linarith) hε hM_opt_pos hC_ub_pos
    hθ_pos hθ_le_half hθ_le_eps rfl hB_ge_eps hmin hbs htN_le_Cub hgN_sub_le

/-! ## Main Theorems: Equation `(cross)` -/

/-- **Equation `(cross)` from the manuscript (attained-minimum form)**:
    For fixed `r ≥ 2`, `0 < p`, `2 * p < q`, `gcd(p, q) = 1`, `q` odd,
    `0 ≤ c ≤ 1 / (2 * q * (1/2)^(1/r))`, if `α_N` is eventually irrational and
    `N^(1/r) * |α_N - p/q| → c`, then `crossoverObj r q c` attains its global minimum
    on `(0, ∞)` at some `t_star > 0` and
    `D_r(N, α_N) / N^(1/r) → crossoverObj r q c t_star` as `N → ∞`. -/
theorem rotCost_crossover_limit {r p q : ℕ}
    (hr : 2 ≤ r) (hp : 0 < p) (h2p : 2 * p < q) (hcop : Nat.Coprime p q) (hq_odd : Odd q)
    {c : ℝ} (hc0 : 0 ≤ c) (hc_le : c ≤ 1 / (2 * (q : ℝ) * (1 / 2 : ℝ) ^ (1 / (r : ℝ))))
    {α : ℕ → ℝ}
    (hirr : ∀ᶠ N in atTop, Irrational (α N))
    (hlim : Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds c)) :
    ∃ t_star : ℝ, 0 < t_star ∧
      (∀ t : ℝ, 0 < t → crossoverObj r q c t_star ≤ crossoverObj r q c t) ∧
      Tendsto
        (fun N : ℕ => (rotCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)))
        atTop (nhds (crossoverObj r q c t_star)) := by
  have hq3 : 3 ≤ q := by omega
  rcases exists_crossover_minimizer hr hq3 hq_odd hc0 hc_le with
    ⟨t_star, ht_star, ht_star_c, hmin⟩
  refine ⟨t_star, ht_star, hmin, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases rotCost_crossover_upper_eventually hr hp h2p hcop hq_odd hc0 hirr hlim
    ht_star ht_star_c hε with ⟨N_up, hN_up⟩
  rcases rotCost_crossover_lower_eventually hr hp h2p hcop hq_odd hc0 hirr hlim
    ht_star ht_star_c hmin hε with ⟨N_lo, hN_lo⟩
  refine ⟨max N_up N_lo, ?_⟩
  intro N hN
  rw [Real.dist_eq, abs_lt]
  have h1 := hN_up N (le_trans (le_max_left _ _) hN)
  have h2 := hN_lo N (le_trans (le_max_right _ _) hN)
  constructor <;> linarith

/-- **Equation `(cross)` from the manuscript (`sInf` form)**:
    `D_r(N, α_N) / N^(1/r) → inf_{t > 0} [t + (r - 1) * g_c(t)^(1 / (r - 1))]`. -/
theorem rotCost_crossover_limit_sInf {r p q : ℕ}
    (hr : 2 ≤ r) (hp : 0 < p) (h2p : 2 * p < q) (hcop : Nat.Coprime p q) (hq_odd : Odd q)
    {c : ℝ} (hc0 : 0 ≤ c) (hc_le : c ≤ 1 / (2 * (q : ℝ) * (1 / 2 : ℝ) ^ (1 / (r : ℝ))))
    {α : ℕ → ℝ}
    (hirr : ∀ᶠ N in atTop, Irrational (α N))
    (hlim : Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds c)) :
    Tendsto
      (fun N : ℕ => (rotCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)))
      atTop (nhds (sInf (crossoverObj r q c '' Set.Ioi (0 : ℝ)))) := by
  rcases rotCost_crossover_limit hr hp h2p hcop hq_odd hc0 hc_le hirr hlim with
    ⟨t_star, ht_star, hmin, htend⟩
  have hsInf : sInf (crossoverObj r q c '' Set.Ioi (0 : ℝ)) = crossoverObj r q c t_star := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨crossoverObj r q c t_star, ?_⟩
        rintro y ⟨t, ht, rfl⟩
        exact hmin t ht
      · exact ⟨t_star, ht_star, rfl⟩
    · apply le_csInf
      · exact ⟨crossoverObj r q c t_star, ⟨t_star, ht_star, rfl⟩⟩
      · rintro y ⟨t, ht, rfl⟩
        exact hmin t ht
  rw [hsInf]
  exact htend

end RotationCrossover


end

end Papers.circle_search
