module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Papers.rank2_umans_wang_refutation.Rank3PlaneGeometry
public import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.Rank3ReverseKST
import Papers.rank2_umans_wang_refutation.SharpFiniteLatticePacking
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Classification for Branch B4 (`M₁`) and Nonzero Sliced 4-Way Split

This internal helper module provides the pure finite combinatorial classifications closing the
two deepest branches of the 4-band nested rank-3 super-Chebyshev refutation:

* `Papers.rank2_umans_wang_refutation.primDir_sum_deg_le_nat`: sharp degree-sum bound
  `∑ d ∈ D, deg_P(d) ≤ |P| * (2 + 8 * (A * B_y) / p_min)` over `D ⊆ nonAxisPrimDirs A B_y`.
* `Papers.rank2_umans_wang_refutation.eventually_scaledPrimeBand_divisors_le_poly_exp`: prime-band
  divisor cap for `m ≤ C_m * n ^ k * Real.exp (B_e * n ^ α)`.
* `Papers.rank2_umans_wang_refutation.sliced_four_way_pair_classification_nonzero`: nonzero signed
  sliced 4-way classification (with sharp constant `4`) used inside Branch B4 (`M₁_3D`).
* `Papers.rank2_umans_wang_refutation.branch_M1_collinear_classification`: complete finite
  classification of 3D collinear heavy triples `M₁` covering all 7 `q_e > 1` cases, the flat 2D
  box `w.2.2 = 0`, and the shrunken 3D box `M₁_3D`.
* `Papers.rank2_umans_wang_refutation.branch_M2_nonhoriz_classification`: complete finite
  classification of non-horizontal coplanar heavy triples `M₂_nonhoriz` via BAC-CAB, covering
  all 7 `r_e > 1` cases, the 2D dual projection `nonAxisPrimDirs Q₂ Q₁`, and the `L₃`-canceling
  kernel box `nonAxisPrimDirs Q₃ G_max`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 1. Sharp Natural Degree-Sum Bound and Polynomial-Exponential Divisor Cap -/

/-- Direct natural-number degree-sum bound on `D ⊆ nonAxisPrimDirs A B_y`:
`∑ d ∈ D, |{p ∈ P | p ∣ a₁ * d.1 + a₂ * d.2}| ≤ |P| * (2 + 8 * (A * B_y) / p_min)`. -/
theorem primDir_sum_deg_le_nat {A B_y p_min : ℕ} {a₁ a₂ : ℤ}
    {P : Finset ℕ} {D : Finset (ℤ × ℤ)}
    (hp_min : 1 ≤ p_min)
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_ge : ∀ p ∈ P, p_min ≤ p)
    (hP_ndvd : ∀ p ∈ P, ¬ (p : ℤ) ∣ a₁)
    (hD_sub : D ⊆ nonAxisPrimDirs A B_y) :
    ∑ d ∈ D, (P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤
      P.card * (2 + 8 * (A * B_y) / p_min) := by
  have hcomm : ∑ d ∈ D, (P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card =
      ∑ p ∈ P, (D.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [hcomm]
  refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hpr := hP_prime p hp
  have hcop : Nat.Coprime p a₁.natAbs :=
    hpr.coprime_iff_not_dvd.mpr fun h ↦ hP_ndvd p hp (Int.ofNat_dvd_left.mpr h)
  have h1 := (Finset.card_le_card (Finset.filter_subset_filter _ hD_sub)).trans
    (primDir_composite_card_le (A := A) (B_y := B_y) (a₂ := a₂) hpr.pos hcop)
  exact h1.trans (Nat.add_le_add_left (Nat.div_le_div_left (hP_ge p hp) hp_min) 2)

/-- Eventual prime-band divisor cap for `0 < m ≤ C_m * n ^ k * Real.exp (B_e * n ^ α)`:
every such `m` has at most `⌊((2 * B_e + 1) / θ) * n ^ α / Real.log n⌋₊` prime divisors in
`scaledPrimeBand (1 / 2) (n ^ θ)`. -/
theorem eventually_scaledPrimeBand_divisors_le_poly_exp {C_m B_e α θ : ℝ} {k : ℕ}
    (hC : 0 < C_m) (hBe : 0 < B_e) (hα : 0 < α) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, 0 < m →
      (m : ℝ) ≤ C_m * (n : ℝ) ^ k * Real.exp (B_e * (n : ℝ) ^ α) →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m).card ≤
        ⌊((2 * B_e + 1) / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ := by
  have hlogC : ∀ᶠ n : ℕ in Filter.atTop, Real.log C_m ≤ (1 / 4) * (n : ℝ) ^ α := by
    have ht := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (4 * Real.log C_m)
    filter_upwards [ht] with n hn; dsimp only [Function.comp_apply] at hn; linarith
  have hklog : ∀ᶠ n : ℕ in Filter.atTop,
      ((k : ℝ) * Real.log (n : ℝ)) ≤ (1 / 4) * (n : ℝ) ^ α := by
    have h1 := eventually_polylog_rpow_lt 1 (γ₁ := 0) (γ₂ := α) (c := 1 / (4 * ((k : ℝ) + 1)))
      (by positivity) hα
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), h1] with n hn hlt
    rw [pow_one, Real.rpow_zero, mul_one] at hlt
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hmul := mul_le_mul_of_nonneg_left hlt.le (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
    have hrhs : ((k : ℝ) + 1) * (1 / (4 * ((k : ℝ) + 1)) * (n : ℝ) ^ α) =
        (1 / 4) * (n : ℝ) ^ α := by
      field_simp
    rw [hrhs] at hmul; nlinarith
  have hhalf := eventually_rpow_lt_const_mul_rpow (γ₁ := θ / 2) (γ₂ := θ) (c := 1 / 2)
    (by norm_num) (by linarith)
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlogC, hklog, hhalf] with n hn hCbd hkbd hpow
      m hm_pos hm_le
  set D := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hprod_dvd : (∏ p ∈ D, p) ∣ m := Finset.prod_primes_dvd m
    (fun _ hp ↦ (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).prime)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hprod_pos : 0 < ∏ p ∈ D, p :=
    Finset.prod_pos fun p hp ↦ (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).pos
  have hprod_le : ((∏ p ∈ D, p : ℕ) : ℝ) ≤ C_m * (n : ℝ) ^ k * Real.exp (B_e * (n : ℝ) ^ α) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hm_pos hprod_dvd)).trans hm_le
  have hlog_prod_le : Real.log ((∏ p ∈ D, p : ℕ) : ℝ) ≤ (B_e + 1 / 2) * (n : ℝ) ^ α := by
    calc Real.log ((∏ p ∈ D, p : ℕ) : ℝ)
        ≤ Real.log (C_m * (n : ℝ) ^ k * Real.exp (B_e * (n : ℝ) ^ α)) :=
            Real.log_le_log (by exact_mod_cast hprod_pos) hprod_le
      _ = Real.log (C_m * (n : ℝ) ^ k) + B_e * (n : ℝ) ^ α := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      _ = Real.log C_m + (k : ℝ) * Real.log (n : ℝ) + B_e * (n : ℝ) ^ α := by
            rw [Real.log_mul hC.ne' (pow_ne_zero k hn_pos.ne'), Real.log_pow]
      _ ≤ (B_e + 1 / 2) * (n : ℝ) ^ α := by linarith
  have hlog_prod_ge : (D.card : ℝ) * ((θ / 2) * Real.log (n : ℝ)) ≤
      Real.log ((∏ p ∈ D, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp ↦
      (Nat.cast_pos.mpr (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).pos).ne']
    calc (D.card : ℝ) * ((θ / 2) * Real.log (n : ℝ))
        = ∑ _p ∈ D, ((θ / 2) * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ D, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp ↦ by
            have hgt : (n : ℝ) ^ (θ / 2) < (p : ℝ) :=
              hpow.trans (mem_scaledPrimeBand_gt (Finset.mem_filter.mp hp).1)
            calc (θ / 2) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (θ / 2)) :=
                  (Real.log_rpow hn_pos _).symm
              _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hgt.le
  have hcard_le : (D.card : ℝ) ≤ ((2 * B_e + 1) / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) := by
    rw [show ((2 * B_e + 1) / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) =
      ((B_e + 1 / 2) * (n : ℝ) ^ α) / ((θ / 2) * Real.log (n : ℝ)) by field_simp]
    exact (le_div_iff₀ (by positivity)).mpr (hlog_prod_ge.trans hlog_prod_le)
  exact Nat.le_floor hcard_le

/-! ### 2. Nonzero Signed Sliced Four-Way Pair Classification (Sharp Constant 4) -/

/-- Nonzero signed sliced four-way pair classification on `Z ×ˢ ([0, L_a) × [0, L_b))`:
requires only `0 < |f(z, u)| ≤ H` (allowing negative values, with divisor caps up to `2 * H`) and
uses `sharp_noncollinear_card_mul_coprime_le` for the sharp constant `4`. -/
theorem sliced_four_way_pair_classification_nonzero
    {L_a L_b H D₁ D₂ p₁_min p₂_min V : ℕ} {Z : Finset ℤ} {a₁ a₂ : ℤ}
    {P₁ P₂ : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hLa : 1 ≤ L_a) (hLb : 1 ≤ L_b) (hZ : 1 ≤ Z.card) (hV : 2 * Z.card ≤ V)
    (hp₁_min : 1 ≤ p₁_min) (hp₂_min : 1 ≤ p₂_min)
    (hdisj : Disjoint P₁ P₂)
    (hP₁_prime : ∀ p ∈ P₁, Nat.Prime p) (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p)
    (hP₁_ge : ∀ p ∈ P₁, p₁_min ≤ p) (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hP₁_ndvd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_ndvd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hB_val : ∀ z ∈ Z, ∀ u ∈ Finset.range L_a ×ˢ Finset.range L_b,
      0 < (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ∧
        (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hM_sub : M ⊆ P₁ ×ˢ P₂)
    (hM_sol : ∀ pq ∈ M,
      V ≤ ((Z ×ˢ (Finset.range L_a ×ˢ Finset.range L_b)).filter fun zu ↦
        (pq.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
        (pq.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)).card) :
    let V_slice := (V + Z.card - 1) / Z.card
    let V₁ := V_slice - 1
    let D' := (nonAxisPrimDirs (L_a / V₁) (L_b / V₁)).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * H
    V * (p₁_min * p₂_min) ≤ 4 * (Z.card * (L_a * L_b)) ∨
      (∃ d : ℤ × ℤ, IsPrimDir d ∧ V₁ * d.1.natAbs < L_a ∧ V₁ * d.2.natAbs < L_b ∧
        a₁ * d.1 + a₂ * d.2 = 0) ∨
      V₁ * (p₁_min * p₂_min) < max L_a L_b ∨
      M.card ≤
        (2 + 2 * (L_a / (V₁ * p₁_min)) * (L_b / (V₁ * p₁_min))) * (P₁.card * D₂) +
        (2 + 2 * (L_a / (V₁ * p₂_min)) * (L_b / (V₁ * p₂_min))) * (D₁ * P₂.card) +
        2 * (D₁ * D₂) +
        ∑ d ∈ D',
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
  classical
  dsimp only
  set B₂ := Finset.range L_a ×ˢ Finset.range L_b
  let f : ℤ × (ℕ × ℕ) → ℤ := fun zu ↦ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  set V_slice := (V + Z.card - 1) / Z.card
  have hV_le_mul : V ≤ V_slice * Z.card := by
    have hdm := Nat.div_add_mod (V + Z.card - 1) Z.card
    change Z.card * V_slice + (V + Z.card - 1) % Z.card = V + Z.card - 1 at hdm
    have hml := Nat.mod_lt (V + Z.card - 1) (by omega : 0 < Z.card)
    rw [mul_comm] at hdm; omega
  have hV_slice_ge2 : 2 ≤ V_slice := by
    by_contra hlt; have : V_slice ≤ 1 := by omega
    have := Nat.mul_le_mul_right Z.card this; omega
  set V₁ := V_slice - 1
  have hV₁ : 1 ≤ V₁ := by omega
  have hV₁_mul_lt : Z.card * V₁ < V := by
    have hdm := Nat.div_add_mod (V + Z.card - 1) Z.card
    change Z.card * V_slice + (V + Z.card - 1) % Z.card = V + Z.card - 1 at hdm
    have h1 : Z.card * V_slice ≤ V + Z.card - 1 := by omega
    have h2 : Z.card * V_slice = Z.card * V₁ + Z.card := by
      rw [show V_slice = V₁ + 1 by omega, mul_add, mul_one]
    omega
  let S_sl : ℤ → ℕ × ℕ → Finset (ℕ × ℕ) := fun z pq ↦
    B₂.filter fun u ↦ (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)
  have hex_slice : ∀ pq ∈ M, ∃ z ∈ Z, V_slice ≤ (S_sl z pq).card := by
    intro pq hpq
    have hsum_eq : ((Z ×ˢ B₂).filter fun zu ↦ (pq.1 : ℤ) ∣ f zu ∧ (pq.2 : ℤ) ∣ f zu).card =
        ∑ z ∈ Z, (S_sl z pq).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun z _ ↦ (Finset.card_filter _ _).symm
    by_contra hall; push Not at hall
    have hle : ∑ z ∈ Z, (S_sl z pq).card ≤ Z.card * V₁ :=
      (Finset.sum_le_sum fun z hz ↦
        (Nat.le_sub_one_of_lt (hall z hz) : (S_sl z pq).card ≤ V₁)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    have hms := hM_sol pq hpq
    change V ≤ ((Z ×ˢ B₂).filter fun zu ↦ (pq.1 : ℤ) ∣ f zu ∧ (pq.2 : ℤ) ∣ f zu).card at hms
    rw [hsum_eq] at hms; omega
  have hS_eq_prod : ∀ z ∈ Z, ∀ pq ∈ M,
      S_sl z pq = B₂.filter fun u ↦ ((pq.1 * pq.2 : ℕ) : ℤ) ∣ f (z, u) := by
    intro z _ pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hne : pq.1 ≠ pq.2 := fun heq ↦ Finset.disjoint_left.mp hdisj hp1 (heq ▸ hp2)
    have hcop : IsCoprime (pq.1 : ℤ) (pq.2 : ℤ) :=
      (Nat.coprime_primes (hP₁_prime _ hp1) (hP₂_prime _ hp2)).mpr hne |>.isCoprime
    ext u; simp only [S_sl, Finset.mem_filter, Nat.cast_mul]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2,
       fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
  by_cases hM2 : ∃ pq ∈ M, ∃ z ∈ Z, V_slice ≤ (S_sl z pq).card ∧ IsNonCollinear (S_sl z pq)
  · left
    obtain ⟨pq, hpq, z, hz, hcard_z, hnc⟩ := hM2
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hc1 : Nat.Coprime pq.1 a₁.natAbs :=
      (hP₁_prime _ hp1).coprime_iff_not_dvd.mpr fun h ↦ hP₁_ndvd _ hp1 (Int.ofNat_dvd_left.mpr h)
    have hc2 : Nat.Coprime pq.2 a₁.natAbs :=
      (hP₂_prime _ hp2).coprime_iff_not_dvd.mpr fun h ↦ hP₂_ndvd _ hp2 (Int.ofNat_dvd_left.mpr h)
    have hpack := sharp_noncollinear_card_mul_coprime_le (hc1.mul_left hc2)
      (hS_eq_prod z hz pq hpq ▸ hnc)
    rw [← hS_eq_prod z hz pq hpq] at hpack
    have h1 : V_slice * (p₁_min * p₂_min) ≤ 4 * (L_a * L_b) := by
      calc V_slice * (p₁_min * p₂_min)
          ≤ (S_sl z pq).card * (pq.1 * pq.2) :=
            Nat.mul_le_mul hcard_z (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₂_ge _ hp2))
        _ ≤ 4 * (L_a - 1) * (L_b - 1) := hpack
        _ ≤ 4 * (L_a * L_b) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
    calc V * (p₁_min * p₂_min)
        ≤ (V_slice * Z.card) * (p₁_min * p₂_min) := Nat.mul_le_mul_right _ hV_le_mul
      _ = Z.card * (V_slice * (p₁_min * p₂_min)) := by ring
      _ ≤ Z.card * (4 * (L_a * L_b)) := Nat.mul_le_mul_left _ h1
      _ = 4 * (Z.card * (L_a * L_b)) := by ring
  have hex_line : ∀ pq ∈ M, ∃ d : ℤ × ℤ, IsPrimDir d ∧
      V₁ * d.1.natAbs < L_a ∧ V₁ * d.2.natAbs < L_b ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * H ∧
      (¬ (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * pq.1 * d.1.natAbs < L_a ∧ V₁ * pq.1 * d.2.natAbs < L_b) ∧
      (¬ (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * pq.2 * d.1.natAbs < L_a ∧ V₁ * pq.2 * d.2.natAbs < L_b) ∧
      (¬ (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 → ¬ (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * (pq.1 * pq.2) < max L_a L_b) := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    obtain ⟨z, hz, hcard_z⟩ := hex_slice pq hpq
    have hcard : 2 ≤ (S_sl z pq).card := hV_slice_ge2.trans hcard_z
    obtain ⟨ℓ, hprim, hon⟩ := exists_collinear_line hcard fun h ↦ hM2 ⟨pq, hpq, z, hz, hcard_z, h⟩
    have hSpq_sub : S_sl z pq ⊆ B₂.filter (onLine ℓ) := fun u hu ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hon u hu⟩
    have hPts_ge2 : 2 ≤ (B₂.filter (onLine ℓ)).card := hcard.trans (Finset.card_le_card hSpq_sub)
    obtain ⟨u_min, hu_min, k_max, hPts_le, hbd1, hbd2, _, hparam, hstep⟩ :=
      line_box_geometry hLa hLb hprim (show 1 ≤ (B₂.filter (onLine ℓ)).card by omega)
    change (B₂.filter (onLine ℓ)).card ≤ k_max + 1 at hPts_le
    have hV1_le : V₁ ≤ k_max := by
      have := hcard_z.trans (Finset.card_le_card hSpq_sub); omega
    obtain ⟨u_step, hu_step_B, hst1, hst2⟩ := hstep (by omega)
    set b' := a₁ * ℓ.1.1 + a₂ * ℓ.1.2
    have hb'_leH : b'.natAbs ≤ 2 * H := by
      have h1 := (hB_val z hz u_step hu_step_B).2
      have h2 := (hB_val z hz u_min (Finset.mem_filter.mp hu_min).1).2
      have heq : b' = f (z, u_step) - f (z, u_min) := by dsimp only [b', f]; rw [hst1, hst2]; ring
      have htri := Int.natAbs_sub_le (f (z, u_step)) (f (z, u_min))
      rw [← heq] at htri; dsimp only [f] at htri; omega
    let kOf : ℕ × ℕ → ℕ := fun u ↦
      if hu : u ∈ B₂.filter (onLine ℓ) then Classical.choose (hparam u hu) else 0
    have hkOf : ∀ u ∈ B₂.filter (onLine ℓ), kOf u ≤ k_max ∧
        (u.1 : ℤ) = u_min.1 + (kOf u : ℤ) * ℓ.1.1 ∧
        (u.2 : ℤ) = u_min.2 + (kOf u : ℤ) * ℓ.1.2 := fun u hu ↦ by
      dsimp only [kOf]; split_ifs; exact Classical.choose_spec (hparam u hu)
    have hk_step : ∀ m : ℕ, 1 ≤ m →
        (∀ u₁ ∈ S_sl z pq, ∀ u₂ ∈ S_sl z pq, (m : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂)) →
        V₁ * m ≤ k_max := fun m hm hmod_all ↦ by
      let qMap : ℕ × ℕ → ℕ := fun u ↦ kOf u / m
      have hsub : (S_sl z pq).image qMap ⊆ Finset.range (k_max / m + 1) := fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (hkOf u (hSpq_sub hu)).1))
      have hinj : Set.InjOn qMap ((S_sl z pq : Finset _) : Set _) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
        have h1 := hkOf u₁ (hSpq_sub hu₁); have h2 := hkOf u₂ (hSpq_sub hu₂)
        have hmod : kOf u₁ % m = kOf u₂ % m := by
          exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
            (Int.emod_eq_zero_of_dvd (hmod_all u₁ hu₁ u₂ hu₂))
        have hk_eq : kOf u₁ = kOf u₂ := by
          have d1 := Nat.div_add_mod (kOf u₁) m; have d2 := Nat.div_add_mod (kOf u₂) m
          have hdiv : kOf u₁ / m = kOf u₂ / m := heq; rw [hdiv, hmod] at d1; omega
        rw [hk_eq] at h1; exact Prod.ext (by omega) (by omega)
      have hle : V_slice ≤ k_max / m + 1 := hcard_z.trans
        ((Finset.card_image_of_injOn hinj).symm.trans_le
          ((Finset.card_le_card hsub).trans_eq (Finset.card_range _)))
      exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.sub_le_of_le_add hle)
    have hdiff_eq : ∀ u₁ ∈ S_sl z pq, ∀ u₂ ∈ S_sl z pq,
        ((kOf u₁ : ℤ) - kOf u₂) * b' = f (z, u₁) - f (z, u₂) := by
      intro u₁ hu₁ u₂ hu₂
      have h1 := hkOf u₁ (hSpq_sub hu₁); have h2 := hkOf u₂ (hSpq_sub hu₂)
      dsimp only [f, b']; rw [h1.2.1, h1.2.2, h2.2.1, h2.2.2]; ring
    have hdiv1 : ¬ (pq.1 : ℤ) ∣ b' →
        ∀ u₁ ∈ S_sl z pq, ∀ u₂ ∈ S_sl z pq, (pq.1 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp (hP₁_prime _ hp1)).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.1
            (Finset.mem_filter.mp hu₂).2.1)).resolve_right hnd
    have hdiv2 : ¬ (pq.2 : ℤ) ∣ b' →
        ∀ u₁ ∈ S_sl z pq, ∀ u₂ ∈ S_sl z pq, (pq.2 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp (hP₂_prime _ hp2)).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.2
            (Finset.mem_filter.mp hu₂).2.2)).resolve_right hnd
    refine ⟨ℓ.1, hprim,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hbd1,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hbd2, hb'_leH, ?_, ?_, ?_⟩
    · intro hnd1
      have hle := hk_step pq.1 (hP₁_prime _ hp1).pos (hdiv1 hnd1)
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd2⟩
    · intro hnd2
      have hle := hk_step pq.2 (hP₂_prime _ hp2).pos (hdiv2 hnd2)
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd2⟩
    · intro hnd1 hnd2
      have hne : pq.1 ≠ pq.2 := fun heq ↦ Finset.disjoint_left.mp hdisj hp1 (heq ▸ hp2)
      have hcop : IsCoprime (pq.1 : ℤ) (pq.2 : ℤ) :=
        (Nat.coprime_primes (hP₁_prime _ hp1) (hP₂_prime _ hp2)).mpr hne |>.isCoprime
      have hle := hk_step (pq.1 * pq.2) (Nat.mul_pos (hP₁_prime _ hp1).pos (hP₂_prime _ hp2).pos)
        fun u₁ hu₁ u₂ hu₂ ↦ by
          rw [Nat.cast_mul]
          exact hcop.mul_dvd (hdiv1 hnd1 u₁ hu₁ u₂ hu₂) (hdiv2 hnd2 u₁ hu₁ u₂ hu₂)
      have hk_lt : k_max < max L_a L_b := by
        rcases hprim.2 with h1 | ⟨_, h2⟩
        · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]) (le_max_left _ _)
        · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]) (le_max_right _ _)
      exact lt_of_le_of_lt hle hk_lt
  by_cases hker : ∃ d : ℤ × ℤ, IsPrimDir d ∧ V₁ * d.1.natAbs < L_a ∧ V₁ * d.2.natAbs < L_b ∧
      a₁ * d.1 + a₂ * d.2 = 0
  · right; left; exact hker
  push Not at hker
  by_cases hM1b0 : V₁ * (p₁_min * p₂_min) < max L_a L_b
  · right; right; left; exact hM1b0
  right; right; right
  set S₁ := V₁ * p₁_min; set S₂ := V₁ * p₂_min
  set Dir₁ := (primDirsInBox (L_a / S₁) (L_b / S₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * H
  set Dir₂ := (primDirsInBox (L_a / S₂) (L_b / S₂)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * H
  set D_ax := ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * H
  set D' := (nonAxisPrimDirs (L_a / V₁) (L_b / V₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * H
  let B₁ := Dir₁.biUnion fun d ↦ P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let B₂_set := Dir₂.biUnion fun d ↦ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₂
  let Bax := D_ax.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let Bna := D'.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  have hM_cov : M ⊆ B₁ ∪ B₂_set ∪ Bax ∪ Bna := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    obtain ⟨d, hprim, hb1, hb2, hble, hnd1, hnd2, hnd12⟩ := hex_line pq hpq
    have hb_pos : 0 < (a₁ * d.1 + a₂ * d.2).natAbs := Int.natAbs_pos.mpr (hker d hprim hb1 hb2)
    by_cases h1 : (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
    · by_cases h2 : (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
      · by_cases hax : d.1 = 0 ∨ d.2 = 0
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          have hd_ax : d ∈ ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) := by
            rcases hax with hx0 | hy0
            · have : 0 < d.2 := by rcases hprim.2 with h | ⟨_, h⟩ <;> omega
              have : d.2.natAbs = 1 := by
                have := hprim.1; rw [hx0] at this; simpa [Int.gcd] using this
              rw [show d = (0, 1) from Prod.ext hx0 (by omega)]; simp
            · have : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
              have : d.1.natAbs = 1 := by
                have := hprim.1; rw [hy0] at this; simpa [Int.gcd] using this
              rw [show d = (1, 0) from Prod.ext (by omega) hy0]; simp
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_ax, hb_pos, hble⟩,
            Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩
        · push Not at hax
          apply Finset.mem_union_right
          have hd1_le : d.1.natAbs ≤ L_a / V₁ :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hb1.le)
          have hd2_le : d.2.natAbs ≤ L_b / V₁ :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hb2.le)
          have hx_pos : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
          have hd_na : d ∈ nonAxisPrimDirs (L_a / V₁) (L_b / V₁) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hprim⟩
            by_cases hy_pos : 0 < d.2
            · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_na, hb_pos, hble⟩,
            Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        obtain ⟨h21, h22⟩ := hnd2 h2
        have hS2_pos : 0 < S₂ := Nat.mul_pos hV₁ hp₂_min
        have h21' : S₂ * d.1.natAbs < L_a :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₂_ge _ hp2))) h21
        have h22' : S₂ * d.2.natAbs < L_b :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₂_ge _ hp2))) h22
        exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
          ⟨mem_primDirsInBox_of_bounds hprim
            ((Nat.le_div_iff_mul_le hS2_pos).mpr (by rw [mul_comm]; exact h21'.le))
            ((Nat.le_div_iff_mul_le hS2_pos).mpr (by rw [mul_comm]; exact h22'.le)),
           hb_pos, hble⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, hp2⟩⟩
    · by_cases h2 : (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        obtain ⟨h11, h12⟩ := hnd1 h1
        have hS1_pos : 0 < S₁ := Nat.mul_pos hV₁ hp₁_min
        have h11' : S₁ * d.1.natAbs < L_a :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₁_ge _ hp1))) h11
        have h12' : S₁ * d.2.natAbs < L_b :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₁_ge _ hp1))) h12
        exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
          ⟨mem_primDirsInBox_of_bounds hprim
            ((Nat.le_div_iff_mul_le hS1_pos).mpr (by rw [mul_comm]; exact h11'.le))
            ((Nat.le_div_iff_mul_le hS1_pos).mpr (by rw [mul_comm]; exact h12'.le)),
           hb_pos, hble⟩,
          Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩
      · exfalso
        exact hM1b0 (lt_of_le_of_lt
          (Nat.mul_le_mul_left V₁ (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₂_ge _ hp2))) (hnd12 h1 h2))
  have hcap1_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * H →
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁ := fun d hpos hle ↦ by
    have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₁.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₁ _ hpos hle
  have hcap2_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * H →
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂ := fun d hpos hle ↦ by
    have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₂.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₂ _ hpos hle
  have hB1 : B₁.card ≤ (2 + 2 * (L_a / S₁) * (L_b / S₁)) * (P₁.card * D₂) := by
    calc B₁.card
        ≤ ∑ d ∈ Dir₁, (P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dir₁, (P₁.card * D₂) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_left _ (hcap2_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = Dir₁.card * (P₁.card * D₂) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 + 2 * (L_a / S₁) * (L_b / S₁)) * (P₁.card * D₂) :=
            Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (card_primDirsInBox_le _ _))
  have hB2 : B₂_set.card ≤ (2 + 2 * (L_a / S₂) * (L_b / S₂)) * (D₁ * P₂.card) := by
    calc B₂_set.card
        ≤ ∑ d ∈ Dir₂, ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₂).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dir₂, (D₁ * P₂.card) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_right _ (hcap1_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = Dir₂.card * (D₁ * P₂.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 + 2 * (L_a / S₂) * (L_b / S₂)) * (D₁ * P₂.card) :=
            Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (card_primDirsInBox_le _ _))
  have hBax : Bax.card ≤ 2 * (D₁ * D₂) := by
    have hDax : D_ax.card ≤ 2 := (Finset.card_filter_le _ _).trans (by decide)
    calc Bax.card ≤ ∑ d ∈ D_ax,
            ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
              (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D_ax, (D₁ * D₂) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul (hcap1_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2) (hcap2_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = D_ax.card * (D₁ * D₂) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (D₁ * D₂) := Nat.mul_le_mul_right _ hDax
  have hBna : Bna.card ≤ ∑ d ∈ D',
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
    Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _)
  have hunion : M.card ≤ B₁.card + B₂_set.card + Bax.card + Bna.card :=
    (Finset.card_le_card hM_cov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  omega

/-! ### 3. Branch B4 (`M₁`): Complete Finite 3D Collinear Classification -/

theorem mem_nonAxisPrimDirs_of_bounds {A B_y : ℕ} {d : ℤ × ℤ}
    (hprim : IsPrimDir d) (hx : d.1 ≠ 0) (hy : d.2 ≠ 0)
    (h1 : d.1.natAbs ≤ A) (h2 : d.2.natAbs ≤ B_y) :
    d ∈ nonAxisPrimDirs A B_y := by
  have hx_pos : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hprim⟩
  by_cases hy_pos : 0 < d.2
  · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

theorem nonAxis_of_dvd_lin2 {p : ℕ} {a₁ a₂ : ℤ} {d : ℤ × ℤ}
    (hprim : IsPrimDir d) (hdvd : (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    (hnd1 : ¬ (p : ℤ) ∣ a₁) (hnd2 : ¬ (p : ℤ) ∣ a₂) :
    d.1 ≠ 0 ∧ d.2 ≠ 0 := by
  constructor
  · intro hx0
    have h2pos : 0 < d.2 := by rcases hprim.2 with h | ⟨_, h⟩ <;> omega
    have h2abs : d.2.natAbs = 1 := by
      have := hprim.1; rw [hx0] at this; simpa [Int.gcd] using this
    have hd2 : d.2 = 1 := by omega
    rw [hx0, hd2, mul_zero, zero_add, mul_one] at hdvd; exact hnd2 hdvd
  · intro hy0
    have h1pos : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
    have h1abs : d.1.natAbs = 1 := by
      have := hprim.1; rw [hy0] at this; simpa [Int.gcd] using this
    have hd1 : d.1 = 1 := by omega
    rw [hd1, hy0, mul_one, mul_zero, add_zero] at hdvd; exact hnd1 hdvd

private lemma natAbs_sub_le_of_pos_le {x y : ℤ} {H : ℕ}
    (hx1 : 0 < x) (hx2 : x ≤ H) (hy1 : 0 < y) (hy2 : y ≤ H) : (x - y).natAbs ≤ H := by omega

private lemma m1_shift_mem_3D {a₁ a₂ a₃ : ℤ} {A₁ A₂ A₃ : ℕ} {w : ℤ × ℤ × ℤ} {p₁ p₂ p₃ : ℕ}
    (hw1 : w.1.natAbs ≤ A₁) (hw2 : w.2.1.natAbs ≤ A₂) (hw3 : w.2.2.natAbs ≤ A₃)
    (hw3_ne : w.2.2 ≠ 0)
    (h1 : (p₁ : ℤ) ∣ a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2)
    (h2 : (p₂ : ℤ) ∣ a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2)
    (h3 : (p₃ : ℤ) ∣ a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2) :
    ∃ zu ∈ ((Finset.Icc 1 A₃).image fun z : ℕ ↦
        a₃ * (z : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)) ×ˢ
        (Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1)),
      (p₁ : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (p₂ : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (p₃ : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) := by
  by_cases hw3p : 0 < w.2.2
  · refine ⟨(a₃ * (w.2.2.toNat : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ),
      ((w.1 + A₁).toNat, (w.2.1 + A₂).toNat)), Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨w.2.2.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
       Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
         Finset.mem_range.mpr (by dsimp only; omega)⟩⟩, ?_⟩
    have heq : (a₃ * (w.2.2.toNat : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)) +
        a₁ * ((w.1 + A₁).toNat : ℤ) + a₂ * ((w.2.1 + A₂).toNat : ℤ) =
        a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2 := by
      have e1 : ((w.1 + A₁).toNat : ℤ) = w.1 + A₁ := by omega
      have e2 : ((w.2.1 + A₂).toNat : ℤ) = w.2.1 + A₂ := by omega
      have e3 : (w.2.2.toNat : ℤ) = w.2.2 := by omega
      rw [e1, e2, e3]; ring
    dsimp only; rw [heq]; exact ⟨h1, h2, h3⟩
  · refine ⟨(a₃ * ((-w.2.2).toNat : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ),
      ((-w.1 + A₁).toNat, (-w.2.1 + A₂).toNat)), Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨(-w.2.2).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
       Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
         Finset.mem_range.mpr (by dsimp only; omega)⟩⟩, ?_⟩
    have heq : (a₃ * ((-w.2.2).toNat : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)) +
        a₁ * ((-w.1 + A₁).toNat : ℤ) + a₂ * ((-w.2.1 + A₂).toNat : ℤ) =
        -(a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2) := by
      have e1 : ((-w.1 + A₁).toNat : ℤ) = -w.1 + A₁ := by omega
      have e2 : ((-w.2.1 + A₂).toNat : ℤ) = -w.2.1 + A₂ := by omega
      have e3 : ((-w.2.2).toNat : ℤ) = -w.2.2 := by omega
      rw [e1, e2, e3]; ring
    dsimp only; rw [heq]; exact ⟨dvd_neg.mpr h1, dvd_neg.mpr h2, dvd_neg.mpr h3⟩

/-- **Branch B4 Finite Classification (`M₁` Collinear Triples):**
Under the absence of nonzero 3D kernel vectors in the shrunken box `A_j = (L_j - 1) / (V - 1)`
and side-length separation `L₃ ≤ V₁ * p₁_min`, `L₃ ≤ V₁ * p₃_min`,
`max L₁ (max L₂ L₃) ≤ V₁ * p₂_min`, every collinear heavy triple `e ∈ M₁` falls into either
one of the three surviving `q_e > 1` cases (`{1, 3}`, `{1}`, `{3}`, all flat with `w.2.2 = 0`),
the flat 2D box `D_flat ⊆ nonAxisPrimDirs A₁ A₂`, or the true-3D shrunken box `M₁_3D` on
`Z_sh ×ˢ ([0, 2 * A₁] × [0, 2 * A₂])` where the shifted linear form is everywhere nonzero and
bounded in magnitude by `3 * H`. -/
theorem branch_M1_collinear_classification
    {L₁ L₂ L₃ H D₁ D₂ D₃ p₁_min p₂_min p₃_min V : ℕ} {c a₁ a₂ a₃ : ℤ}
    {P₁ P₂ P₃ : Finset ℕ} {M₁ : Finset (ℕ × ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hL₃ : 1 ≤ L₃)
    (hV : 2 ≤ V) (hp₁_min : 1 ≤ p₁_min) (hp₃_min : 1 ≤ p₃_min)
    (hL₃_1 : L₃ ≤ (V - 1) * p₁_min) (hL₃_3 : L₃ ≤ (V - 1) * p₃_min)
    (hmax_2 : max L₁ (max L₂ L₃) ≤ (V - 1) * p₂_min)
    (hP₁_prime : ∀ p ∈ P₁, Nat.Prime p) (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p)
    (hP₃_prime : ∀ p ∈ P₃, Nat.Prime p)
    (hP₁_ge : ∀ p ∈ P₁, p₁_min ≤ p) (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hP₃_ge : ∀ p ∈ P₃, p₃_min ≤ p)
    (hP₂_ndvd1 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) (hP₂_ndvd2 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₂)
    (hdisj13 : Disjoint P₁ P₃)
    (hB_val : ∀ u ∈ box3 L₁ L₂ L₃,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hcap₃ : ∀ m : ℕ, 0 < m → m ≤ H → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃)
    (hno_ker : ∀ w : ℤ × ℤ × ℤ, w ≠ (0, 0, 0) →
      w.1.natAbs ≤ (L₁ - 1) / (V - 1) → w.2.1.natAbs ≤ (L₂ - 1) / (V - 1) →
      w.2.2.natAbs ≤ (L₃ - 1) / (V - 1) → a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2 ≠ 0)
    (hM_sub : M₁ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃))
    (hM_sol : ∀ e ∈ M₁,
      V ≤ ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card)
    (hM_col : ∀ e ∈ M₁, ¬ IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))) :
    let V₁ := V - 1
    let A₁ := (L₁ - 1) / V₁
    let A₂ := (L₂ - 1) / V₁
    let A₃ := (L₃ - 1) / V₁
    let Q₁₃ := V₁ * p₁_min * p₃_min
    let Q₁ := V₁ * p₁_min
    let Q₃ := V₁ * p₃_min
    let D_1 := (nonAxisPrimDirs (L₁ / Q₁) (L₂ / Q₁)).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
    let D_3 := (nonAxisPrimDirs (L₁ / Q₃) (L₂ / Q₃)).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
    let D_flat := (nonAxisPrimDirs A₁ A₂).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
    let Z_sh : Finset ℤ :=
      (Finset.Icc 1 A₃).image fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)
    let B₂_sh := Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1)
    let M₁_3D := M₁.filter fun e ↦
      ∃ zu ∈ Z_sh ×ˢ B₂_sh,
        (e.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
    (∀ z ∈ Z_sh, ∀ u ∈ B₂_sh,
      0 < (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ∧
        (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ≤ 3 * H) ∧
    M₁.card ≤
      2 * (L₁ / Q₁₃) * (L₂ / Q₁₃) * (P₁.card * D₂ * P₃.card) +
      P₁.card * D₃ * (∑ d ∈ D_1, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
      P₃.card * D₁ * (∑ d ∈ D_3, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
      (∑ d ∈ D_flat,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
      M₁_3D.card := by
  classical
  dsimp only
  set V₁ := V - 1; have hV₁ : 1 ≤ V₁ := by omega
  set A₁ := (L₁ - 1) / V₁; set A₂ := (L₂ - 1) / V₁; set A₃ := (L₃ - 1) / V₁
  set Q₁₃ := V₁ * p₁_min * p₃_min; set Q₁ := V₁ * p₁_min; set Q₃ := V₁ * p₃_min
  set B := box3 L₁ L₂ L₃
  let f : ℕ × ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
  set Z_sh : Finset ℤ :=
    (Finset.Icc 1 A₃).image fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)
  set B₂_sh := Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1)
  have hsh_val : ∀ z ∈ Z_sh, ∀ u ∈ B₂_sh,
      0 < (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ∧
        (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ≤ 3 * H := by
    intro z hz u hu
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkA3⟩
    rcases Finset.mem_product.mp hu with ⟨hu1, hu2⟩
    have h1lt : u.1 < 2 * A₁ + 1 := Finset.mem_range.mp hu1
    have h2lt : u.2 < 2 * A₂ + 1 := Finset.mem_range.mp hu2
    set w : ℤ × ℤ × ℤ := ((u.1 : ℤ) - A₁, (u.2 : ℤ) - A₂, (k : ℤ))
    have hval_eq : (a₃ * (k : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)) +
        a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) = a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2 := by
      dsimp only [w]; ring
    have hw_ne : w ≠ (0, 0, 0) := fun h0 ↦ by
      have : (k : ℤ) = 0 := congrArg (fun p ↦ p.2.2) h0
      omega
    have hw1 : w.1.natAbs ≤ A₁ := by dsimp only [w]; omega
    have hw2 : w.2.1.natAbs ≤ A₂ := by dsimp only [w]; omega
    have hw3 : w.2.2.natAbs ≤ A₃ := by dsimp only [w]; omega
    have hnz : a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2 ≠ 0 := hno_ker w hw_ne hw1 hw2 hw3
    have hA1_lt : A₁ < L₁ := (Nat.div_le_self (L₁ - 1) V₁).trans_lt (by omega)
    have hA2_lt : A₂ < L₂ := (Nat.div_le_self (L₂ - 1) V₁).trans_lt (by omega)
    have hA3_lt : A₃ < L₃ := (Nat.div_le_self (L₃ - 1) V₁).trans_lt (by omega)
    have h000 : (0, (0, 0)) ∈ B := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega),
         Finset.mem_range.mpr (by dsimp only; omega)⟩⟩
    have hb0 := hB_val (0, (0, 0)) h000
    have hterm1 : (a₁ * w.1).natAbs ≤ H := by
      have hmem : (w.1.natAbs, (0, 0)) ∈ B := Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by dsimp only; omega),
           Finset.mem_range.mpr (by dsimp only; omega)⟩⟩
      have hb := hB_val (w.1.natAbs, (0, 0)) hmem
      have hd : (a₁ * (w.1.natAbs : ℤ)).natAbs ≤ H := by
        have hdiff : a₁ * (w.1.natAbs : ℤ) = f (w.1.natAbs, (0, 0)) - f (0, (0, 0)) := by
          dsimp only [f]; ring
        rw [hdiff]; exact natAbs_sub_le_of_pos_le hb.1 hb.2 hb0.1 hb0.2
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hd
    have hterm2 : (a₂ * w.2.1).natAbs ≤ H := by
      have hmem : (0, (w.2.1.natAbs, 0)) ∈ B := Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by dsimp only; omega),
           Finset.mem_range.mpr (by dsimp only; omega)⟩⟩
      have hb := hB_val (0, (w.2.1.natAbs, 0)) hmem
      have hd : (a₂ * (w.2.1.natAbs : ℤ)).natAbs ≤ H := by
        have hdiff : a₂ * (w.2.1.natAbs : ℤ) = f (0, (w.2.1.natAbs, 0)) - f (0, (0, 0)) := by
          dsimp only [f]; ring
        rw [hdiff]; exact natAbs_sub_le_of_pos_le hb.1 hb.2 hb0.1 hb0.2
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hd
    have hterm3 : (a₃ * w.2.2).natAbs ≤ H := by
      have hmem : (0, (0, w.2.2.natAbs)) ∈ B := Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by dsimp only; omega),
           Finset.mem_range.mpr (by dsimp only; omega)⟩⟩
      have hb := hB_val (0, (0, w.2.2.natAbs)) hmem
      have hd : (a₃ * (w.2.2.natAbs : ℤ)).natAbs ≤ H := by
        have hdiff : a₃ * (w.2.2.natAbs : ℤ) = f (0, (0, w.2.2.natAbs)) - f (0, (0, 0)) := by
          dsimp only [f]; ring
        rw [hdiff]; exact natAbs_sub_le_of_pos_le hb.1 hb.2 hb0.1 hb0.2
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hd
    rw [hval_eq]
    refine ⟨Int.natAbs_pos.mpr hnz, ?_⟩
    have t1 := Int.natAbs_add_le (a₁ * w.1 + a₂ * w.2.1) (a₃ * w.2.2)
    have t2 := Int.natAbs_add_le (a₁ * w.1) (a₂ * w.2.1)
    omega
  refine ⟨hsh_val, ?_⟩
  set D_13 := (nonAxisPrimDirs (L₁ / Q₁₃) (L₂ / Q₁₃)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_1 := (nonAxisPrimDirs (L₁ / Q₁) (L₂ / Q₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_3 := (nonAxisPrimDirs (L₁ / Q₃) (L₂ / Q₃)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_flat := (nonAxisPrimDirs A₁ A₂).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set M₁_3D := M₁.filter fun e ↦
    ∃ zu ∈ Z_sh ×ˢ B₂_sh,
      (e.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (e.2.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (e.2.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  let B_13 := D_13.biUnion fun d ↦
    P₁ ×ˢ ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₃)
  let B_1 := D_1.biUnion fun d ↦
    P₁ ×ˢ ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2))
  let B_3 := D_3.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₃)
  let B_flat := D_flat.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2))
  have hM_cov : M₁ ⊆ B_13 ∪ B_1 ∪ B_3 ∪ B_flat ∪ M₁_3D := by
    intro e he
    rcases Finset.mem_product.mp (hM_sub he) with ⟨hp1, hp23⟩
    rcases Finset.mem_product.mp hp23 with ⟨hp2, hp3⟩
    set Se := B.filter fun u ↦ (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u
    have hSe_ge : V ≤ Se.card := hM_sol e he
    obtain ⟨w, u₀, k_max, hprim, hu₀_S, hSe_le, hb1, hb2, hb3, hparam, hstep⟩ :=
      line3_box_geometry (Finset.filter_subset _ B) (hV.trans hSe_ge) (hM_col e he)
    have hu₀_B : u₀ ∈ B := (Finset.mem_filter.mp hu₀_S).1
    have hV1_le : V₁ ≤ k_max := by
      have h1 : V ≤ k_max + 1 := hSe_ge.trans hSe_le; omega
    obtain ⟨u_step, hu_step_B, hst1, hst2, hst3⟩ := hstep (by omega)
    set b' := a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2
    have hb'_leH : b'.natAbs ≤ H := by
      have h1 := hB_val u_step hu_step_B; have h2 := hB_val u₀ hu₀_B
      have heq : b' = f u_step - f u₀ := by dsimp only [b', f]; rw [hst1, hst2, hst3]; ring
      rw [heq]; exact natAbs_sub_le_of_pos_le h1.1 h1.2 h2.1 h2.2
    have hw_A1 : w.1.natAbs ≤ A₁ := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hb1; rw [mul_comm]; omega)
    have hw_A2 : w.2.1.natAbs ≤ A₂ := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hb2; rw [mul_comm]; omega)
    have hw_A3 : w.2.2.natAbs ≤ A₃ := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hb3; rw [mul_comm]; omega)
    have hw_ne0 : w ≠ (0, 0, 0) := fun h0 ↦ by
      rcases hprim.2 with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h0] at h <;> dsimp only at h <;> omega
    have hb'_ne0 : b' ≠ 0 := hno_ker w hw_ne0 hw_A1 hw_A2 hw_A3
    have hb'_pos : 0 < b'.natAbs := Int.natAbs_pos.mpr hb'_ne0
    let kOf : ℕ × ℕ × ℕ → ℕ := fun u ↦ if hu : u ∈ Se then Classical.choose (hparam u hu) else 0
    have hkOf : ∀ u ∈ Se, kOf u ≤ k_max ∧ (u.1 : ℤ) = u₀.1 + (kOf u : ℤ) * w.1 ∧
        (u.2.1 : ℤ) = u₀.2.1 + (kOf u : ℤ) * w.2.1 ∧
        (u.2.2 : ℤ) = u₀.2.2 + (kOf u : ℤ) * w.2.2 := fun u hu ↦ by
      dsimp only [kOf]; split_ifs; exact Classical.choose_spec (hparam u hu)
    have hk_step : ∀ m : ℕ, 1 ≤ m →
        (∀ u₁ ∈ Se, ∀ u₂ ∈ Se, (m : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂)) → V₁ * m ≤ k_max := by
      intro m hm hmod_all
      let qMap : ℕ × ℕ × ℕ → ℕ := fun u ↦ kOf u / m
      have hsub : Se.image qMap ⊆ Finset.range (k_max / m + 1) := fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hkOf u hu).1))
      have hinj : Set.InjOn qMap (Se : Set _) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
        have h1 := hkOf u₁ hu₁; have h2 := hkOf u₂ hu₂
        have hmod : kOf u₁ % m = kOf u₂ % m := by
          exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
            (Int.emod_eq_zero_of_dvd (hmod_all u₁ hu₁ u₂ hu₂))
        have hk_eq : kOf u₁ = kOf u₂ := by
          have d1 := Nat.div_add_mod (kOf u₁) m; have d2 := Nat.div_add_mod (kOf u₂) m
          have hdiv : kOf u₁ / m = kOf u₂ / m := heq; rw [hdiv, hmod] at d1; omega
        rw [hk_eq] at h1; exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
      have hle : V ≤ k_max / m + 1 := hSe_ge.trans
        ((Finset.card_image_of_injOn hinj).symm.trans_le
          ((Finset.card_le_card hsub).trans_eq (Finset.card_range _)))
      exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.sub_le_of_le_add hle)
    have hdiff_eq : ∀ u₁ ∈ Se, ∀ u₂ ∈ Se, ((kOf u₁ : ℤ) - kOf u₂) * b' = f u₁ - f u₂ := by
      intro u₁ hu₁ u₂ hu₂
      have h1 := hkOf u₁ hu₁; have h2 := hkOf u₂ hu₂
      dsimp only [f, b']; rw [h1.2.1, h1.2.2.1, h1.2.2.2, h2.2.1, h2.2.2.1, h2.2.2.2]; ring
    have hdiv1 : ¬ (e.1 : ℤ) ∣ b' → ∀ u₁ ∈ Se, ∀ u₂ ∈ Se, (e.1 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp (hP₁_prime _ hp1)).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.1
            (Finset.mem_filter.mp hu₂).2.1)).resolve_right hnd
    have hdiv2 : ¬ (e.2.1 : ℤ) ∣ b' → ∀ u₁ ∈ Se, ∀ u₂ ∈ Se, (e.2.1 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp (hP₂_prime _ hp2)).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.2.1
            (Finset.mem_filter.mp hu₂).2.2.1)).resolve_right hnd
    have hdiv3 : ¬ (e.2.2 : ℤ) ∣ b' → ∀ u₁ ∈ Se, ∀ u₂ ∈ Se, (e.2.2 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp (hP₃_prime _ hp3)).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.2.2
            (Finset.mem_filter.mp hu₂).2.2.2)).resolve_right hnd
    have hk_lt_max : k_max < max L₁ (max L₂ L₃) := by
      rcases hprim.2 with h | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact lt_of_lt_of_le
          (lt_of_le_of_lt (Nat.le_mul_of_pos_right k_max (by omega : 0 < w.1.natAbs)) hb1)
          (le_max_left _ _)
      · exact lt_of_lt_of_le
          (lt_of_le_of_lt (Nat.le_mul_of_pos_right k_max (by omega : 0 < w.2.1.natAbs)) hb2)
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact lt_of_lt_of_le
          (lt_of_le_of_lt (Nat.le_mul_of_pos_right k_max (by omega : 0 < w.2.2.natAbs)) hb3)
          ((le_max_right _ _).trans (le_max_right _ _))
    have h2dvd : (e.2.1 : ℤ) ∣ b' := by
      by_contra hnd2
      have hle := hk_step e.2.1 (hP₂_prime _ hp2).pos (hdiv2 hnd2)
      have hge := Nat.mul_le_mul_left V₁ (hP₂_ge _ hp2)
      omega
    have hflat_dir : w.2.2 = 0 →
        IsPrimDir (w.1, w.2.1) ∧ b' = a₁ * w.1 + a₂ * w.2.1 := fun hw30 ↦ by
      have hgcd : Int.gcd w.1 w.2.1 = 1 := by
        have := hprim.1; rw [hw30] at this
        simpa only [Int.gcd, Int.natAbs_zero, Nat.gcd_zero_right] using this
      have hpos : 0 < w.1 ∨ (w.1 = 0 ∧ 0 < w.2.1) := by
        rcases hprim.2 with h | ⟨h1, h2⟩ | ⟨_, _, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩
        · omega
      exact ⟨⟨hgcd, hpos⟩, by dsimp only [b']; rw [hw30]; ring⟩
    by_cases h1 : (e.1 : ℤ) ∣ b'
    · by_cases h3 : (e.2.2 : ℤ) ∣ b'
      · by_cases hw3 : w.2.2 = 0
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          obtain ⟨hd_prim, hb_eq⟩ := hflat_dir hw3
          rw [hb_eq] at h1 h2dvd h3 hb'_pos hb'_leH
          have hna := nonAxis_of_dvd_lin2 hd_prim h2dvd (hP₂_ndvd1 _ hp2) (hP₂_ndvd2 _ hp2)
          exact Finset.mem_biUnion.mpr ⟨(w.1, w.2.1), Finset.mem_filter.mpr
            ⟨mem_nonAxisPrimDirs_of_bounds hd_prim hna.1 hna.2 hw_A1 hw_A2, hb'_pos, hb'_leH⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp2, h2dvd⟩, Finset.mem_filter.mpr ⟨hp3, h3⟩⟩⟩⟩
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
            m1_shift_mem_3D hw_A1 hw_A2 hw_A3 hw3 h1 h2dvd h3⟩)
      · have hle := hk_step e.2.2 (hP₃_prime _ hp3).pos (hdiv3 h3)
        have hQ3_le : Q₃ ≤ k_max := (Nat.mul_le_mul_left V₁ (hP₃_ge _ hp3)).trans hle
        have hw30 : w.2.2 = 0 := by
          have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ3_le) hb3
          have : w.2.2.natAbs = 0 := by
            by_contra hne; have : 1 ≤ w.2.2.natAbs := by omega
            have := Nat.le_mul_of_pos_right Q₃ this; omega
          exact Int.natAbs_eq_zero.mp this
        obtain ⟨hd_prim, hb_eq⟩ := hflat_dir hw30
        rw [hb_eq] at h1 h2dvd hb'_pos hb'_leH
        have hna := nonAxis_of_dvd_lin2 hd_prim h2dvd (hP₂_ndvd1 _ hp2) (hP₂_ndvd2 _ hp2)
        have hQ3_pos : 0 < Q₃ := Nat.mul_pos hV₁ hp₃_min
        have h1b : w.1.natAbs ≤ L₁ / Q₃ := (Nat.le_div_iff_mul_le hQ3_pos).mpr (by
          have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ3_le) hb1; rw [mul_comm]; exact this.le)
        have h2b : w.2.1.natAbs ≤ L₂ / Q₃ := (Nat.le_div_iff_mul_le hQ3_pos).mpr (by
          have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ3_le) hb2; rw [mul_comm]; exact this.le)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(w.1, w.2.1), Finset.mem_filter.mpr
            ⟨mem_nonAxisPrimDirs_of_bounds hd_prim hna.1 hna.2 h1b h2b, hb'_pos, hb'_leH⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp2, h2dvd⟩, hp3⟩⟩⟩)))
    · by_cases h3 : (e.2.2 : ℤ) ∣ b'
      · have hle := hk_step e.1 (hP₁_prime _ hp1).pos (hdiv1 h1)
        have hQ1_le : Q₁ ≤ k_max := (Nat.mul_le_mul_left V₁ (hP₁_ge _ hp1)).trans hle
        have hw30 : w.2.2 = 0 := by
          have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ1_le) hb3
          have : w.2.2.natAbs = 0 := by
            by_contra hne; have : 1 ≤ w.2.2.natAbs := by omega
            have := Nat.le_mul_of_pos_right Q₁ this; omega
          exact Int.natAbs_eq_zero.mp this
        obtain ⟨hd_prim, hb_eq⟩ := hflat_dir hw30
        rw [hb_eq] at h2dvd h3 hb'_pos hb'_leH
        have hna := nonAxis_of_dvd_lin2 hd_prim h2dvd (hP₂_ndvd1 _ hp2) (hP₂_ndvd2 _ hp2)
        have hQ1_pos : 0 < Q₁ := Nat.mul_pos hV₁ hp₁_min
        have h1b : w.1.natAbs ≤ L₁ / Q₁ := (Nat.le_div_iff_mul_le hQ1_pos).mpr (by
          have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ1_le) hb1; rw [mul_comm]; exact this.le)
        have h2b : w.2.1.natAbs ≤ L₂ / Q₁ := (Nat.le_div_iff_mul_le hQ1_pos).mpr (by
          have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ1_le) hb2; rw [mul_comm]; exact this.le)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(w.1, w.2.1), Finset.mem_filter.mpr
            ⟨mem_nonAxisPrimDirs_of_bounds hd_prim hna.1 hna.2 h1b h2b, hb'_pos, hb'_leH⟩,
            Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp2, h2dvd⟩, Finset.mem_filter.mpr ⟨hp3, h3⟩⟩⟩⟩))))
      · have hne13 : e.1 ≠ e.2.2 := fun heq ↦ Finset.disjoint_left.mp hdisj13 hp1 (heq ▸ hp3)
        have hc13 : IsCoprime (e.1 : ℤ) (e.2.2 : ℤ) :=
          (Nat.coprime_primes (hP₁_prime _ hp1) (hP₃_prime _ hp3)).mpr hne13 |>.isCoprime
        have hle := hk_step (e.1 * e.2.2) (Nat.mul_pos (hP₁_prime _ hp1).pos (hP₃_prime _ hp3).pos)
          fun u₁ hu₁ u₂ hu₂ ↦ by
            rw [Nat.cast_mul]; exact hc13.mul_dvd (hdiv1 h1 u₁ hu₁ u₂ hu₂) (hdiv3 h3 u₁ hu₁ u₂ hu₂)
        have hQ13_le : Q₁₃ ≤ k_max := by
          have : V₁ * p₁_min * p₃_min ≤ V₁ * (e.1 * e.2.2) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left V₁ (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₃_ge _ hp3))
          exact this.trans hle
        have hQ1_le_13 : Q₁ ≤ Q₁₃ := Nat.le_mul_of_pos_right Q₁ hp₃_min
        have hw30 : w.2.2 = 0 := by
          have := lt_of_le_of_lt (Nat.mul_le_mul_right _ (hQ1_le_13.trans hQ13_le)) hb3
          have : w.2.2.natAbs = 0 := by
            by_contra hne; have : 1 ≤ w.2.2.natAbs := by omega
            have := Nat.le_mul_of_pos_right Q₁ this; omega
          exact Int.natAbs_eq_zero.mp this
        obtain ⟨hd_prim, hb_eq⟩ := hflat_dir hw30
        rw [hb_eq] at h2dvd hb'_pos hb'_leH
        have hna := nonAxis_of_dvd_lin2 hd_prim h2dvd (hP₂_ndvd1 _ hp2) (hP₂_ndvd2 _ hp2)
        have hQ13_pos : 0 < Q₁₃ := Nat.mul_pos (Nat.mul_pos hV₁ hp₁_min) hp₃_min
        have h1b : w.1.natAbs ≤ L₁ / Q₁₃ := (Nat.le_div_iff_mul_le hQ13_pos).mpr (by
          have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ13_le) hb1; rw [mul_comm]; exact this.le)
        have h2b : w.2.1.natAbs ≤ L₂ / Q₁₃ := (Nat.le_div_iff_mul_le hQ13_pos).mpr (by
          have := lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ13_le) hb2; rw [mul_comm]; exact this.le)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(w.1, w.2.1), Finset.mem_filter.mpr
            ⟨mem_nonAxisPrimDirs_of_bounds hd_prim hna.1 hna.2 h1b h2b, hb'_pos, hb'_leH⟩,
            Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp2, h2dvd⟩, hp3⟩⟩⟩))))
  have hcap1_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H →
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁ := fun d hpos hle ↦ by
    have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₁.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₁ _ hpos hle
  have hcap2_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H →
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂ := fun d hpos hle ↦ by
    have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₂.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₂ _ hpos hle
  have hcap3_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₃ := fun d hpos hle ↦ by
    have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₃.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₃ _ hpos hle
  have hB13 : B_13.card ≤ 2 * (L₁ / Q₁₃) * (L₂ / Q₁₃) * (P₁.card * D₂ * P₃.card) := by
    calc B_13.card ≤ ∑ d ∈ D_13,
            (P₁ ×ˢ ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₃)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D_13, (P₁.card * D₂ * P₃.card) := Finset.sum_le_sum fun d hd ↦ by
            simp only [Finset.card_product]
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right P₃.card (Nat.mul_le_mul_left P₁.card
              (hcap2_d d (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2))
      _ = D_13.card * (P₁.card * D₂ * P₃.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (L₁ / Q₁₃) * (L₂ / Q₁₃) * (P₁.card * D₂ * P₃.card) :=
            Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (card_nonAxisPrimDirs_le _ _))
  have hB1 : B_1.card ≤ P₁.card * D₃ *
      ∑ d ∈ D_1, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
    calc B_1.card ≤ ∑ d ∈ D_1,
            (P₁ ×ˢ ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
              (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ d ∈ D_1, P₁.card * D₃ *
            (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
          Finset.sum_le_sum fun d hd ↦ by
            simp only [Finset.card_product]
            have h3 := hcap3_d d (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2
            calc P₁.card * ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
                  (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
                ≤ P₁.card * ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card * D₃) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
              _ = P₁.card * D₃ * (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
                  ring
      _ = P₁.card * D₃ * ∑ d ∈ D_1, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
          (Finset.mul_sum ..).symm
  have hB3 : B_3.card ≤ P₃.card * D₁ *
      ∑ d ∈ D_3, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
    calc B_3.card ≤ ∑ d ∈ D_3,
            ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
              ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₃)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ d ∈ D_3, P₃.card * D₁ *
            (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
          Finset.sum_le_sum fun d hd ↦ by
            simp only [Finset.card_product]
            have h1 := hcap1_d d (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2
            calc (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
                  ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card * P₃.card)
                ≤ D₁ * ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card * P₃.card) :=
                  Nat.mul_le_mul_right _ h1
              _ = P₃.card * D₁ * (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
                  ring
      _ = P₃.card * D₁ * ∑ d ∈ D_3, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
          (Finset.mul_sum ..).symm
  have hBflat : B_flat.card ≤ ∑ d ∈ D_flat,
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
    refine Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ ?_)
    simp only [Finset.card_product]; ring
  have hunion : M₁.card ≤ B_13.card + B_1.card + B_3.card + B_flat.card + M₁_3D.card := by
    have h1 := (Finset.card_le_card hM_cov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (B_13 ∪ B_1 ∪ B_3) B_flat
    have h3 := Finset.card_union_le (B_13 ∪ B_1) B_3
    have h4 := Finset.card_union_le B_13 B_1
    omega
  omega

end Papers.rank2_umans_wang_refutation

end
