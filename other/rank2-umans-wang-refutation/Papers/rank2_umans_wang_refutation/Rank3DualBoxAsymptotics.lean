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
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.Rank3ReverseKST
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Asymptotic Helpers and Reusable 2-Band / 3-Band Dual-Box Reverse-KST Closures

This internal helper module provides shared determinant divisor caps, real line-capacity bounds,
and reusable 2-band and 3-band primitive-direction reverse-KST closures used across Branches B1,
B2, B4, and B6 of the 4-band nested rank-3 super-Chebyshev refutation:

* `Papers.rank2_umans_wang_refutation.noncollinear_det2_divisors_le` and
  `noncoplanar_det3_divisors_le`: elementary 2D and 3D determinant common-divisor bounds.
* `Papers.rank2_umans_wang_refutation.line_cap_nz_real_bound`: real asymptotic upper bound for
  `line_pair_capacity_bound_nonzero`.
* `Papers.rank2_umans_wang_refutation.exists_dual_box_3band_lt`: reusable 3-band dual-box closure
  via `dyadic_direction_bucket_3` and `dual_2d_projection_box_bound` (used for `D_flat`, `D_du`,
  and `D_ker` in Branches B4 and B6).
* `Papers.rank2_umans_wang_refutation.exists_twoBand_reverseKST_lt`: reusable 2-band reverse-KST
  closure via `dyadic_direction_bucket` and `twoBand_reverseKST_bound` (used for `M₁_3D`).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 1. Elementary Determinant Common-Divisor Bounds -/

/-- Any prime `p ∤ a₁` dividing `c + a₁ * u.1 + a₂ * u.2` at three non-collinear points
`u, v, w ∈ [0, L_a) × [0, L_b)` divides `|det2 u v w| ∈ (0, 2 * L_a * L_b]`. -/
theorem noncollinear_det2_divisors_le {L_a L_b s : ℕ} {c a₁ a₂ : ℤ} {P : Finset ℕ}
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_ndvd : ∀ p ∈ P, ¬ (p : ℤ) ∣ a₁)
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ 2 * (L_a * L_b) → (P.filter fun p ↦ p ∣ m).card ≤ s)
    {u v w : ℕ × ℕ}
    (hu : u ∈ Finset.range L_a ×ˢ Finset.range L_b)
    (hv : v ∈ Finset.range L_a ×ˢ Finset.range L_b)
    (hw : w ∈ Finset.range L_a ×ˢ Finset.range L_b) (hdet : det2 u v w ≠ 0) :
    (P.filter fun (p : ℕ) ↦
      (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (w.1 : ℤ) + a₂ * (w.2 : ℤ)).card ≤ s := by
  have hu1 := Finset.mem_range.mp (Finset.mem_product.mp hu).1
  have hu2 := Finset.mem_range.mp (Finset.mem_product.mp hu).2
  have hv1 := Finset.mem_range.mp (Finset.mem_product.mp hv).1
  have hv2 := Finset.mem_range.mp (Finset.mem_product.mp hv).2
  have hw1 := Finset.mem_range.mp (Finset.mem_product.mp hw).1
  have hw2 := Finset.mem_range.mp (Finset.mem_product.mp hw).2
  have hdet_le : (det2 u v w).natAbs ≤ 2 * (L_a * L_b) := by
    have h1 : ((v.1 : ℤ) - u.1).natAbs ≤ L_a := by omega
    have h2 : ((w.2 : ℤ) - u.2).natAbs ≤ L_b := by omega
    have h3 : ((v.2 : ℤ) - u.2).natAbs ≤ L_b := by omega
    have h4 : ((w.1 : ℤ) - u.1).natAbs ≤ L_a := by omega
    have htri := Int.natAbs_sub_le
      (((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2)) (((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1))
    rw [Int.natAbs_mul, Int.natAbs_mul] at htri
    have hm1 := Nat.mul_le_mul h1 h2
    have hm2 := (Nat.mul_le_mul h3 h4).trans_eq (mul_comm L_b L_a)
    unfold det2; omega
  have hsub : (P.filter fun (p : ℕ) ↦
      (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (w.1 : ℤ) + a₂ * (w.2 : ℤ)) ⊆
      P.filter fun p ↦ p ∣ (det2 u v w).natAbs := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpP, hdu, hdv, hdw⟩
    refine Finset.mem_filter.mpr ⟨hpP, Int.ofNat_dvd_left.mp ?_⟩
    have hid : a₁ * det2 u v w =
        ((w.2 : ℤ) - u.2) * ((c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) -
          (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) -
        ((v.2 : ℤ) - u.2) * ((c + a₁ * (w.1 : ℤ) + a₂ * (w.2 : ℤ)) -
          (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) := by
      unfold det2; ring
    have hd : (p : ℤ) ∣ a₁ * det2 u v w := by
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub hdv hdu) _)
        (dvd_mul_of_dvd_right (dvd_sub hdw hdu) _)
    exact ((Nat.prime_iff_prime_int.mp (hP_prime p hpP)).dvd_or_dvd hd).resolve_left
      (hP_ndvd p hpP)
  exact (Finset.card_le_card hsub).trans (hdiv _ (Int.natAbs_pos.mpr hdet) hdet_le)

/-- Any prime `p ∤ a₁` dividing `c + a₁ * u.1 + a₂ * u.2.1 + a₃ * u.2.2` at four non-coplanar
points `u₀, u₁, u₂, u₃ ∈ box3 L₁ L₂ L₃` divides `|det3 u₀ u₁ u₂ u₃| ∈ (0, 6 * L₁ * L₂ * L₃]`. -/
theorem noncoplanar_det3_divisors_le {L₁ L₂ L₃ s : ℕ} {c a₁ a₂ a₃ : ℤ} {P : Finset ℕ}
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_ndvd : ∀ p ∈ P, ¬ (p : ℤ) ∣ a₁)
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ 6 * (L₁ * L₂ * L₃) → (P.filter fun p ↦ p ∣ m).card ≤ s)
    {u₀ u₁ u₂ u₃ : ℕ × ℕ × ℕ}
    (h0 : u₀ ∈ box3 L₁ L₂ L₃) (h1 : u₁ ∈ box3 L₁ L₂ L₃)
    (h2 : u₂ ∈ box3 L₁ L₂ L₃) (h3 : u₃ ∈ box3 L₁ L₂ L₃)
    (hdet : det3 u₀ u₁ u₂ u₃ ≠ 0) :
    (P.filter fun (p : ℕ) ↦
      (p : ℤ) ∣ c + a₁ * (u₀.1 : ℤ) + a₂ * (u₀.2.1 : ℤ) + a₃ * (u₀.2.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2.1 : ℤ) + a₃ * (u₁.2.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (u₂.1 : ℤ) + a₂ * (u₂.2.1 : ℤ) + a₃ * (u₂.2.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (u₃.1 : ℤ) + a₂ * (u₃.2.1 : ℤ) + a₃ * (u₃.2.2 : ℤ)).card ≤ s := by
  have hbd : ∀ u ∈ box3 L₁ L₂ L₃,
      (diff3 u₀ u).1.natAbs ≤ L₁ ∧ (diff3 u₀ u).2.1.natAbs ≤ L₂ ∧ (diff3 u₀ u).2.2.natAbs ≤ L₃ := by
    intro u hu
    have a1 := Finset.mem_range.mp (Finset.mem_product.mp h0).1
    have a2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp h0).2).1
    have a3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp h0).2).2
    have b1 := Finset.mem_range.mp (Finset.mem_product.mp hu).1
    have b2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
    have b3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2
    unfold diff3; dsimp only; exact ⟨by omega, by omega, by omega⟩
  set v₁ := diff3 u₀ u₁; set v₂ := diff3 u₀ u₂; set v₃ := diff3 u₀ u₃
  obtain ⟨h11, h12, h13⟩ := hbd u₁ h1
  obtain ⟨h21, h22, h23⟩ := hbd u₂ h2
  obtain ⟨h31, h32, h33⟩ := hbd u₃ h3
  have hdet_le : (det3 u₀ u₁ u₂ u₃).natAbs ≤ 6 * (L₁ * L₂ * L₃) := by
    have hprod : ∀ x y z : ℤ, x.natAbs ≤ L₁ → y.natAbs ≤ L₂ → z.natAbs ≤ L₃ →
        (x * y * z).natAbs ≤ L₁ * L₂ * L₃ := fun x y z hx hy hz ↦ by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
    have hexp : det3 u₀ u₁ u₂ u₃ =
        ((v₁.1 * v₂.2.1 * v₃.2.2 - v₁.1 * v₃.2.1 * v₂.2.2) +
         (v₂.1 * v₃.2.1 * v₁.2.2 - v₂.1 * v₁.2.1 * v₃.2.2)) +
        (v₃.1 * v₁.2.1 * v₂.2.2 - v₃.1 * v₂.2.1 * v₁.2.2) := by
      dsimp only [v₁, v₂, v₃]; unfold det3 dot3 cross3; ring
    rw [hexp]
    have t1 := Int.natAbs_add_le
      ((v₁.1 * v₂.2.1 * v₃.2.2 - v₁.1 * v₃.2.1 * v₂.2.2) +
       (v₂.1 * v₃.2.1 * v₁.2.2 - v₂.1 * v₁.2.1 * v₃.2.2))
      (v₃.1 * v₁.2.1 * v₂.2.2 - v₃.1 * v₂.2.1 * v₁.2.2)
    have t2 := Int.natAbs_add_le
      (v₁.1 * v₂.2.1 * v₃.2.2 - v₁.1 * v₃.2.1 * v₂.2.2)
      (v₂.1 * v₃.2.1 * v₁.2.2 - v₂.1 * v₁.2.1 * v₃.2.2)
    have s1 := Int.natAbs_sub_le (v₁.1 * v₂.2.1 * v₃.2.2) (v₁.1 * v₃.2.1 * v₂.2.2)
    have s2 := Int.natAbs_sub_le (v₂.1 * v₃.2.1 * v₁.2.2) (v₂.1 * v₁.2.1 * v₃.2.2)
    have s3 := Int.natAbs_sub_le (v₃.1 * v₁.2.1 * v₂.2.2) (v₃.1 * v₂.2.1 * v₁.2.2)
    have p1 := hprod v₁.1 v₂.2.1 v₃.2.2 h11 h22 h33
    have p2 := hprod v₁.1 v₃.2.1 v₂.2.2 h11 h32 h23
    have p3 := hprod v₂.1 v₃.2.1 v₁.2.2 h21 h32 h13
    have p4 := hprod v₂.1 v₁.2.1 v₃.2.2 h21 h12 h33
    have p5 := hprod v₃.1 v₁.2.1 v₂.2.2 h31 h12 h23
    have p6 := hprod v₃.1 v₂.2.1 v₁.2.2 h31 h22 h13
    omega
  have hsub : (P.filter fun (p : ℕ) ↦
      (p : ℤ) ∣ c + a₁ * (u₀.1 : ℤ) + a₂ * (u₀.2.1 : ℤ) + a₃ * (u₀.2.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2.1 : ℤ) + a₃ * (u₁.2.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (u₂.1 : ℤ) + a₂ * (u₂.2.1 : ℤ) + a₃ * (u₂.2.2 : ℤ) ∧
      (p : ℤ) ∣ c + a₁ * (u₃.1 : ℤ) + a₂ * (u₃.2.1 : ℤ) + a₃ * (u₃.2.2 : ℤ)) ⊆
      P.filter fun p ↦ p ∣ (det3 u₀ u₁ u₂ u₃).natAbs := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpP, hd0, hd1, hd2, hd3⟩
    refine Finset.mem_filter.mpr ⟨hpP, Int.ofNat_dvd_left.mp ?_⟩
    let f : ℕ × ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
    have hid : a₁ * det3 u₀ u₁ u₂ u₃ =
        (v₂.2.1 * v₃.2.2 - v₂.2.2 * v₃.2.1) * (f u₁ - f u₀) +
        (v₃.2.1 * v₁.2.2 - v₃.2.2 * v₁.2.1) * (f u₂ - f u₀) +
        (v₁.2.1 * v₂.2.2 - v₁.2.2 * v₂.2.1) * (f u₃ - f u₀) := by
      dsimp only [f, v₁, v₂, v₃]; unfold det3 dot3 cross3 diff3; ring
    have hd : (p : ℤ) ∣ a₁ * det3 u₀ u₁ u₂ u₃ := by
      rw [hid]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_sub hd1 hd0) _)
        (dvd_mul_of_dvd_right (dvd_sub hd2 hd0) _))
        (dvd_mul_of_dvd_right (dvd_sub hd3 hd0) _)
    exact ((Nat.prime_iff_prime_int.mp (hP_prime p hpP)).dvd_or_dvd hd).resolve_left
      (hP_ndvd p hpP)
  exact (Finset.card_le_card hsub).trans (hdiv _ (Int.natAbs_pos.mpr hdet) hdet_le)

/-! ### 2. Real Asymptotic Bound for `line_pair_capacity_bound_nonzero` -/

/-- Real upper bound for the tightened 1D line pair-capacity RHS of
`line_pair_capacity_bound_nonzero`, parameterized by `C_d` (divisor-cap constant), `C_L, γ_L`
(bound on `max L₁ L₂`), and `C_log`. -/
theorem line_cap_nz_real_bound
    {n L₁ L₂ D₁ D₂ p₂_min r₁ : ℕ} {P₁ P₂ : Finset ℕ}
    {α γ_L θ₁ θ₂ C_d C_L C_log : ℝ}
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hCd : 0 < C_d) (hCL : 1 ≤ C_L) (hγL : 0 ≤ γ_L)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁) (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hD₁_le : (D₁ : ℝ) ≤ (C_d / θ₁) * (n : ℝ) ^ α)
    (hD₂_le : (D₂ : ℝ) ≤ (C_d / θ₂) * (n : ℝ) ^ α)
    (hmaxL : ((max L₁ L₂ : ℕ) : ℝ) ≤ C_L * (n : ℝ) ^ γ_L)
    (hp₂_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ))
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ)) :
    let γ_cap := max (max (2 * α + γ_L) (θ₁ + α)) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + γ_L))
    let C_cap := (1 + 2 * C_L) * (C_d / θ₁) * (C_d / θ₂) +
      C_log * (4 * (C_d / θ₂) + (2 + 4 * C_L) * Real.sqrt (2 * (r₁ : ℝ)))
    (D₁ : ℝ) * (D₂ : ℝ) +
      2 * ((max L₁ L₂ : ℕ) : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) +
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
        (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
          2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
            ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)))) ≤
      C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
  dsimp only
  set γ_cap := max (max (2 * α + γ_L) (θ₁ + α)) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + γ_L))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hClog_nn : 0 ≤ C_log :=
    nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hl1) (by linarith)
  have h1_le_γL : (1 : ℝ) ≤ (n : ℝ) ^ γ_L := Real.one_le_rpow h1n hγL
  have ht12 : (D₁ : ℝ) * (D₂ : ℝ) + 2 * ((max L₁ L₂ : ℕ) : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤
      (1 + 2 * C_L) * (C_d / θ₁) * (C_d / θ₂) * (n : ℝ) ^ γ_cap := by
    have hD12 : (D₁ : ℝ) * (D₂ : ℝ) ≤ (C_d / θ₁) * (C_d / θ₂) * (n : ℝ) ^ (2 * α) := by
      have hm := mul_le_mul hD₁_le hD₂_le (by positivity) (by positivity)
      rwa [show (C_d / θ₁) * (n : ℝ) ^ α * ((C_d / θ₂) * (n : ℝ) ^ α) =
        (C_d / θ₁) * (C_d / θ₂) * (n : ℝ) ^ (2 * α) by
          rw [two_mul, Real.rpow_add hn_pos]; ring] at hm
    have hfac : 1 + 2 * ((max L₁ L₂ : ℕ) : ℝ) ≤ (1 + 2 * C_L) * (n : ℝ) ^ γ_L := by nlinarith
    have hprod := mul_le_mul hfac hD12 (by positivity) (by positivity)
    have hrew : (1 + 2 * C_L) * (n : ℝ) ^ γ_L * ((C_d / θ₁) * (C_d / θ₂) * (n : ℝ) ^ (2 * α)) =
        (1 + 2 * C_L) * (C_d / θ₁) * (C_d / θ₂) * (n : ℝ) ^ (2 * α + γ_L) := by
      rw [Real.rpow_add hn_pos]; ring
    rw [hrew] at hprod
    have hL : (D₁ : ℝ) * (D₂ : ℝ) + 2 * ((max L₁ L₂ : ℕ) : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) =
        (1 + 2 * ((max L₁ L₂ : ℕ) : ℝ)) * ((D₁ : ℝ) * (D₂ : ℝ)) := by ring
    rw [hL]
    exact hprod.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_left _ _) (le_max_left _ _)))
      (by positivity))
  have ht3 : 4 * (P₁.card : ℝ) * (D₂ : ℝ) ≤ 4 * (C_d / θ₂) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul hP₁_le hD₂_le (by positivity) (by positivity)
    rw [show (n : ℝ) ^ θ₁ * ((C_d / θ₂) * (n : ℝ) ^ α) =
      (C_d / θ₂) * (n : ℝ) ^ (θ₁ + α) by rw [Real.rpow_add hn_pos]; ring] at hm
    have h4 : 4 * (P₁.card : ℝ) * (D₂ : ℝ) ≤ 4 * (C_d / θ₂) * (n : ℝ) ^ (θ₁ + α) := by
      have := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4); linarith
    have hle : 4 * (C_d / θ₂) * (n : ℝ) ^ (θ₁ + α) ≤ 4 * (C_d / θ₂) * (n : ℝ) ^ γ_cap :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_left _ _)))
        (by positivity)
    exact h4.trans hle
  have hsqP1 : Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) ≤
      Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2) := by
    have h1 := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hP₁_le (by positivity : (0 : ℝ) ≤ 2 * (r₁ : ℝ)))
    have h2 : Real.sqrt (2 * (r₁ : ℝ) * (n : ℝ) ^ θ₁) =
        Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ θ₁),
        ← Real.rpow_mul hn_pos.le, show θ₁ * (1 / 2) = θ₁ / 2 by ring]
    exact h1.trans_eq h2
  have hP2_div : (P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) ≤
      (n : ℝ) ^ θ₂ + 2 * C_L * (n : ℝ) ^ γ_L := by
    have hp2_pos : (0 : ℝ) < (p₂_min : ℝ) := lt_trans (by positivity) hp₂_gt
    have hq : (P₂.card : ℝ) / (p₂_min : ℝ) ≤ 2 := (div_le_iff₀ hp2_pos).mpr (by linarith)
    have hdiv2 : (P₂.card : ℝ) * (((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) ≤
        2 * C_L * (n : ℝ) ^ γ_L := by
      rw [show (P₂.card : ℝ) * (((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) =
        ((P₂.card : ℝ) / (p₂_min : ℝ)) * ((max L₁ L₂ : ℕ) : ℝ) by ring]
      exact (mul_le_mul hq hmaxL (by positivity) (by norm_num)).trans_eq (by ring)
    linarith [show (P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) =
      (P₂.card : ℝ) + (P₂.card : ℝ) * (((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) by ring]
  have ht4 : 2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
      ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))) ≤
      (2 + 4 * C_L) * Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsqP1 (by norm_num : (0 : ℝ) ≤ 2)) hP2_div
      (by positivity) (by positivity)
    have ha : (n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ θ₂ ≤ (n : ℝ) ^ γ_cap := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_left _ _) (le_max_right _ _))
    have hb : (n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ γ_L ≤ (n : ℝ) ^ γ_cap := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_right _ _))
    have hsq_nn : 0 ≤ Real.sqrt (2 * (r₁ : ℝ)) := Real.sqrt_nonneg _
    have hrew : 2 * (Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2)) *
        ((n : ℝ) ^ θ₂ + 2 * C_L * (n : ℝ) ^ γ_L) =
        Real.sqrt (2 * (r₁ : ℝ)) * (2 * ((n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ θ₂) +
          4 * C_L * ((n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ γ_L)) := by ring
    have h4CL : 2 * ((n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ θ₂) +
        4 * C_L * ((n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ γ_L) ≤ (2 + 4 * C_L) * (n : ℝ) ^ γ_cap := by
      nlinarith
    have hmul_sq := mul_le_mul_of_nonneg_left h4CL hsq_nn
    linarith
  have hlog_mul : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
      (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
        2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
          ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)))) ≤
      C_log * (4 * (C_d / θ₂) + (2 + 4 * C_L) * Real.sqrt (2 * (r₁ : ℝ))) *
        Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
    have hsum : 4 * (P₁.card : ℝ) * (D₂ : ℝ) +
        2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
          ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))) ≤
        (4 * (C_d / θ₂) + (2 + 4 * C_L) * Real.sqrt (2 * (r₁ : ℝ))) * (n : ℝ) ^ γ_cap := by
      linarith
    have hm := mul_le_mul hl1 hsum (by positivity) (by positivity)
    linarith
  have hmul_log : (1 + 2 * C_L) * (C_d / θ₁) * (C_d / θ₂) * (n : ℝ) ^ γ_cap ≤
      (1 + 2 * C_L) * (C_d / θ₁) * (C_d / θ₂) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
    nlinarith [show (0 : ℝ) ≤ (1 + 2 * C_L) * (C_d / θ₁) * (C_d / θ₂) * (n : ℝ) ^ γ_cap by
      positivity]
  linarith

/-! ### 3. Reusable Asymptotic Two-`k` 3-Band Dual-Box Closure -/

private theorem dual_box_3band_twoK_regimes_real
    {n W₁ W₂ W₃ D₂ s₁ s₃ : ℕ} {α θ₁ θ₂ θ₃ X δ C_d : ℝ} {P₁ P₃ : Finset ℕ}
    {Dstar : Finset (ℤ × ℤ)}
    (hn : 4 ≤ n)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁) (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hD₂_le : (D₂ : ℝ) ≤ (C_d / θ₂) * (n : ℝ) ^ α)
    (hge : (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - 2 * δ) ≤ ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ))
    (h4 : let Y : ℝ := (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X
      ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ≤ (s₁ : ℝ) * (s₃ : ℝ) * Y ∨
      ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s₃ + 1) ≤
        (s₁ : ℝ) ^ (s₃ + 1) * ((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) *
          (P₃.card : ℝ) ^ (s₃ + 1) * Y ^ s₃ * (D₂ : ℝ) ∨
      ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s₁ + 1) ≤
        (s₃ : ℝ) ^ (s₁ + 1) * ((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) *
          (P₁.card : ℝ) ^ (s₁ + 1) * Y ^ s₁ * (D₂ : ℝ) ∨
      ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) ≤
        ((s₁ + 1 : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
          ((s₃ + 1 : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
          (P₁.card : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
          (P₃.card : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
          Y ^ (s₁ * s₃ - 1) * (D₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1)))
    (hR1 : (s₁ : ℝ) * (s₃ : ℝ) * 401 * (n : ℝ) ^ max θ₂ X < (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - 2 * δ))
    (hR2 : (s₁ : ℝ) ^ (s₃ + 1) * ((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) * (401 : ℝ) ^ s₃ * (C_d / θ₂) *
        (n : ℝ) ^ (((s₃ + 1 : ℕ) : ℝ) * θ₃ + (s₃ : ℝ) * max θ₂ X + α) <
        (n : ℝ) ^ (((s₃ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ)))
    (hR3 : (s₃ : ℝ) ^ (s₁ + 1) * ((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) * (401 : ℝ) ^ s₁ * (C_d / θ₂) *
        (n : ℝ) ^ (((s₁ + 1 : ℕ) : ℝ) * θ₁ + (s₁ : ℝ) * max θ₂ X + α) <
        (n : ℝ) ^ (((s₁ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ)))
    (hR4 : ((s₁ + 1 : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
        ((s₃ + 1 : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
        (401 : ℝ) ^ (s₁ * s₃ - 1) * (C_d / θ₂) ^ ((s₁ + 1) + (s₃ + 1)) *
        (n : ℝ) ^ ((((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * θ₁ +
          (((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * θ₃ +
          ((s₁ * s₃ - 1 : ℕ) : ℝ) * max θ₂ X +
          (((s₁ + 1) + (s₃ + 1) : ℕ) : ℝ) * α) <
        (n : ℝ) ^ ((((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ))) :
    False := by
  dsimp only at h4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set Y : ℝ := (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X
  have hY_le : Y ≤ 401 * (n : ℝ) ^ max θ₂ X := by
    have h1 := Real.rpow_le_rpow_of_exponent_le h1n (le_max_left θ₂ X)
    have h2 := Real.rpow_le_rpow_of_exponent_le h1n (le_max_right θ₂ X)
    dsimp only [Y]; linarith
  have hpow_ge : ∀ m : ℕ, (n : ℝ) ^ ((m : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ)) ≤
      ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ m := fun m ↦ by
    rw [mul_comm, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hge m
  have hP1p : ∀ m : ℕ, (P₁.card : ℝ) ^ m ≤ (n : ℝ) ^ ((m : ℝ) * θ₁) := fun m ↦ by
    rw [mul_comm, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hP₁_le m
  have hP3p : ∀ m : ℕ, (P₃.card : ℝ) ^ m ≤ (n : ℝ) ^ ((m : ℝ) * θ₃) := fun m ↦ by
    rw [mul_comm, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hP₃_le m
  have hYpow : ∀ m : ℕ, Y ^ m ≤ (401 : ℝ) ^ m * (n : ℝ) ^ ((m : ℝ) * max θ₂ X) := fun m ↦ by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ Y) hY_le m
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ max θ₂ X), ← Real.rpow_mul hn_pos.le,
      mul_comm (max θ₂ X)] at h1
    exact h1
  rcases h4 with h1 | h2 | h3 | h4'
  · have hle : (s₁ : ℝ) * (s₃ : ℝ) * Y ≤ (s₁ : ℝ) * (s₃ : ℝ) * 401 * (n : ℝ) ^ max θ₂ X := by
      have := mul_le_mul_of_nonneg_left hY_le (by positivity : (0 : ℝ) ≤ (s₁ : ℝ) * (s₃ : ℝ))
      linarith
    linarith
  · have hRHS : (s₁ : ℝ) ^ (s₃ + 1) * ((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) * (P₃.card : ℝ) ^ (s₃ + 1) *
        Y ^ s₃ * (D₂ : ℝ) ≤
        (s₁ : ℝ) ^ (s₃ + 1) * ((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) * (401 : ℝ) ^ s₃ * (C_d / θ₂) *
          (n : ℝ) ^ (((s₃ + 1 : ℕ) : ℝ) * θ₃ + (s₃ : ℝ) * max θ₂ X + α) := by
      have hm := mul_le_mul (mul_le_mul (hP3p (s₃ + 1)) (hYpow s₃) (by positivity) (by positivity))
        hD₂_le (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm
        (show (0 : ℝ) ≤ (s₁ : ℝ) ^ (s₃ + 1) * ((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) by positivity)
      have hrp : (n : ℝ) ^ (((s₃ + 1 : ℕ) : ℝ) * θ₃ + (s₃ : ℝ) * max θ₂ X + α) =
          (n : ℝ) ^ (((s₃ + 1 : ℕ) : ℝ) * θ₃) * (n : ℝ) ^ ((s₃ : ℝ) * max θ₂ X) * (n : ℝ) ^ α := by
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]
      rw [hrp]; linarith
    have := hpow_ge (s₃ + 1); linarith
  · have hRHS : (s₃ : ℝ) ^ (s₁ + 1) * ((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) * (P₁.card : ℝ) ^ (s₁ + 1) *
        Y ^ s₁ * (D₂ : ℝ) ≤
        (s₃ : ℝ) ^ (s₁ + 1) * ((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) * (401 : ℝ) ^ s₁ * (C_d / θ₂) *
          (n : ℝ) ^ (((s₁ + 1 : ℕ) : ℝ) * θ₁ + (s₁ : ℝ) * max θ₂ X + α) := by
      have hm := mul_le_mul (mul_le_mul (hP1p (s₁ + 1)) (hYpow s₁) (by positivity) (by positivity))
        hD₂_le (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm
        (show (0 : ℝ) ≤ (s₃ : ℝ) ^ (s₁ + 1) * ((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) by positivity)
      have hrp : (n : ℝ) ^ (((s₁ + 1 : ℕ) : ℝ) * θ₁ + (s₁ : ℝ) * max θ₂ X + α) =
          (n : ℝ) ^ (((s₁ + 1 : ℕ) : ℝ) * θ₁) * (n : ℝ) ^ ((s₁ : ℝ) * max θ₂ X) * (n : ℝ) ^ α := by
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]
      rw [hrp]; linarith
    have := hpow_ge (s₁ + 1); linarith
  · set K := (s₁ + 1) * (s₃ + 1)
    set M := (s₁ + 1) + (s₃ + 1)
    have hD2p : (D₂ : ℝ) ^ M ≤ (C_d / θ₂) ^ M * (n : ℝ) ^ ((M : ℝ) * α) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg D₂) hD₂_le M
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α), ← Real.rpow_mul hn_pos.le,
        mul_comm α] at h1
      exact h1
    have hRHS : ((s₁ + 1 : ℕ) : ℝ) ^ K * ((s₃ + 1 : ℕ) : ℝ) ^ K *
        (P₁.card : ℝ) ^ K * (P₃.card : ℝ) ^ K * Y ^ (s₁ * s₃ - 1) * (D₂ : ℝ) ^ M ≤
        ((s₁ + 1 : ℕ) : ℝ) ^ K * ((s₃ + 1 : ℕ) : ℝ) ^ K *
        (401 : ℝ) ^ (s₁ * s₃ - 1) * (C_d / θ₂) ^ M *
          (n : ℝ) ^ ((K : ℝ) * θ₁ + (K : ℝ) * θ₃ +
            ((s₁ * s₃ - 1 : ℕ) : ℝ) * max θ₂ X + (M : ℝ) * α) := by
      have hm := mul_le_mul
        (mul_le_mul (mul_le_mul (hP1p K) (hP3p K) (by positivity) (by positivity))
          (hYpow (s₁ * s₃ - 1)) (by positivity) (by positivity))
        hD2p (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm
        (show (0 : ℝ) ≤ ((s₁ + 1 : ℕ) : ℝ) ^ K * ((s₃ + 1 : ℕ) : ℝ) ^ K by positivity)
      have hrp : (n : ℝ) ^ ((K : ℝ) * θ₁ + (K : ℝ) * θ₃ +
            ((s₁ * s₃ - 1 : ℕ) : ℝ) * max θ₂ X + (M : ℝ) * α) =
          (n : ℝ) ^ ((K : ℝ) * θ₁) * (n : ℝ) ^ ((K : ℝ) * θ₃) *
            (n : ℝ) ^ (((s₁ * s₃ - 1 : ℕ) : ℝ) * max θ₂ X) * (n : ℝ) ^ ((M : ℝ) * α) := by
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_add hn_pos]
      rw [hrp]; linarith
    have := hpow_ge K; linarith

/-- Reusable two-`k` 3-band dual-box asymptotic upper bound: whenever `2 ≤ k₁`, `2 ≤ k₃`,
`0 < α`, `α < θ₁`, `α < θ₃`, `α < θ₂` (with NO ordering requirement between `θ₁` and `θ₃`),
`X < k₁ * θ₁`, `X < k₃ * θ₃`, and `((k₁ - 1) * (k₃ - 1) - 1) * X + (k₁ + k₃) * α < (k₁ * k₃) * θ₂`,
there exists `δ > 0` such that eventually every primitive-direction subset
`D' ⊆ nonAxisPrimDirs A B_y` of area `A * B_y ≤ n ^ X` has 3-band incidence sum strictly less than
`n ^ (θ₁ + θ₂ + θ₃ - δ)`. -/
theorem exists_dual_box_3band_twoK_lt
    {α θ₁ θ₂ θ₃ X C_d C_log : ℝ} {k₁ k₃ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₃ : 2 ≤ k₃) (hα : 0 < α) (hθ₁ : α < θ₁) (hθ₃ : α < θ₃) (hθ₂ : α < θ₂)
    (hCd : 0 < C_d) (hClog : 0 < C_log)
    (hX1 : X < (k₁ : ℝ) * θ₁) (hX3 : X < (k₃ : ℝ) * θ₃)
    (hX2 : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) * X + ((k₁ + k₃ : ℕ) : ℝ) * α <
      ((k₁ * k₃ : ℕ) : ℝ) * θ₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (A B_y D₁ D₂ D₃ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ P₃ : Finset ℕ) (D' : Finset (ℤ × ℤ)),
        P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
        P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
        P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
        (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ →
        (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
        (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
        (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) →
        (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) →
        (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) →
        (D₂ : ℝ) ≤ (C_d / θ₂) * (n : ℝ) ^ α →
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ X →
        D' ⊆ nonAxisPrimDirs A B_y →
        (∀ d ∈ D', (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁) →
        (∀ d ∈ D', (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
        (∀ d ∈ D', (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₃) →
        ((∑ d ∈ D',
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
          (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ) := by
  set s₁ := k₁ - 1; set s₃ := k₃ - 1
  have hs₁ : 1 ≤ s₁ := by omega
  have hs₃ : 1 ≤ s₃ := by omega
  have hs₁1 : s₁ + 1 = k₁ := by omega
  have hs₃1 : s₃ + 1 = k₃ := by omega
  set K := k₁ * k₃; set M := k₁ + k₃; set m := s₁ * s₃ - 1
  have hK_eq : (s₁ + 1) * (s₃ + 1) = K := by rw [hs₁1, hs₃1]
  have hM_eq : (s₁ + 1) + (s₃ + 1) = M := by rw [hs₁1, hs₃1]
  have hm_add : m + M = K := by
    have h1 : 1 ≤ s₁ * s₃ := Nat.mul_pos hs₁ hs₃
    have hmul : k₁ * k₃ = s₁ * s₃ + s₁ + s₃ + 1 := by rw [← hs₁1, ← hs₃1]; ring
    dsimp only [m, M, K]; omega
  have hθ₁_pos : 0 < θ₁ := lt_trans hα hθ₁
  have hθ₂_pos : 0 < θ₂ := lt_trans hα hθ₂
  have hθ₃_pos : 0 < θ₃ := lt_trans hα hθ₃
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  have hk₃_pos : (0 : ℝ) < (k₃ : ℝ) := by exact_mod_cast (by omega : 0 < k₃)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega) : 0 < K)
  have hcast_s₁ : ((s₁ : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by
    have h : ((s₁ : ℕ) : ℝ) + 1 = (k₁ : ℝ) := by exact_mod_cast hs₁1
    linarith
  have hcast_s₃ : ((s₃ : ℕ) : ℝ) = (k₃ : ℝ) - 1 := by
    have h : ((s₃ : ℕ) : ℝ) + 1 = (k₃ : ℝ) := by exact_mod_cast hs₃1
    linarith
  have hcast_K : (K : ℝ) = (k₁ : ℝ) * (k₃ : ℝ) := by exact_mod_cast rfl
  have hcast_M : (M : ℝ) = (k₁ : ℝ) + (k₃ : ℝ) := by exact_mod_cast rfl
  have hcast_m : (m : ℝ) = (K : ℝ) - (M : ℝ) := by
    have h : (m : ℝ) + (M : ℝ) = (K : ℝ) := by exact_mod_cast hm_add
    linarith
  have hX2' : (m : ℝ) * X + (M : ℝ) * α < (K : ℝ) * θ₂ := hX2
  have hX_R1 : X < θ₁ + θ₂ + θ₃ := by
    have h1 : (K : ℝ) * X < (K : ℝ) * (θ₁ + θ₂ + θ₃) := by
      have ha : (k₃ : ℝ) * X < (k₁ : ℝ) * (k₃ : ℝ) * θ₁ := by nlinarith only [hX1, hk₃_pos]
      have hb : (k₁ : ℝ) * X < (k₁ : ℝ) * (k₃ : ℝ) * θ₃ := by nlinarith only [hX3, hk₁_pos]
      rw [hcast_m, hcast_M, hcast_K] at hX2'
      rw [hcast_K]; nlinarith only [ha, hb, hX2', hα, hk₁_pos, hk₃_pos]
    exact lt_of_mul_lt_mul_left h1 hK_pos.le
  have hX_R2 : ((s₃ : ℕ) : ℝ) * X + α < (k₃ : ℝ) * (θ₁ + θ₂) := by
    have h1 : (k₁ : ℝ) * (((s₃ : ℕ) : ℝ) * X + α) < (k₁ : ℝ) * ((k₃ : ℝ) * (θ₁ + θ₂)) := by
      have ha : (k₃ : ℝ) * X < (k₁ : ℝ) * (k₃ : ℝ) * θ₁ := by nlinarith only [hX1, hk₃_pos]
      rw [hcast_m, hcast_M, hcast_K] at hX2'
      rw [hcast_s₃]; nlinarith only [ha, hX2', hα, hk₃_pos]
    exact lt_of_mul_lt_mul_left h1 hk₁_pos.le
  have hX_R3 : ((s₁ : ℕ) : ℝ) * X + α < (k₁ : ℝ) * (θ₃ + θ₂) := by
    have h1 : (k₃ : ℝ) * (((s₁ : ℕ) : ℝ) * X + α) < (k₃ : ℝ) * ((k₁ : ℝ) * (θ₃ + θ₂)) := by
      have hb : (k₁ : ℝ) * X < (k₁ : ℝ) * (k₃ : ℝ) * θ₃ := by nlinarith only [hX3, hk₁_pos]
      rw [hcast_m, hcast_M, hcast_K] at hX2'
      rw [hcast_s₁]; nlinarith only [hb, hX2', hα, hk₁_pos]
    exact lt_of_mul_lt_mul_left h1 hk₃_pos.le
  have hgap1 : 0 < (θ₁ + θ₂ + θ₃) - max θ₂ X := by
    simp only [sub_pos, max_lt_iff]; exact ⟨by linarith, hX_R1⟩
  have hgap2 : 0 < (k₃ : ℝ) * (θ₁ + θ₂ + θ₃) - ((k₃ : ℝ) * θ₃ + ((s₃ : ℕ) : ℝ) * max θ₂ X + α) := by
    have : ((s₃ : ℕ) : ℝ) * max θ₂ X + α < (k₃ : ℝ) * (θ₁ + θ₂) := by
      rcases max_cases θ₂ X with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [hcast_s₃]; nlinarith only [hθ₂, hθ₁_pos, hk₃_pos]
      · exact hX_R2
    linarith
  have hgap3 : 0 < (k₁ : ℝ) * (θ₁ + θ₂ + θ₃) - ((k₁ : ℝ) * θ₁ + ((s₁ : ℕ) : ℝ) * max θ₂ X + α) := by
    have : ((s₁ : ℕ) : ℝ) * max θ₂ X + α < (k₁ : ℝ) * (θ₃ + θ₂) := by
      rcases max_cases θ₂ X with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [hcast_s₁]; nlinarith only [hθ₂, hθ₃_pos, hk₁_pos]
      · exact hX_R3
    linarith
  have hgap4 : 0 < (K : ℝ) * (θ₁ + θ₂ + θ₃) -
      ((K : ℝ) * θ₁ + (K : ℝ) * θ₃ + (m : ℝ) * max θ₂ X + (M : ℝ) * α) := by
    have : (m : ℝ) * max θ₂ X + (M : ℝ) * α < (K : ℝ) * θ₂ := by
      rcases max_cases θ₂ X with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [hcast_m, hcast_M]; nlinarith only [hθ₂, hk₁_pos, hk₃_pos]
      · exact hX2'
    linarith
  set δ := min (min ((θ₁ + θ₂ + θ₃) - max θ₂ X)
      ((k₃ : ℝ) * (θ₁ + θ₂ + θ₃) - ((k₃ : ℝ) * θ₃ + ((s₃ : ℕ) : ℝ) * max θ₂ X + α)))
    (min ((k₁ : ℝ) * (θ₁ + θ₂ + θ₃) - ((k₁ : ℝ) * θ₁ + ((s₁ : ℕ) : ℝ) * max θ₂ X + α))
      ((K : ℝ) * (θ₁ + θ₂ + θ₃) -
        ((K : ℝ) * θ₁ + (K : ℝ) * θ₃ + (m : ℝ) * max θ₂ X + (M : ℝ) * α))) / (4 * (K : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ K)
  have hK_ge_k1 : (k₁ : ℝ) ≤ (K : ℝ) := by
    rw [hcast_K]; have h1 : (1 : ℝ) ≤ (k₃ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₃)
    nlinarith only [h1, hk₁_pos]
  have hK_ge_k3 : (k₃ : ℝ) ≤ (K : ℝ) := by
    rw [hcast_K]; have h1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₁)
    nlinarith only [h1, hk₃_pos]
  have hδ1 : max θ₂ X < θ₁ + θ₂ + θ₃ - 2 * δ := by
    have h1 : δ ≤ ((θ₁ + θ₂ + θ₃) - max θ₂ X) / (4 * (K : ℝ)) :=
      div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_left _ _)) (by positivity)
    have h2 : δ * (4 * (K : ℝ)) ≤ (θ₁ + θ₂ + θ₃) - max θ₂ X := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hδ_pos, hK_ge1]
  have hδ2 : ((s₃ + 1 : ℕ) : ℝ) * θ₃ + ((s₃ : ℕ) : ℝ) * max θ₂ X + α <
      ((s₃ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ) := by
    rw [hs₃1]
    have h1 : δ ≤ ((k₃ : ℝ) * (θ₁ + θ₂ + θ₃) -
        ((k₃ : ℝ) * θ₃ + ((s₃ : ℕ) : ℝ) * max θ₂ X + α)) / (4 * (K : ℝ)) :=
      div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_right _ _)) (by positivity)
    have h2 : δ * (4 * (K : ℝ)) ≤
        (k₃ : ℝ) * (θ₁ + θ₂ + θ₃) - ((k₃ : ℝ) * θ₃ + ((s₃ : ℕ) : ℝ) * max θ₂ X + α) :=
      (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hδ_pos, hK_ge_k3, hk₃_pos]
  have hδ3 : ((s₁ + 1 : ℕ) : ℝ) * θ₁ + ((s₁ : ℕ) : ℝ) * max θ₂ X + α <
      ((s₁ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ) := by
    rw [hs₁1]
    have h1 : δ ≤ ((k₁ : ℝ) * (θ₁ + θ₂ + θ₃) -
        ((k₁ : ℝ) * θ₁ + ((s₁ : ℕ) : ℝ) * max θ₂ X + α)) / (4 * (K : ℝ)) :=
      div_le_div_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (by positivity)
    have h2 : δ * (4 * (K : ℝ)) ≤
        (k₁ : ℝ) * (θ₁ + θ₂ + θ₃) - ((k₁ : ℝ) * θ₁ + ((s₁ : ℕ) : ℝ) * max θ₂ X + α) :=
      (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hδ_pos, hK_ge_k1, hk₁_pos]
  have hδ4 : ((((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * θ₁ + (((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * θ₃ +
      ((s₁ * s₃ - 1 : ℕ) : ℝ) * max θ₂ X + (((s₁ + 1) + (s₃ + 1) : ℕ) : ℝ) * α) <
      (((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ) := by
    rw [hK_eq, hM_eq]
    have h1 : δ ≤ ((K : ℝ) * (θ₁ + θ₂ + θ₃) -
        ((K : ℝ) * θ₁ + (K : ℝ) * θ₃ + (m : ℝ) * max θ₂ X + (M : ℝ) * α)) / (4 * (K : ℝ)) :=
      div_le_div_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (by positivity)
    have h2 : δ * (4 * (K : ℝ)) ≤ (K : ℝ) * (θ₁ + θ₂ + θ₃) -
        ((K : ℝ) * θ₁ + (K : ℝ) * θ₃ + (m : ℝ) * max θ₂ X + (M : ℝ) * α) :=
      (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hδ_pos, hK_pos]
  have hdiv1 := eventually_band_divisors_const_le (θ := θ₁) (γ_m := X) (s := s₁) (C_m := 2)
    (by norm_num) (by rw [hs₁1]; exact hX1)
  have hdiv3 := eventually_band_divisors_const_le (θ := θ₃) (γ_m := X) (s := s₃) (C_m := 2)
    (by norm_num) (by rw [hs₃1]; exact hX3)
  have hdyad := eventually_polylog_rpow_lt 3 (γ₁ := θ₁ + θ₂ + θ₃ - 2 * δ)
    (γ₂ := θ₁ + θ₂ + θ₃ - δ) (c := 1 / (8 * C_log ^ 3)) (by positivity) (by linarith)
  set C₁ : ℝ := (s₁ : ℝ) * (s₃ : ℝ) * 401
  set C₂ : ℝ := (s₁ : ℝ) ^ (s₃ + 1) * ((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) * (401 : ℝ) ^ s₃ * (C_d / θ₂)
  set C₃ : ℝ := (s₃ : ℝ) ^ (s₁ + 1) * ((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) * (401 : ℝ) ^ s₁ * (C_d / θ₂)
  set C₄ : ℝ := ((s₁ + 1 : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
    ((s₃ + 1 : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
    (401 : ℝ) ^ (s₁ * s₃ - 1) * (C_d / θ₂) ^ ((s₁ + 1) + (s₃ + 1))
  have hC1_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC2_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  have hC3_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  have hC4_pos : 0 < C₄ := by dsimp only [C₄]; positivity
  have hev1 := eventually_rpow_lt_const_mul_rpow (γ₁ := max θ₂ X) (γ₂ := θ₁ + θ₂ + θ₃ - 2 * δ)
    (c := 1 / C₁) (by positivity) hδ1
  have hev2 := eventually_rpow_lt_const_mul_rpow
    (γ₁ := ((s₃ + 1 : ℕ) : ℝ) * θ₃ + ((s₃ : ℕ) : ℝ) * max θ₂ X + α)
    (γ₂ := ((s₃ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ))
    (c := 1 / C₂) (by positivity) hδ2
  have hev3 := eventually_rpow_lt_const_mul_rpow
    (γ₁ := ((s₁ + 1 : ℕ) : ℝ) * θ₁ + ((s₁ : ℕ) : ℝ) * max θ₂ X + α)
    (γ₂ := ((s₁ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ))
    (c := 1 / C₃) (by positivity) hδ3
  have hev4 := eventually_rpow_lt_const_mul_rpow
    (γ₁ := (((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * θ₁ + (((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * θ₃ +
      ((s₁ * s₃ - 1 : ℕ) : ℝ) * max θ₂ X + (((s₁ + 1) + (s₃ + 1) : ℕ) : ℝ) * α)
    (γ₂ := (((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ))
    (c := 1 / C₄) (by positivity) hδ4
  refine ⟨δ, hδ_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hdiv1, hdiv3, hdyad, hev1, hev2, hev3, hev4]
    with n hn hd1 hd3 hdy h1 h2 h3 h4
    A B_y D₁ D₂ D₃ a₁ a₂ P₁ P₂ P₃ D'
    hP₁_sub hP₂_sub hP₃_sub hP₁_le hP₂_le hP₃_le hP₁_nd hP₂_nd hP₃_nd
    hD₂_le hl1 hl2 hl3 hAB_le hD'_sub hcap1 hcap2 hcap3
  by_contra hge_sum; push Not at hge_sum
  have hsum_pos : 0 < ∑ d ∈ D',
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
    have hposR : (0 : ℝ) < ((∑ d ∈ D',
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) :=
      lt_of_lt_of_le (by positivity) hge_sum
    exact_mod_cast hposR
  have hA_pos : 1 ≤ A := by
    by_contra h0; have hA0 : A = 0 := by omega
    have hcard0 : D'.card = 0 := Nat.eq_zero_of_le_zero
      (((Finset.card_le_card hD'_sub).trans (card_nonAxisPrimDirs_le A B_y)).trans_eq
        (by rw [hA0]; simp))
    rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty] at hsum_pos; omega
  have hB_pos : 1 ≤ B_y := by
    by_contra h0; have hB0 : B_y = 0 := by omega
    have hcard0 : D'.card = 0 := Nat.eq_zero_of_le_zero
      (((Finset.card_le_card hD'_sub).trans (card_nonAxisPrimDirs_le A B_y)).trans_eq
        (by rw [hB0]; simp))
    rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty] at hsum_pos; omega
  obtain ⟨Dstar, W₁, W₂, W₃, hDs_sub, _, _, _, _, hW₂_le, _, _, hdeg, hbuck⟩ :=
    dyadic_direction_bucket_3 hcap1 hcap2 hcap3 hsum_pos
  have hDstar_spec : ∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y := fun d hd ↦ by
    rcases Finset.mem_filter.mp (hD'_sub (hDs_sub hd)) with ⟨hprod, hprim⟩
    rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
    refine ⟨hprim, hx1, hx2, ?_, ?_⟩
    · rcases Finset.mem_union.mp hy with hyl | hyr
      · rcases Finset.mem_Icc.mp hyl with ⟨_, hb⟩; omega
      · rcases Finset.mem_Icc.mp hyr with ⟨ha, _⟩; omega
    · rcases Finset.mem_union.mp hy with hyl | hyr
      · rcases Finset.mem_Icc.mp hyl with ⟨ha, hb⟩; omega
      · rcases Finset.mem_Icc.mp hyr with ⟨ha, hb⟩; omega
  have hbox := dual_2d_projection_box_bound_twoK (by omega : 1 ≤ n) hA_pos hB_pos hs₁ hs₃ hW₂_le
    hP₁_sub hP₂_sub hP₃_sub hP₂_le hP₁_nd hP₂_nd hP₃_nd hAB_le hDstar_spec
    (fun d hd ↦ (hdeg d hd).1) (fun d hd ↦ (hdeg d hd).2.1) (fun d hd ↦ (hdeg d hd).2.2) hd1 hd3
  have hDW_ge : (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - 2 * δ) ≤ ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) := by
    by_contra hlt; push Not at hlt
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hbuck_r : ((∑ d ∈ D',
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
        8 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) *
          ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) * ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) := by
      exact_mod_cast hbuck
    have hmul_log : 8 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) *
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ 8 * C_log ^ 3 * (Real.log (n : ℝ)) ^ 3 := by
      have hm := mul_le_mul (mul_le_mul hl1 hl2 (by positivity) (by positivity)) hl3
        (by positivity) (by positivity)
      have hm8 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 8)
      linarith [show 8 * (C_log * Real.log (n : ℝ) * (C_log * Real.log (n : ℝ)) *
          (C_log * Real.log (n : ℝ))) = 8 * C_log ^ 3 * (Real.log (n : ℝ)) ^ 3 by ring]
    have hlt2 := mul_lt_mul_of_pos_left hdy (show (0 : ℝ) < 8 * C_log ^ 3 by positivity)
    rw [show 8 * C_log ^ 3 * (1 / (8 * C_log ^ 3) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ)) =
      (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ) by field_simp] at hlt2
    have hprod_lt : 8 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) *
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) * ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) <
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ) := by
      calc _ ≤ 8 * C_log ^ 3 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - 2 * δ) :=
              mul_le_mul hmul_log hlt.le (Nat.cast_nonneg _) (by positivity)
        _ = 8 * C_log ^ 3 * ((Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - 2 * δ)) := by ring
        _ < (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ) := hlt2
    linarith
  have hR1 : C₁ * (n : ℝ) ^ max θ₂ X < (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - 2 * δ) := by
    have hm := mul_lt_mul_of_pos_left h1 hC1_pos
    rwa [show C₁ * (1 / C₁ * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - 2 * δ)) =
      (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - 2 * δ) by field_simp] at hm
  have hR2 : C₂ * (n : ℝ) ^ (((s₃ + 1 : ℕ) : ℝ) * θ₃ + (s₃ : ℝ) * max θ₂ X + α) <
      (n : ℝ) ^ (((s₃ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ)) := by
    have hm := mul_lt_mul_of_pos_left h2 hC2_pos
    rwa [show C₂ * (1 / C₂ * (n : ℝ) ^ (((s₃ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ))) =
      (n : ℝ) ^ (((s₃ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ)) by field_simp] at hm
  have hR3 : C₃ * (n : ℝ) ^ (((s₁ + 1 : ℕ) : ℝ) * θ₁ + (s₁ : ℝ) * max θ₂ X + α) <
      (n : ℝ) ^ (((s₁ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ)) := by
    have hm := mul_lt_mul_of_pos_left h3 hC3_pos
    rwa [show C₃ * (1 / C₃ * (n : ℝ) ^ (((s₁ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ))) =
      (n : ℝ) ^ (((s₁ + 1 : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ)) by field_simp] at hm
  have hR4 : C₄ * (n : ℝ) ^ ((((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * θ₁ +
      (((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * θ₃ +
      ((s₁ * s₃ - 1 : ℕ) : ℝ) * max θ₂ X + (((s₁ + 1) + (s₃ + 1) : ℕ) : ℝ) * α) <
      (n : ℝ) ^ ((((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ)) := by
    have hm := mul_lt_mul_of_pos_left h4 hC4_pos
    rwa [show C₄ * (1 / C₄ * (n : ℝ) ^ ((((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) *
        (θ₁ + θ₂ + θ₃ - 2 * δ))) =
      (n : ℝ) ^ ((((s₁ + 1) * (s₃ + 1) : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃ - 2 * δ)) by field_simp] at hm
  exact dual_box_3band_twoK_regimes_real hn hP₁_le hP₃_le hD₂_le hDW_ge hbox hR1 hR2 hR3 hR4

/-- Single-`k` specialization of `exists_dual_box_3band_twoK_lt`. -/
theorem exists_dual_box_3band_lt
    {α θ₁ θ₂ θ₃ X C_d C_log : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hα : 0 < α) (hθ₁ : α < θ₁) (hθ₁₃ : θ₁ ≤ θ₃) (hθ₂ : α < θ₂)
    (hCd : 0 < C_d) (hClog : 0 < C_log)
    (hX1 : X < (k : ℝ) * θ₁)
    (hX2 : ((k - 2 : ℕ) : ℝ) * X + 2 * α < (k : ℝ) * θ₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (A B_y D₁ D₂ D₃ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ P₃ : Finset ℕ) (D' : Finset (ℤ × ℤ)),
        P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
        P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
        P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
        (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ →
        (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
        (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
        (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) →
        (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) →
        (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) →
        (D₂ : ℝ) ≤ (C_d / θ₂) * (n : ℝ) ^ α →
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ X →
        D' ⊆ nonAxisPrimDirs A B_y →
        (∀ d ∈ D', (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁) →
        (∀ d ∈ D', (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
        (∀ d ∈ D', (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₃) →
        ((∑ d ∈ D',
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
          (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hX3 : X < (k : ℝ) * θ₃ := hX1.trans_le (mul_le_mul_of_nonneg_left hθ₁₃ hk_pos.le)
  have hident : (k - 1) * (k - 1) - 1 = k * (k - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have : (m + 1) * (m + 1) - 1 = (m + 2) * m := by
      have : (m + 1) * (m + 1) = (m + 2) * m + 1 := by ring
      omega
    simpa [Nat.add_sub_cancel] using this
  have hX2' : (((k - 1) * (k - 1) - 1 : ℕ) : ℝ) * X + ((k + k : ℕ) : ℝ) * α <
      ((k * k : ℕ) : ℝ) * θ₂ := by
    rw [hident]
    have hmul := mul_lt_mul_of_pos_left hX2 hk_pos
    push_cast; linarith
  exact exists_dual_box_3band_twoK_lt hk hk hα hθ₁ (lt_of_lt_of_le hθ₁ hθ₁₃) hθ₂
    hCd hClog hX1 hX3 hX2'

/-! ### 4. Reusable 2-Band Reverse-KST Closure on Primitive-Direction Boxes -/

private theorem twoBand_reverseKST_regimes_real
    {n W₁ W₂ D₂ s : ℕ} {α θ₁ θ₂ X δ C_d : ℝ} {P₁ : Finset ℕ} {Dstar : Finset (ℤ × ℤ)}
    (hn : 4 ≤ n)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hD₂_le : (D₂ : ℝ) ≤ (C_d / θ₂) * (n : ℝ) ^ α)
    (hge : (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ))
    (h2 : let Y : ℝ := (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X
      ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤ (s : ℝ) * Y ∨
      ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ (s + 1) ≤
        ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₁.card : ℝ) ^ (s + 1) * Y ^ s * (D₂ : ℝ))
    (hR1 : (s : ℝ) * 401 * (n : ℝ) ^ max θ₂ X < (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ))
    (hR2 : ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (401 : ℝ) ^ s * (C_d / θ₂) *
        (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * θ₁ + (s : ℝ) * max θ₂ X + α) <
        (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * (θ₁ + θ₂ - 2 * δ))) :
    False := by
  dsimp only at h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set Y : ℝ := (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X
  have hY_le : Y ≤ 401 * (n : ℝ) ^ max θ₂ X := by
    have ha := Real.rpow_le_rpow_of_exponent_le h1n (le_max_left θ₂ X)
    have hb := Real.rpow_le_rpow_of_exponent_le h1n (le_max_right θ₂ X)
    dsimp only [Y]; linarith
  rcases h2 with h1 | h2'
  · have hle : (s : ℝ) * Y ≤ (s : ℝ) * 401 * (n : ℝ) ^ max θ₂ X := by
      have := mul_le_mul_of_nonneg_left hY_le (Nat.cast_nonneg s); linarith
    linarith
  · have hpow_ge : (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * (θ₁ + θ₂ - 2 * δ)) ≤
        ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ (s + 1) := by
      rw [mul_comm, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hge (s + 1)
    have hP1p : (P₁.card : ℝ) ^ (s + 1) ≤ (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * θ₁) := by
      rw [mul_comm, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hP₁_le (s + 1)
    have hYp : Y ^ s ≤ (401 : ℝ) ^ s * (n : ℝ) ^ ((s : ℝ) * max θ₂ X) := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ Y) hY_le s
      rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ max θ₂ X), ← Real.rpow_mul hn_pos.le,
        mul_comm (max θ₂ X)] at h
    have hRHS : ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₁.card : ℝ) ^ (s + 1) * Y ^ s * (D₂ : ℝ) ≤
        ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (401 : ℝ) ^ s * (C_d / θ₂) *
          (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * θ₁ + (s : ℝ) * max θ₂ X + α) := by
      have hm := mul_le_mul (mul_le_mul hP1p hYp (by positivity) (by positivity)) hD₂_le
        (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm
        (show (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ (s + 1) by positivity)
      have hrp : (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * θ₁ + (s : ℝ) * max θ₂ X + α) =
          (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * θ₁) * (n : ℝ) ^ ((s : ℝ) * max θ₂ X) * (n : ℝ) ^ α := by
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]
      rw [hrp]; linarith
    linarith

/-- Reusable 2-band reverse-KST asymptotic bound on a primitive-direction box: whenever `2 ≤ k`,
`0 < α < θ₁`, `α < θ₂`, `X < k * θ₁`, `X < θ₁ + θ₂`, and `(k - 1) * X + α < k * θ₂`, there exists
`δ > 0` such that eventually every `D' ⊆ nonAxisPrimDirs A B_y` with `A * B_y ≤ n ^ X` has
2-band incidence sum strictly less than `n ^ (θ₁ + θ₂ - δ)`. -/
theorem exists_twoBand_reverseKST_lt
    {α θ₁ θ₂ X C_d C_log : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hα : 0 < α) (hθ₁ : α < θ₁) (hθ₂ : α < θ₂)
    (hCd : 0 < C_d) (hClog : 0 < C_log)
    (hX1 : X < (k : ℝ) * θ₁) (hX_sum : X < θ₁ + θ₂)
    (hX2 : ((k - 1 : ℕ) : ℝ) * X + α < (k : ℝ) * θ₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (A B_y D₁ D₂ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ : Finset ℕ) (D' : Finset (ℤ × ℤ)),
        P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
        P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
        (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
        (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) →
        (D₂ : ℝ) ≤ (C_d / θ₂) * (n : ℝ) ^ α →
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ X →
        D' ⊆ nonAxisPrimDirs A B_y →
        (∀ d ∈ D', (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁) →
        (∀ d ∈ D', (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
        ((∑ d ∈ D',
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
          (n : ℝ) ^ (θ₁ + θ₂ - δ) := by
  set s := k - 1
  have hs1 : s + 1 = k := by omega
  have hθ₁_pos : 0 < θ₁ := lt_trans hα hθ₁
  have hθ₂_pos : 0 < θ₂ := lt_trans hα hθ₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcast_s : ((s : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : ((s : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hs1
    linarith
  have hgap1 : 0 < (θ₁ + θ₂) - max θ₂ X := by
    simp only [sub_pos, max_lt_iff]; exact ⟨by linarith, hX_sum⟩
  have hgap2 : 0 < (k : ℝ) * (θ₁ + θ₂) - ((k : ℝ) * θ₁ + ((s : ℕ) : ℝ) * max θ₂ X + α) := by
    have : ((s : ℕ) : ℝ) * max θ₂ X + α < (k : ℝ) * θ₂ := by
      rcases max_cases θ₂ X with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [hcast_s]; nlinarith
      · exact hX2
    linarith
  set δ := min ((θ₁ + θ₂) - max θ₂ X)
    ((k : ℝ) * (θ₁ + θ₂) - ((k : ℝ) * θ₁ + ((s : ℕ) : ℝ) * max θ₂ X + α)) / (4 * (k : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : max θ₂ X < θ₁ + θ₂ - 2 * δ := by
    have h1 : δ ≤ ((θ₁ + θ₂) - max θ₂ X) / (4 * (k : ℝ)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    have h2 : δ * (4 * (k : ℝ)) ≤ (θ₁ + θ₂) - max θ₂ X := (le_div_iff₀ (by positivity)).mp h1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have hδ2 : ((s + 1 : ℕ) : ℝ) * θ₁ + ((s : ℕ) : ℝ) * max θ₂ X + α <
      ((s + 1 : ℕ) : ℝ) * (θ₁ + θ₂ - 2 * δ) := by
    rw [hs1]
    have h1 : δ ≤ ((k : ℝ) * (θ₁ + θ₂) - ((k : ℝ) * θ₁ + ((s : ℕ) : ℝ) * max θ₂ X + α)) /
        (4 * (k : ℝ)) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have h2 : δ * (4 * (k : ℝ)) ≤
        (k : ℝ) * (θ₁ + θ₂) - ((k : ℝ) * θ₁ + ((s : ℕ) : ℝ) * max θ₂ X + α) :=
      (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hdiv1 := eventually_band_divisors_const_le (θ := θ₁) (γ_m := X) (s := s) (C_m := 2)
    (by norm_num) (by rw [hs1]; exact hX1)
  have hdyad := eventually_polylog_rpow_lt 2 (γ₁ := θ₁ + θ₂ - 2 * δ) (γ₂ := θ₁ + θ₂ - δ)
    (c := 1 / (4 * C_log ^ 2)) (by positivity) (by linarith)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hev1 := eventually_rpow_lt_const_mul_rpow (γ₁ := max θ₂ X) (γ₂ := θ₁ + θ₂ - 2 * δ)
    (c := 1 / ((s : ℝ) * 401)) (by positivity) hδ1
  have hev2 := eventually_rpow_lt_const_mul_rpow
    (γ₁ := ((s + 1 : ℕ) : ℝ) * θ₁ + ((s : ℕ) : ℝ) * max θ₂ X + α)
    (γ₂ := ((s + 1 : ℕ) : ℝ) * (θ₁ + θ₂ - 2 * δ))
    (c := 1 / (((s + 1 : ℕ) : ℝ) ^ (s + 1) * (401 : ℝ) ^ s * (C_d / θ₂)))
    (by positivity) hδ2
  refine ⟨δ, hδ_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hdiv1, hdyad, hev1, hev2]
    with n hn hd1 hdy h1 h2 A B_y D₁ D₂ a₁ a₂ P₁ P₂ D'
    hP₁_sub hP₂_sub hP₁_le hP₂_le hP₁_nd hP₂_nd hD₂_le hl1 hl2 hAB_le hD'_sub hcap1 hcap2
  by_contra hge_sum; push Not at hge_sum
  have hsum_pos : 0 < ∑ d ∈ D',
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
    have : (0 : ℝ) < ((∑ d ∈ D',
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) :=
      lt_of_lt_of_le (by positivity) hge_sum
    exact_mod_cast this
  have hA_pos : 1 ≤ A := by
    by_contra h0; have hA0 : A = 0 := by omega
    have hc0 : D'.card = 0 := Nat.eq_zero_of_le_zero
      (((Finset.card_le_card hD'_sub).trans (card_nonAxisPrimDirs_le A B_y)).trans_eq
        (by rw [hA0]; simp))
    rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum_pos; omega
  have hB_pos : 1 ≤ B_y := by
    by_contra h0; have hB0 : B_y = 0 := by omega
    have hc0 : D'.card = 0 := Nat.eq_zero_of_le_zero
      (((Finset.card_le_card hD'_sub).trans (card_nonAxisPrimDirs_le A B_y)).trans_eq
        (by rw [hB0]; simp))
    rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum_pos; omega
  obtain ⟨Dstar, W₁, W₂, hDs_sub, _, _, _, _, hW₂_le, hdeg, hbuck⟩ :=
    dyadic_direction_bucket hcap1 hcap2 hsum_pos
  have hDsp : ∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y := fun d hd ↦ by
    rcases Finset.mem_filter.mp (hD'_sub (hDs_sub hd)) with ⟨hprod, hprim⟩
    rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
    refine ⟨hprim, hx1, hx2, ?_, ?_⟩
    · rcases Finset.mem_union.mp hy with hyl | hyr
      · rcases Finset.mem_Icc.mp hyl with ⟨_, hb⟩; omega
      · rcases Finset.mem_Icc.mp hyr with ⟨ha, _⟩; omega
    · rcases Finset.mem_union.mp hy with hyl | hyr
      · rcases Finset.mem_Icc.mp hyl with ⟨ha, hb⟩; omega
      · rcases Finset.mem_Icc.mp hyr with ⟨ha, hb⟩; omega
  have hDW_ge : (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) := by
    by_contra hlt; push Not at hlt
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hbr : ((∑ d ∈ D',
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
        4 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) *
          ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) := by exact_mod_cast hbuck
    have hmul_log : 4 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤
        4 * C_log ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have hm := mul_le_mul hl1 hl2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show 4 * (C_log * Real.log (n : ℝ) * (C_log * Real.log (n : ℝ))) =
        4 * C_log ^ 2 * (Real.log (n : ℝ)) ^ 2 by ring]
    have hlt2 := mul_lt_mul_of_pos_left hdy (show (0 : ℝ) < 4 * C_log ^ 2 by positivity)
    rw [show 4 * C_log ^ 2 * (1 / (4 * C_log ^ 2) * (n : ℝ) ^ (θ₁ + θ₂ - δ)) =
      (n : ℝ) ^ (θ₁ + θ₂ - δ) by field_simp] at hlt2
    have hprod_lt : 4 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) *
        ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) < (n : ℝ) ^ (θ₁ + θ₂ - δ) := by
      calc _ ≤ 4 * C_log ^ 2 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) :=
              mul_le_mul hmul_log hlt.le (Nat.cast_nonneg _) (by positivity)
        _ = 4 * C_log ^ 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ)) := by ring
        _ < (n : ℝ) ^ (θ₁ + θ₂ - δ) := hlt2
    linarith
  have hcodeg := shrunken_box_codeg_le (a₂ := a₂) hP₁_sub hP₁_nd hAB_le hDsp hd1
  have hsum₂ := shrunken_box_sum_deg_le (by omega : 1 ≤ n) hA_pos hB_pos hP₂_sub hP₂_nd hP₂_le
    hAB_le hDsp (fun d hd ↦ (hdeg d hd).2)
  have hkst := twoBand_reverseKST_bound Dstar P₁ (fun d (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    (by positivity : 0 ≤ (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X) hW₂_le hsum₂
    (fun d hd ↦ (hdeg d hd).1) hcodeg
  have hR1 : (s : ℝ) * 401 * (n : ℝ) ^ max θ₂ X < (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hm := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < (s : ℝ) * 401 by positivity)
    rwa [show (s : ℝ) * 401 * (1 / ((s : ℝ) * 401) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ)) =
      (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) by field_simp] at hm
  have hR2 : ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (401 : ℝ) ^ s * (C_d / θ₂) *
      (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * θ₁ + (s : ℝ) * max θ₂ X + α) <
      (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * (θ₁ + θ₂ - 2 * δ)) := by
    have hm := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) <
      ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (401 : ℝ) ^ s * (C_d / θ₂) by positivity)
    rwa [show ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (401 : ℝ) ^ s * (C_d / θ₂) *
        (1 / (((s + 1 : ℕ) : ℝ) ^ (s + 1) * (401 : ℝ) ^ s * (C_d / θ₂)) *
          (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * (θ₁ + θ₂ - 2 * δ))) =
        (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * (θ₁ + θ₂ - 2 * δ)) by field_simp] at hm
  exact twoBand_reverseKST_regimes_real hn hP₁_le hD₂_le hDW_ge hkst hR1 hR2

end Papers.rank2_umans_wang_refutation

end
