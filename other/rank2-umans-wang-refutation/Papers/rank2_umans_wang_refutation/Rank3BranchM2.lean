module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Papers.rank2_umans_wang_refutation.Rank3PlaneGeometry
public import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic

import Papers.rank2_umans_wang_refutation.Rank3BranchM1
import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite Classification for Branch B6 (`M₂` Non-Horizontal Coplanar Triples)

This internal helper module provides the complete finite BAC-CAB dual-projection and
`L₃`-canceling kernel classification closing Branch B6 (`M₂` non-horizontal coplanar heavy
triples) of the 4-band nested rank-3 super-Chebyshev refutation:

* `Papers.rank2_umans_wang_refutation.branch_M2_nonhoriz_classification`: reduces every
  non-horizontal coplanar heavy triple `e ∈ M₂` to either the 3 surviving `r_e > 1` error terms,
  the 2D dual projection `nonAxisPrimDirs Q₂ Q₁`, the vertical-kernel constant `D₁k * D₂k * D₃k`,
  or the `L₃`-canceling kernel box `nonAxisPrimDirs Q₃ G_max`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 4. Branch B6 (`M₂` Non-Horizontal): Dual 2D Projection & `L₃`-Canceling Kernel Box -/

private theorem exists_primDir_of_ne_zero {x y : ℤ} (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ (d : ℤ × ℤ) (s : ℤ), IsPrimDir d ∧ s.natAbs = Int.gcd x y ∧ x = s * d.1 ∧ y = s * d.2 := by
  set g := Int.gcd x y
  have hg_pos : 0 < g := hne.elim (Int.gcd_pos_of_ne_zero_left y) (Int.gcd_pos_of_ne_zero_right x)
  have hx : (g : ℤ) * (x / (g : ℤ)) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
  have hy : (g : ℤ) * (y / (g : ℤ)) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
  set qx := x / (g : ℤ); set qy := y / (g : ℤ)
  have hgcd : Int.gcd qx qy = 1 := by
    set d := Int.gcd qx qy
    have hdx : ((g * d : ℕ) : ℤ) ∣ x := by
      rcases Int.gcd_dvd_left qx qy with ⟨k, hk⟩
      exact ⟨k, by rw [Nat.cast_mul, mul_assoc, ← hk, hx]⟩
    have hdy : ((g * d : ℕ) : ℤ) ∣ y := by
      rcases Int.gcd_dvd_right qx qy with ⟨k, hk⟩
      exact ⟨k, by rw [Nat.cast_mul, mul_assoc, ← hk, hy]⟩
    rcases Nat.dvd_gcd (Int.ofNat_dvd_left.mp hdx) (Int.ofNat_dvd_left.mp hdy) with ⟨k, hk⟩
    exact Nat.dvd_one.mp ⟨k, (Nat.eq_of_mul_eq_mul_left hg_pos (by
      change g = g * d * k at hk; linarith : g * (d * k) = g * 1)).symm⟩
  have hq_ne : qx ≠ 0 ∨ qy ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, mul_zero] at hx; rw [h0.2, mul_zero] at hy; exact hne.elim (· hx.symm) (· hy.symm)
  by_cases hpos : 0 < qx ∨ (qx = 0 ∧ 0 < qy)
  · exact ⟨(qx, qy), (g : ℤ), ⟨hgcd, hpos⟩, Int.natAbs_natCast g, hx.symm, hy.symm⟩
  · refine ⟨(-qx, -qy), -(g : ℤ),
      ⟨by simpa only [Int.gcd, Int.natAbs_neg] using hgcd, by omega⟩,
      by simp, by dsimp only; linarith, by dsimp only; linarith⟩

/-- **Branch B6 Finite Classification (`M₂` Non-Horizontal Coplanar Triples):**
For non-horizontal coplanar heavy triples `M₂`, assuming `13 * (L₁ * L₂ * L₃) < V * |Im(f)|`
(ruling out `a × n_e = 0`), `4 * L₁ * L₃ < V * p₂_min` and `4 * L₂ * L₃ < V * p₂_min` (killing
all 4 `p₂ ∣ r_e` cases), and `G_max < min p₁_min (min p₂_min p₃_min)` (killing all 7 `r_e > 1`
cases in the kernel subbranch `a₁ n₂ - a₂ n₁ = 0`), `M₂.card` is bounded by the sum of:
* the 3 surviving `r_e > 1` error terms (`{1, 3}`, `{1}`, `{3}`),
* the 3-band 2D dual projection sum on `nonAxisPrimDirs Q₂ Q₁` (area `≤ 16 * |B| * L₃ / V²`),
* the single vertical-kernel constant `D₁' * D₂' * D₃'`, and
* the 3-band `L₃`-canceling kernel sum on `nonAxisPrimDirs Q₃ G_max` with first coefficient `a₁`
  (area `≤ 32 * |B|² / (V² * |Im(f)|)`). -/
theorem branch_M2_nonhoriz_classification
    {L₁ L₂ L₃ H_du H_ker D₁ D₂ D₃ D₁k D₂k D₃k p₁_min p₂_min p₃_min V : ℕ} {a₁ a₂ a₃ : ℤ}
    {cOf : ℕ × ℕ × ℕ → ℤ}
    {P₁ P₂ P₃ : Finset ℕ} {M₂ : Finset (ℕ × ℕ × ℕ)}
    (hV : 1 ≤ V) (hp₁_min : 1 ≤ p₁_min) (hp₃_min : 1 ≤ p₃_min)
    (ha₁_pos : 0 < a₁) (ha₂_neg : a₂ < 0) (ha₃_ne : a₃ ≠ 0)
    (hP₁_prime : ∀ p ∈ P₁, Nat.Prime p) (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p)
    (hP₃_prime : ∀ p ∈ P₃, Nat.Prime p)
    (hP₁_ge : ∀ p ∈ P₁, p₁_min ≤ p) (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hP₃_ge : ∀ p ∈ P₃, p₃_min ≤ p)
    (hP₂_ndvd1 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) (hP₂_ndvd2 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₂)
    (hdisj13 : Disjoint P₁ P₃)
    (hno_par : 13 * (L₁ * L₂ * L₃) <
      V * ((box3 L₁ L₂ L₃).image fun u ↦
        a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card)
    (hQ2_lt : 4 * (L₁ * L₃) < V * p₂_min) (hQ1_lt : 4 * (L₂ * L₃) < V * p₂_min)
    (hGmax_lt : (8 * (L₁ * L₂ * L₃) * L₃) /
      (V * ((box3 L₁ L₂ L₃).image fun u ↦
        a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card) <
      min p₁_min (min p₂_min p₃_min))
    (hHdu : ∀ d : ℤ × ℤ, d.1.natAbs ≤ (4 * (L₁ * L₃)) / V → d.2.natAbs ≤ (4 * (L₂ * L₃)) / V →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du)
    (hHker_vert : (a₃ * (a₁ / (Int.gcd a₁ a₂ : ℤ))).natAbs ≤ H_ker)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H_du → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H_du → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hcap₃ : ∀ m : ℕ, 0 < m → m ≤ H_du → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃)
    (hcap₁k : ∀ m : ℕ, 0 < m → m ≤ H_ker → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁k)
    (hcap₂k : ∀ m : ℕ, 0 < m → m ≤ H_ker → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂k)
    (hcap₃k : ∀ m : ℕ, 0 < m → m ≤ H_ker → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃k)
    (hM_sub : M₂ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃))
    (hM_spec : ∀ e ∈ M₂,
      let Se := (box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
      V ≤ Se.card ∧ IsNonCollinear3 Se ∧
      ∃ (n : ℤ × ℤ × ℤ) (d : ℤ), IsPrimVec3 n ∧ (n.1 ≠ 0 ∨ n.2.1 ≠ 0) ∧
        ∀ u ∈ Se, onPlane3 n d u) :
    let Im := ((box3 L₁ L₂ L₃).image fun u ↦
      a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card
    let Q₁ := (4 * (L₂ * L₃)) / V
    let Q₂ := (4 * (L₁ * L₃)) / V
    let Q₃ := (4 * (L₁ * L₂)) / V
    let G_max := (8 * (L₁ * L₂ * L₃) * L₃) / (V * Im)
    let Q₁₃ := V * p₁_min * p₃_min
    let R₁ := V * p₁_min
    let R₃ := V * p₃_min
    let D_1 := (nonAxisPrimDirs ((4 * (L₁ * L₃)) / R₁) ((4 * (L₂ * L₃)) / R₁)).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
    let D_3 := (nonAxisPrimDirs ((4 * (L₁ * L₃)) / R₃) ((4 * (L₂ * L₃)) / R₃)).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
    let D_du := (nonAxisPrimDirs Q₂ Q₁).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
    let b_ker : ℤ := a₃ * (a₁ / (Int.gcd a₁ a₂ : ℤ))
    let D_ker := (nonAxisPrimDirs Q₃ G_max).filter fun d ↦
      0 < (a₁ * d.1 + b_ker * d.2).natAbs
    M₂.card ≤
      2 * ((4 * (L₁ * L₃)) / Q₁₃) * ((4 * (L₂ * L₃)) / Q₁₃) * (P₁.card * D₂ * P₃.card) +
      P₁.card * D₃ * (∑ d ∈ D_1, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
      P₃.card * D₁ * (∑ d ∈ D_3, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
      (∑ d ∈ D_du,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
      D₁k * D₂k * D₃k +
      (∑ d ∈ D_ker,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card *
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card) := by
  classical
  dsimp only
  set B := box3 L₁ L₂ L₃
  let f₀ : ℕ × ℕ × ℕ → ℤ := fun u ↦ a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
  set Im := (B.image f₀).card
  set Q₁ := (4 * (L₂ * L₃)) / V; set Q₂ := (4 * (L₁ * L₃)) / V; set Q₃ := (4 * (L₁ * L₂)) / V
  set G_max := (8 * (L₁ * L₂ * L₃) * L₃) / (V * Im)
  set Q₁₃ := V * p₁_min * p₃_min; set R₁ := V * p₁_min; set R₃ := V * p₃_min
  set g₀ : ℕ := Int.gcd a₁ a₂
  have hg₀_pos : 0 < g₀ := Int.gcd_pos_of_ne_zero_left a₂ (by omega)
  set d₀ : ℤ × ℤ := ((-a₂) / (g₀ : ℤ), a₁ / (g₀ : ℤ))
  have hd₀_mul1 : (g₀ : ℤ) * d₀.1 = -a₂ :=
    Int.mul_ediv_cancel' (dvd_neg.mpr (Int.gcd_dvd_right a₁ a₂))
  have hd₀_mul2 : (g₀ : ℤ) * d₀.2 = a₁ := Int.mul_ediv_cancel' (Int.gcd_dvd_left a₁ a₂)
  have hd₀_pos1 : 0 < d₀.1 := by nlinarith
  have hd₀_pos2 : 0 < d₀.2 := by nlinarith
  have hd₀_ker : a₁ * d₀.1 + a₂ * d₀.2 = 0 := by
    have : (g₀ : ℤ) * (a₁ * d₀.1 + a₂ * d₀.2) = 0 := by
      calc (g₀ : ℤ) * (a₁ * d₀.1 + a₂ * d₀.2)
          = a₁ * ((g₀ : ℤ) * d₀.1) + a₂ * ((g₀ : ℤ) * d₀.2) := by ring
        _ = a₁ * (-a₂) + a₂ * a₁ := by rw [hd₀_mul1, hd₀_mul2]
        _ = 0 := by ring
    exact (mul_eq_zero.mp this).resolve_left (by omega)
  have hd₀_prim : IsPrimDir d₀ := by
    refine ⟨?_, Or.inl hd₀_pos1⟩
    set k := Int.gcd d₀.1 d₀.2
    have h1 : ((g₀ * k : ℕ) : ℤ) ∣ a₁ := by
      rcases Int.gcd_dvd_right d₀.1 d₀.2 with ⟨m, hm⟩
      exact ⟨m, by rw [Nat.cast_mul, mul_assoc, ← hm, hd₀_mul2]⟩
    have h2 : ((g₀ * k : ℕ) : ℤ) ∣ a₂ := by
      rcases Int.gcd_dvd_left d₀.1 d₀.2 with ⟨m, hm⟩
      exact ⟨-m, by
        have hmul : (g₀ : ℤ) * ((k : ℤ) * m) = -a₂ := by rw [← hm, hd₀_mul1]
        rw [Nat.cast_mul]; linarith⟩
    rcases Nat.dvd_gcd (Int.ofNat_dvd_left.mp h1) (Int.ofNat_dvd_left.mp h2) with ⟨m, hm⟩
    exact Nat.dvd_one.mp ⟨m, (Nat.eq_of_mul_eq_mul_left hg₀_pos (by
      change g₀ = g₀ * k * m at hm; linarith : g₀ * (k * m) = g₀ * 1)).symm⟩
  have hIm_le_d0 : Im ≤ d₀.1.natAbs * (L₂ * L₃) + L₁ * (d₀.2.natAbs * L₃) := by
    have hker3 : dot3 (a₁, a₂, a₃) (d₀.1, d₀.2, 0) = 0 := by unfold dot3; linarith
    have hne3 : (d₀.1, d₀.2, (0 : ℤ)) ≠ (0, 0, 0) := fun h0 ↦ by
      have : d₀.1 = 0 := congrArg Prod.fst h0; omega
    have h := card_image_3d_le_of_kernel_vec (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (c₀ := 0) hne3 hker3
    dsimp only at h; simp only [zero_add] at h
    calc Im ≤ d₀.1.natAbs * L₂ * L₃ + L₁ * d₀.2.natAbs * L₃ + L₁ * L₂ * (0 : ℤ).natAbs := h
      _ = d₀.1.natAbs * (L₂ * L₃) + L₁ * (d₀.2.natAbs * L₃) := by simp; ring
  set b_ker : ℤ := a₃ * d₀.2
  have hb_ker_ne0 : b_ker ≠ 0 := mul_ne_zero ha₃_ne (by omega)
  set D_13 := (nonAxisPrimDirs ((4 * (L₁ * L₃)) / Q₁₃) ((4 * (L₂ * L₃)) / Q₁₃)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
  set D_1 := (nonAxisPrimDirs ((4 * (L₁ * L₃)) / R₁) ((4 * (L₂ * L₃)) / R₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
  set D_3 := (nonAxisPrimDirs ((4 * (L₁ * L₃)) / R₃) ((4 * (L₂ * L₃)) / R₃)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
  set D_du := (nonAxisPrimDirs Q₂ Q₁).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
  set D_ker := (nonAxisPrimDirs Q₃ G_max).filter fun d ↦ 0 < (a₁ * d.1 + b_ker * d.2).natAbs
  let B_13 := D_13.biUnion fun d ↦
    P₁ ×ˢ ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₃)
  let B_1 := D_1.biUnion fun d ↦
    P₁ ×ˢ ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2))
  let B_3 := D_3.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₃)
  let B_du := D_du.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2))
  let B_vert := (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b_ker) ×ˢ
    ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b_ker) ×ˢ
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b_ker))
  let B_ker := D_ker.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2) ×ˢ
      ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2) ×ˢ
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2))
  have hM_cov : M₂ ⊆ B_13 ∪ B_1 ∪ B_3 ∪ B_du ∪ B_vert ∪ B_ker := by
    intro e he
    rcases Finset.mem_product.mp (hM_sub he) with ⟨hp1, hp23⟩
    rcases Finset.mem_product.mp hp23 with ⟨hp2, hp3⟩
    let f : ℕ × ℕ × ℕ → ℤ := fun u ↦ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
    set Se := B.filter fun u ↦ (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u
    obtain ⟨hSe_ge, hSe_nc, n, d_pl, hprim_n, hnh, hon⟩ := hM_spec e he
    have hSe_box : Se ⊆ B := Finset.filter_subset _ B
    have hV_le_B : V ≤ L₁ * L₂ * L₃ := by
      have := hSe_ge.trans (Finset.card_le_card hSe_box)
      simpa only [B, box3, Finset.card_product, Finset.card_range, mul_assoc] using this
    have hn_ne0 : n ≠ (0, 0, 0) := fun h0 ↦
      hnh.elim (fun h ↦ h (by rw [h0])) (fun h ↦ h (by rw [h0]))
    have hpack1 := planeSection_noncollinear_card_mul_dvd_le (q := 1) hSe_box hprim_n hon hSe_nc
      (fun _ _ _ _ _ _ _ _ ↦ one_dvd _)
    simp only [mul_one] at hpack1
    have hn1_bd : V * n.1.natAbs ≤ 4 * (L₂ * L₃) :=
      (Nat.mul_le_mul_right _ hSe_ge).trans hpack1.1
    have hn2_bd : V * n.2.1.natAbs ≤ 4 * (L₁ * L₃) :=
      (Nat.mul_le_mul_right _ hSe_ge).trans hpack1.2.1
    have hn3_bd : V * n.2.2.natAbs ≤ 4 * (L₁ * L₂) :=
      (Nat.mul_le_mul_right _ hSe_ge).trans hpack1.2.2
    have hcr_ne : cross3 (a₁, a₂, a₃) n ≠ (0, 0, 0) := by
      intro hpar
      have him := card_image_3d_le_of_parallel_normal (L₁ := L₁) (L₂ := L₂) (L₃ := L₃)
        (c₀ := 0) hn_ne0 hpar
      simp only [zero_add] at him
      have hmul : V * Im ≤ V + 12 * (L₁ * L₂ * L₃) := by
        calc V * Im ≤ V * (1 + n.1.natAbs * L₁ + n.2.1.natAbs * L₂ + n.2.2.natAbs * L₃) :=
                Nat.mul_le_mul_left V him
          _ = V + (V * n.1.natAbs) * L₁ + (V * n.2.1.natAbs) * L₂ + (V * n.2.2.natAbs) * L₃ := by
                ring
          _ ≤ V + (4 * (L₂ * L₃)) * L₁ + (4 * (L₁ * L₃)) * L₂ + (4 * (L₁ * L₂)) * L₃ :=
                Nat.add_le_add (Nat.add_le_add
                  (Nat.add_le_add_left (Nat.mul_le_mul_right L₁ hn1_bd) V)
                  (Nat.mul_le_mul_right L₂ hn2_bd)) (Nat.mul_le_mul_right L₃ hn3_bd)
          _ = V + 12 * (L₁ * L₂ * L₃) := by ring
      omega
    have hbaccab : ∀ p : ℕ, (∀ u ∈ Se, (p : ℤ) ∣ f u) →
        ∀ u ∈ Se, ∀ v ∈ Se, ∀ w ∈ Se, ∀ g : ℤ,
          cross3 (diff3 u v) (diff3 u w) = (g * n.1, g * n.2.1, g * n.2.2) →
          (p : ℤ) ∣ g * (a₁ * n.2.1 - a₂ * n.1) ∧ (p : ℤ) ∣ g * (a₁ * n.2.2 - a₃ * n.1) := by
      intro p hp u hu v hv w hw g hg
      have h1 : (p : ℤ) ∣ dot3 (a₁, a₂, a₃) (diff3 u v) := by
        have : dot3 (a₁, a₂, a₃) (diff3 u v) = f v - f u := by
          unfold dot3 diff3; dsimp only [f]; ring
        rw [this]; exact dvd_sub (hp v hv) (hp u hu)
      have h2 : (p : ℤ) ∣ dot3 (a₁, a₂, a₃) (diff3 u w) := by
        have : dot3 (a₁, a₂, a₃) (diff3 u w) = f w - f u := by
          unfold dot3 diff3; dsimp only [f]; ring
        rw [this]; exact dvd_sub (hp w hw) (hp u hu)
      have hc1 : g * n.1 = (cross3 (diff3 u v) (diff3 u w)).1 := (congrArg Prod.fst hg).symm
      have hc2 : g * n.2.1 = (cross3 (diff3 u v) (diff3 u w)).2.1 :=
        (congrArg (fun x ↦ x.2.1) hg).symm
      have hc3 : g * n.2.2 = (cross3 (diff3 u v) (diff3 u w)).2.2 :=
        (congrArg (fun x ↦ x.2.2) hg).symm
      constructor
      · have hid : g * (a₁ * n.2.1 - a₂ * n.1) =
            dot3 (a₁, a₂, a₃) (diff3 u w) * (diff3 u v).2.2 -
              dot3 (a₁, a₂, a₃) (diff3 u v) * (diff3 u w).2.2 := by
          rw [show g * (a₁ * n.2.1 - a₂ * n.1) = a₁ * (g * n.2.1) - a₂ * (g * n.1) by ring,
            hc1, hc2]
          unfold dot3 cross3 diff3; ring
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
      · have hid : g * (a₁ * n.2.2 - a₃ * n.1) =
            dot3 (a₁, a₂, a₃) (diff3 u v) * (diff3 u w).2.1 -
              dot3 (a₁, a₂, a₃) (diff3 u w) * (diff3 u v).2.1 := by
          rw [show g * (a₁ * n.2.2 - a₃ * n.1) = a₁ * (g * n.2.2) - a₃ * (g * n.1) by ring,
            hc1, hc3]
          unfold dot3 cross3 diff3; ring
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
    have hnh' : n.2.1 ≠ 0 ∨ -n.1 ≠ 0 := by rcases hnh with h | h <;> [right; left] <;> omega
    obtain ⟨d, s, hd_prim, hs_abs, hdn2, hdn1⟩ := exists_primDir_of_ne_zero hnh'
    have hgn_eq : s.natAbs = Int.gcd n.1 n.2.1 := by
      rw [hs_abs]; simpa only [Int.gcd, Int.natAbs_neg] using Nat.gcd_comm n.2.1.natAbs n.1.natAbs
    have hs_pos : 1 ≤ s.natAbs := by
      rw [hgn_eq]; exact hnh.elim (Int.gcd_pos_of_ne_zero_left _) (Int.gcd_pos_of_ne_zero_right _)
    have hd_abs1 : s.natAbs * d.1.natAbs = n.2.1.natAbs := by
      simpa only [Int.natAbs_mul] using (congrArg Int.natAbs hdn2).symm
    have hd_abs2 : s.natAbs * d.2.natAbs = n.1.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_neg] using (congrArg Int.natAbs hdn1).symm
    have hlin_eq : a₁ * n.2.1 - a₂ * n.1 = s * (a₁ * d.1 + a₂ * d.2) := by
      linear_combination a₁ * hdn2 + a₂ * hdn1
    by_cases hker : a₁ * d.1 + a₂ * d.2 = 0
    · have hd_eq_d0 : d = d₀ := by
        by_contra hne
        have hdet := primDir_det_ne_zero hd_prim hd₀_prim hne
        have h0 : a₁ * (d.1 * d₀.2 - d.2 * d₀.1) = 0 := by
          linear_combination d₀.2 * hker - d.2 * hd₀_ker
        exact hdet ((mul_eq_zero.mp h0).resolve_left (by omega))
      have hG_bound : ∀ r : ℕ, 1 ≤ r →
          (∀ u ∈ Se, ∀ v ∈ Se, ∀ w ∈ Se, ∀ g : ℤ,
            cross3 (diff3 u v) (diff3 u w) = (g * n.1, g * n.2.1, g * n.2.2) → (r : ℤ) ∣ g) →
          s.natAbs * r ≤ G_max := fun r hr hrg ↦ by
        have hp := planeSection_noncollinear_card_mul_dvd_le hSe_box hprim_n hon hSe_nc hrg
        have h1 : V * (s.natAbs * r) * (d₀.1.natAbs * (L₂ * L₃)) ≤ 4 * (L₁ * L₂ * L₃) * L₃ := by
          have ha : V * (n.2.1.natAbs * r) ≤ 4 * (L₁ * L₃) :=
            (Nat.mul_le_mul_right _ hSe_ge).trans hp.2.1
          calc V * (s.natAbs * r) * (d₀.1.natAbs * (L₂ * L₃))
              = (V * (s.natAbs * d.1.natAbs * r)) * (L₂ * L₃) := by rw [hd_eq_d0]; ring
            _ = (V * (n.2.1.natAbs * r)) * (L₂ * L₃) := by rw [hd_abs1]
            _ ≤ (4 * (L₁ * L₃)) * (L₂ * L₃) := Nat.mul_le_mul_right _ ha
            _ = 4 * (L₁ * L₂ * L₃) * L₃ := by ring
        have h2 : V * (s.natAbs * r) * (L₁ * (d₀.2.natAbs * L₃)) ≤ 4 * (L₁ * L₂ * L₃) * L₃ := by
          have ha : V * (n.1.natAbs * r) ≤ 4 * (L₂ * L₃) :=
            (Nat.mul_le_mul_right _ hSe_ge).trans hp.1
          calc V * (s.natAbs * r) * (L₁ * (d₀.2.natAbs * L₃))
              = (V * (s.natAbs * d.2.natAbs * r)) * (L₁ * L₃) := by rw [hd_eq_d0]; ring
            _ = (V * (n.1.natAbs * r)) * (L₁ * L₃) := by rw [hd_abs2]
            _ ≤ (4 * (L₂ * L₃)) * (L₁ * L₃) := Nat.mul_le_mul_right _ ha
            _ = 4 * (L₁ * L₂ * L₃) * L₃ := by ring
        have htot : (s.natAbs * r) * (V * Im) ≤ 8 * (L₁ * L₂ * L₃) * L₃ := by
          calc (s.natAbs * r) * (V * Im)
              = V * (s.natAbs * r) * Im := by ring
            _ ≤ V * (s.natAbs * r) * (d₀.1.natAbs * (L₂ * L₃) + L₁ * (d₀.2.natAbs * L₃)) :=
                  Nat.mul_le_mul_left _ hIm_le_d0
            _ = V * (s.natAbs * r) * (d₀.1.natAbs * (L₂ * L₃)) +
                  V * (s.natAbs * r) * (L₁ * (d₀.2.natAbs * L₃)) := by ring
            _ ≤ 4 * (L₁ * L₂ * L₃) * L₃ + 4 * (L₁ * L₂ * L₃) * L₃ := Nat.add_le_add h1 h2
            _ = 8 * (L₁ * L₂ * L₃) * L₃ := by ring
        have hVIm_pos : 0 < V * Im := by omega
        exact (Nat.le_div_iff_mul_le hVIm_pos).mpr htot
      have hG_s : s.natAbs ≤ G_max := by
        simpa only [mul_one] using hG_bound 1 le_rfl (fun _ _ _ _ _ _ _ _ ↦ one_dvd _)
      have hker2_ne : a₁ * n.2.2 - a₃ * n.1 ≠ 0 := by
        intro h0; apply hcr_ne
        have h12 : a₁ * n.2.1 - a₂ * n.1 = 0 := by rw [hlin_eq, hker, mul_zero]
        have h23 : a₁ * (a₂ * n.2.2 - a₃ * n.2.1) = 0 := by
          linear_combination a₂ * h0 - a₃ * h12
        have h23' : a₂ * n.2.2 - a₃ * n.2.1 = 0 := (mul_eq_zero.mp h23).resolve_left (by omega)
        unfold cross3
        exact Prod.ext h23' (Prod.ext (by linarith) h12)
      have hker2_eq : a₁ * n.2.2 - a₃ * n.1 = a₁ * n.2.2 + b_ker * s := by
        have hn1_s : n.1 = -s * d₀.2 := by rw [← hd_eq_d0]; linarith
        rw [hn1_s]; dsimp only [b_ker]; ring
      have hdvd_ker : ∀ p : ℕ, Nat.Prime p → min p₁_min (min p₂_min p₃_min) ≤ p →
          (∀ u ∈ Se, (p : ℤ) ∣ f u) → (p : ℤ) ∣ a₁ * n.2.2 + b_ker * s := by
        intro p hp hp_ge hp_Se
        by_contra hnd
        have hpg : ∀ u ∈ Se, ∀ v ∈ Se, ∀ w ∈ Se, ∀ g : ℤ,
            cross3 (diff3 u v) (diff3 u w) = (g * n.1, g * n.2.1, g * n.2.2) → (p : ℤ) ∣ g := by
          intro u hu v hv w hw g hg
          have hbc := (hbaccab p hp_Se u hu v hv w hw g hg).2
          rw [hker2_eq] at hbc
          exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hbc).resolve_right hnd
        have hle := hG_bound p hp.pos hpg
        have : p ≤ s.natAbs * p := Nat.le_mul_of_pos_left p hs_pos
        omega
      have hk1 := hdvd_ker e.1 (hP₁_prime _ hp1) ((min_le_left _ _).trans (hP₁_ge _ hp1))
        (fun u hu ↦ (Finset.mem_filter.mp hu).2.1)
      have hk2 := hdvd_ker e.2.1 (hP₂_prime _ hp2)
        ((min_le_right _ _).trans ((min_le_left _ _).trans (hP₂_ge _ hp2)))
        (fun u hu ↦ (Finset.mem_filter.mp hu).2.2.1)
      have hk3 := hdvd_ker e.2.2 (hP₃_prime _ hp3)
        ((min_le_right _ _).trans ((min_le_right _ _).trans (hP₃_ge _ hp3)))
        (fun u hu ↦ (Finset.mem_filter.mp hu).2.2.2)
      have hgcd_n3s : Int.gcd n.2.2 s = 1 := by
        have h1 : Int.gcd n.2.2 s = Nat.gcd n.2.2.natAbs (Int.gcd n.1 n.2.1) := by
          rw [← hgn_eq]; rfl
        rw [h1, Nat.gcd_comm, Int.gcd, Nat.gcd_assoc]; exact hprim_n.1
      by_cases hn3 : n.2.2 = 0
      · have hs1 : s.natAbs = 1 := by
          rw [hn3] at hgcd_n3s; simpa [Int.gcd] using hgcd_n3s
        have hdiv_b : ∀ p : ℕ, (p : ℤ) ∣ a₁ * n.2.2 + b_ker * s → (p : ℤ) ∣ b_ker := fun p hp ↦ by
          rw [hn3, mul_zero, zero_add] at hp
          rcases Int.natAbs_eq_iff.mp hs1 with rfl | rfl
          · simpa using hp
          · exact dvd_neg.mp (by simpa using hp)
        refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, hdiv_b _ hk1⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp2, hdiv_b _ hk2⟩,
              Finset.mem_filter.mpr ⟨hp3, hdiv_b _ hk3⟩⟩⟩))
      · refine Finset.mem_union_right _ ?_
        have hn3_Q3 : n.2.2.natAbs ≤ Q₃ :=
          (Nat.le_div_iff_mul_le hV).mpr (by rw [mul_comm]; exact hn3_bd)
        by_cases hn3p : 0 < n.2.2
        · have hd'_prim : IsPrimDir (n.2.2, s) := ⟨hgcd_n3s, Or.inl hn3p⟩
          have hd'_mem : (n.2.2, s) ∈ D_ker := Finset.mem_filter.mpr
            ⟨mem_nonAxisPrimDirs_of_bounds hd'_prim hn3 (by omega) hn3_Q3 hG_s,
             Int.natAbs_pos.mpr (hker2_eq ▸ hker2_ne)⟩
          exact Finset.mem_biUnion.mpr ⟨(n.2.2, s), hd'_mem, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hp1, hk1⟩, Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp2, hk2⟩, Finset.mem_filter.mpr ⟨hp3, hk3⟩⟩⟩⟩
        · have hd'_prim : IsPrimDir (-n.2.2, -s) :=
            ⟨by simpa only [Int.gcd, Int.natAbs_neg] using hgcd_n3s, Or.inl (by omega)⟩
          have hlin_neg : a₁ * (-n.2.2) + b_ker * (-s) = -(a₁ * n.2.2 + b_ker * s) := by ring
          have hd'_mem : (-n.2.2, -s) ∈ D_ker := Finset.mem_filter.mpr
            ⟨mem_nonAxisPrimDirs_of_bounds hd'_prim (by omega) (by omega)
              (by simpa using hn3_Q3) (by simpa using hG_s),
             Int.natAbs_pos.mpr (by rw [hlin_neg]; exact neg_ne_zero.mpr (hker2_eq ▸ hker2_ne))⟩
          exact Finset.mem_biUnion.mpr ⟨(-n.2.2, -s), hd'_mem, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hp1, hlin_neg ▸ dvd_neg.mpr hk1⟩, Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp2, hlin_neg ▸ dvd_neg.mpr hk2⟩,
               Finset.mem_filter.mpr ⟨hp3, hlin_neg ▸ dvd_neg.mpr hk3⟩⟩⟩⟩
    · -- Non-kernel case: a₁ * d.1 + a₂ * d.2 ≠ 0
      set bd := a₁ * d.1 + a₂ * d.2
      have hbd_pos : 0 < bd.natAbs := Int.natAbs_pos.mpr hker
      have hshr_p : ∀ p : ℕ, Nat.Prime p → (∀ u ∈ Se, (p : ℤ) ∣ f u) → ¬ (p : ℤ) ∣ bd →
          V * p * d.1.natAbs ≤ 4 * (L₁ * L₃) ∧ V * p * d.2.natAbs ≤ 4 * (L₂ * L₃) := by
        intro p hp hp_Se hnd
        by_cases hps : p ∣ s.natAbs
        · rcases hps with ⟨k, hk⟩
          have h1 : V * p * d.1.natAbs ≤ V * n.2.1.natAbs := by
            rw [← hd_abs1, hk]
            calc V * p * d.1.natAbs ≤ V * p * (k * d.1.natAbs) :=
                  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by
                    by_contra hk0; rw [show k = 0 by omega, mul_zero] at hk; omega))
              _ = V * (p * k * d.1.natAbs) := by ring
          have h2 : V * p * d.2.natAbs ≤ V * n.1.natAbs := by
            rw [← hd_abs2, hk]
            calc V * p * d.2.natAbs ≤ V * p * (k * d.2.natAbs) :=
                  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by
                    by_contra hk0; rw [show k = 0 by omega, mul_zero] at hk; omega))
              _ = V * (p * k * d.2.natAbs) := by ring
          exact ⟨h1.trans hn2_bd, h2.trans hn1_bd⟩
        · have hp_s : ¬ (p : ℤ) ∣ s := fun h ↦ hps (Int.ofNat_dvd_left.mp h)
          have hpg : ∀ u ∈ Se, ∀ v ∈ Se, ∀ w ∈ Se, ∀ g : ℤ,
              cross3 (diff3 u v) (diff3 u w) = (g * n.1, g * n.2.1, g * n.2.2) → (p : ℤ) ∣ g := by
            intro u hu v hv w hw g hg
            have hbc := (hbaccab p hp_Se u hu v hv w hw g hg).1
            rw [hlin_eq, ← mul_assoc] at hbc
            have hgs := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hbc).resolve_right hnd
            exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hgs).resolve_right hp_s
          have hp_pk := planeSection_noncollinear_card_mul_dvd_le hSe_box hprim_n hon hSe_nc hpg
          have h1 : V * p * d.1.natAbs ≤ 4 * (L₁ * L₃) := by
            have ha : V * (n.2.1.natAbs * p) ≤ 4 * (L₁ * L₃) :=
              (Nat.mul_le_mul_right _ hSe_ge).trans hp_pk.2.1
            calc V * p * d.1.natAbs ≤ V * p * (s.natAbs * d.1.natAbs) :=
                  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hs_pos)
              _ = V * (n.2.1.natAbs * p) := by rw [hd_abs1]; ring
              _ ≤ 4 * (L₁ * L₃) := ha
          have h2 : V * p * d.2.natAbs ≤ 4 * (L₂ * L₃) := by
            have ha : V * (n.1.natAbs * p) ≤ 4 * (L₂ * L₃) :=
              (Nat.mul_le_mul_right _ hSe_ge).trans hp_pk.1
            calc V * p * d.2.natAbs ≤ V * p * (s.natAbs * d.2.natAbs) :=
                  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hs_pos)
              _ = V * (n.1.natAbs * p) := by rw [hd_abs2]; ring
              _ ≤ 4 * (L₂ * L₃) := ha
          exact ⟨h1, h2⟩
      have h2dvd : (e.2.1 : ℤ) ∣ bd := by
        by_contra hnd2
        obtain ⟨h1, h2⟩ := hshr_p e.2.1 (hP₂_prime _ hp2)
          (fun u hu ↦ (Finset.mem_filter.mp hu).2.2.1) hnd2
        have hge := Nat.mul_le_mul_left V (hP₂_ge _ hp2)
        have hd1_0 : d.1.natAbs = 0 := by
          by_contra hne; have : 1 ≤ d.1.natAbs := by omega
          have := Nat.mul_le_mul hge this; omega
        have hd2_0 : d.2.natAbs = 0 := by
          by_contra hne; have : 1 ≤ d.2.natAbs := by omega
          have := Nat.mul_le_mul hge this; omega
        rcases hd_prim.2 with h | ⟨_, h⟩ <;> omega
      have hna := nonAxis_of_dvd_lin2 hd_prim h2dvd (hP₂_ndvd1 _ hp2) (hP₂_ndvd2 _ hp2)
      have hd1_Q2 : d.1.natAbs ≤ Q₂ := (Nat.le_div_iff_mul_le hV).mpr (by
        calc d.1.natAbs * V = V * d.1.natAbs := mul_comm _ _
          _ ≤ V * (s.natAbs * d.1.natAbs) := Nat.mul_le_mul_left V (Nat.le_mul_of_pos_left _ hs_pos)
          _ = V * n.2.1.natAbs := by rw [hd_abs1]
          _ ≤ 4 * (L₁ * L₃) := hn2_bd)
      have hd2_Q1 : d.2.natAbs ≤ Q₁ := (Nat.le_div_iff_mul_le hV).mpr (by
        calc d.2.natAbs * V = V * d.2.natAbs := mul_comm _ _
          _ ≤ V * (s.natAbs * d.2.natAbs) := Nat.mul_le_mul_left V (Nat.le_mul_of_pos_left _ hs_pos)
          _ = V * n.1.natAbs := by rw [hd_abs2]
          _ ≤ 4 * (L₂ * L₃) := hn1_bd)
      have hbd_le : bd.natAbs ≤ H_du := hHdu d hd1_Q2 hd2_Q1
      by_cases h1 : (e.1 : ℤ) ∣ bd
      · by_cases h3 : (e.2.2 : ℤ) ∣ bd
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
              ⟨mem_nonAxisPrimDirs_of_bounds hd_prim hna.1 hna.2 hd1_Q2 hd2_Q1, hbd_pos, hbd_le⟩,
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hp2, h2dvd⟩, Finset.mem_filter.mpr ⟨hp3, h3⟩⟩⟩⟩)))
        · obtain ⟨hb1, hb2⟩ := hshr_p e.2.2 (hP₃_prime _ hp3)
            (fun u hu ↦ (Finset.mem_filter.mp hu).2.2.2) h3
          have hR3_pos : 0 < R₃ := Nat.mul_pos hV hp₃_min
          have hd1_R3 : d.1.natAbs ≤ (4 * (L₁ * L₃)) / R₃ := (Nat.le_div_iff_mul_le hR3_pos).mpr (by
            calc d.1.natAbs * R₃ = V * p₃_min * d.1.natAbs := by ring
              _ ≤ V * e.2.2 * d.1.natAbs :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V (hP₃_ge _ hp3))
              _ ≤ 4 * (L₁ * L₃) := hb1)
          have hd2_R3 : d.2.natAbs ≤ (4 * (L₂ * L₃)) / R₃ := (Nat.le_div_iff_mul_le hR3_pos).mpr (by
            calc d.2.natAbs * R₃ = V * p₃_min * d.2.natAbs := by ring
              _ ≤ V * e.2.2 * d.2.natAbs :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V (hP₃_ge _ hp3))
              _ ≤ 4 * (L₂ * L₃) := hb2)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
              ⟨mem_nonAxisPrimDirs_of_bounds hd_prim hna.1 hna.2 hd1_R3 hd2_R3, hbd_pos, hbd_le⟩,
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hp2, h2dvd⟩, hp3⟩⟩⟩))))
      · by_cases h3 : (e.2.2 : ℤ) ∣ bd
        · obtain ⟨hb1, hb2⟩ := hshr_p e.1 (hP₁_prime _ hp1)
            (fun u hu ↦ (Finset.mem_filter.mp hu).2.1) h1
          have hR1_pos : 0 < R₁ := Nat.mul_pos hV hp₁_min
          have hd1_R1 : d.1.natAbs ≤ (4 * (L₁ * L₃)) / R₁ := (Nat.le_div_iff_mul_le hR1_pos).mpr (by
            calc d.1.natAbs * R₁ = V * p₁_min * d.1.natAbs := by ring
              _ ≤ V * e.1 * d.1.natAbs :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V (hP₁_ge _ hp1))
              _ ≤ 4 * (L₁ * L₃) := hb1)
          have hd2_R1 : d.2.natAbs ≤ (4 * (L₂ * L₃)) / R₁ := (Nat.le_div_iff_mul_le hR1_pos).mpr (by
            calc d.2.natAbs * R₁ = V * p₁_min * d.2.natAbs := by ring
              _ ≤ V * e.1 * d.2.natAbs :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V (hP₁_ge _ hp1))
              _ ≤ 4 * (L₂ * L₃) := hb2)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨d, Finset.mem_filter.mpr
                ⟨mem_nonAxisPrimDirs_of_bounds hd_prim hna.1 hna.2 hd1_R1 hd2_R1, hbd_pos, hbd_le⟩,
                Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨hp2, h2dvd⟩, Finset.mem_filter.mpr ⟨hp3, h3⟩⟩⟩⟩)))))
        · -- Both e.1 ∤ bd and e.2.2 ∤ bd: combine r_g and r_12 for r = e.1 * e.2.2
          have hne13 : e.1 ≠ e.2.2 := fun heq ↦ Finset.disjoint_left.mp hdisj13 hp1 (heq ▸ hp3)
          have hcop13 : Nat.Coprime e.1 e.2.2 :=
            (Nat.coprime_primes (hP₁_prime _ hp1) (hP₃_prime _ hp3)).mpr hne13
          have hpair_bd : V * (e.1 * e.2.2) * d.1.natAbs ≤ 4 * (L₁ * L₃) ∧
              V * (e.1 * e.2.2) * d.2.natAbs ≤ 4 * (L₂ * L₃) := by
            by_cases h1s : e.1 ∣ s.natAbs
            · by_cases h3s : e.2.2 ∣ s.natAbs
              · rcases hcop13.mul_dvd_of_dvd_of_dvd h1s h3s with ⟨k, hk⟩
                have hk_pos : 1 ≤ k := by
                  by_contra hk0; rw [show k = 0 by omega, mul_zero] at hk; omega
                constructor
                · calc V * (e.1 * e.2.2) * d.1.natAbs
                      ≤ V * (e.1 * e.2.2) * (k * d.1.natAbs) :=
                        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk_pos)
                    _ = V * (e.1 * e.2.2 * k * d.1.natAbs) := by ring
                    _ = V * n.2.1.natAbs := by rw [← hk, hd_abs1]
                    _ ≤ 4 * (L₁ * L₃) := hn2_bd
                · calc V * (e.1 * e.2.2) * d.2.natAbs
                      ≤ V * (e.1 * e.2.2) * (k * d.2.natAbs) :=
                        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk_pos)
                    _ = V * (e.1 * e.2.2 * k * d.2.natAbs) := by ring
                    _ = V * n.1.natAbs := by rw [← hk, hd_abs2]
                    _ ≤ 4 * (L₂ * L₃) := hn1_bd
              · have hp3_g : ∀ u ∈ Se, ∀ v ∈ Se, ∀ w ∈ Se, ∀ g : ℤ,
                    cross3 (diff3 u v) (diff3 u w) = (g * n.1, g * n.2.1, g * n.2.2) →
                    (e.2.2 : ℤ) ∣ g := fun u hu v hv w hw g hg ↦ by
                  have hbc := (hbaccab e.2.2 (fun x hx ↦ (Finset.mem_filter.mp hx).2.2.2)
                    u hu v hv w hw g hg).1
                  rw [hlin_eq, ← mul_assoc] at hbc
                  have hp3Z := Nat.prime_iff_prime_int.mp (hP₃_prime _ hp3)
                  have hgs := (hp3Z.dvd_or_dvd hbc).resolve_right h3
                  exact (hp3Z.dvd_or_dvd hgs).resolve_right
                    (fun h ↦ h3s (Int.ofNat_dvd_left.mp h))
                have hpk := planeSection_noncollinear_card_mul_dvd_le
                  hSe_box hprim_n hon hSe_nc hp3_g
                rcases h1s with ⟨k, hk⟩
                have hk_pos : 1 ≤ k := by
                  by_contra hk0; rw [show k = 0 by omega, mul_zero] at hk; omega
                constructor
                · calc V * (e.1 * e.2.2) * d.1.natAbs
                      ≤ V * (e.1 * e.2.2) * (k * d.1.natAbs) :=
                        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk_pos)
                    _ = V * ((e.1 * k * d.1.natAbs) * e.2.2) := by ring
                    _ = V * (n.2.1.natAbs * e.2.2) := by rw [← hk, hd_abs1]
                    _ ≤ 4 * (L₁ * L₃) := (Nat.mul_le_mul_right _ hSe_ge).trans hpk.2.1
                · calc V * (e.1 * e.2.2) * d.2.natAbs
                      ≤ V * (e.1 * e.2.2) * (k * d.2.natAbs) :=
                        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk_pos)
                    _ = V * ((e.1 * k * d.2.natAbs) * e.2.2) := by ring
                    _ = V * (n.1.natAbs * e.2.2) := by rw [← hk, hd_abs2]
                    _ ≤ 4 * (L₂ * L₃) := (Nat.mul_le_mul_right _ hSe_ge).trans hpk.1
            · have hp1_g : ∀ u ∈ Se, ∀ v ∈ Se, ∀ w ∈ Se, ∀ g : ℤ,
                  cross3 (diff3 u v) (diff3 u w) = (g * n.1, g * n.2.1, g * n.2.2) →
                  (e.1 : ℤ) ∣ g := fun u hu v hv w hw g hg ↦ by
                have hbc := (hbaccab e.1 (fun x hx ↦ (Finset.mem_filter.mp hx).2.1)
                  u hu v hv w hw g hg).1
                rw [hlin_eq, ← mul_assoc] at hbc
                have hp1Z := Nat.prime_iff_prime_int.mp (hP₁_prime _ hp1)
                have hgs := (hp1Z.dvd_or_dvd hbc).resolve_right h1
                exact (hp1Z.dvd_or_dvd hgs).resolve_right
                  (fun h ↦ h1s (Int.ofNat_dvd_left.mp h))
              by_cases h3s : e.2.2 ∣ s.natAbs
              · have hpk := planeSection_noncollinear_card_mul_dvd_le
                  hSe_box hprim_n hon hSe_nc hp1_g
                rcases h3s with ⟨k, hk⟩
                have hk_pos : 1 ≤ k := by
                  by_contra hk0; rw [show k = 0 by omega, mul_zero] at hk; omega
                constructor
                · calc V * (e.1 * e.2.2) * d.1.natAbs
                      ≤ V * (e.1 * e.2.2) * (k * d.1.natAbs) :=
                        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk_pos)
                    _ = V * ((e.2.2 * k * d.1.natAbs) * e.1) := by ring
                    _ = V * (n.2.1.natAbs * e.1) := by rw [← hk, hd_abs1]
                    _ ≤ 4 * (L₁ * L₃) := (Nat.mul_le_mul_right _ hSe_ge).trans hpk.2.1
                · calc V * (e.1 * e.2.2) * d.2.natAbs
                      ≤ V * (e.1 * e.2.2) * (k * d.2.natAbs) :=
                        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk_pos)
                    _ = V * ((e.2.2 * k * d.2.natAbs) * e.1) := by ring
                    _ = V * (n.1.natAbs * e.1) := by rw [← hk, hd_abs2]
                    _ ≤ 4 * (L₂ * L₃) := (Nat.mul_le_mul_right _ hSe_ge).trans hpk.1
              · have hp13_g : ∀ u ∈ Se, ∀ v ∈ Se, ∀ w ∈ Se, ∀ g : ℤ,
                    cross3 (diff3 u v) (diff3 u w) = (g * n.1, g * n.2.1, g * n.2.2) →
                    ((e.1 * e.2.2 : ℕ) : ℤ) ∣ g := fun u hu v hv w hw g hg ↦ by
                  have hg3 : (e.2.2 : ℤ) ∣ g := by
                    have hbc := (hbaccab e.2.2 (fun x hx ↦ (Finset.mem_filter.mp hx).2.2.2)
                      u hu v hv w hw g hg).1
                    rw [hlin_eq, ← mul_assoc] at hbc
                    have hp3Z := Nat.prime_iff_prime_int.mp (hP₃_prime _ hp3)
                    have hgs := (hp3Z.dvd_or_dvd hbc).resolve_right h3
                    exact (hp3Z.dvd_or_dvd hgs).resolve_right
                      (fun h ↦ h3s (Int.ofNat_dvd_left.mp h))
                  rw [Nat.cast_mul]
                  exact hcop13.isCoprime.mul_dvd (hp1_g u hu v hv w hw g hg) hg3
                have hpk := planeSection_noncollinear_card_mul_dvd_le
                  hSe_box hprim_n hon hSe_nc hp13_g
                constructor
                · calc V * (e.1 * e.2.2) * d.1.natAbs
                      ≤ V * (e.1 * e.2.2) * (s.natAbs * d.1.natAbs) :=
                        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hs_pos)
                    _ = V * (n.2.1.natAbs * (e.1 * e.2.2)) := by rw [hd_abs1]; ring
                    _ ≤ 4 * (L₁ * L₃) := (Nat.mul_le_mul_right _ hSe_ge).trans hpk.2.1
                · calc V * (e.1 * e.2.2) * d.2.natAbs
                      ≤ V * (e.1 * e.2.2) * (s.natAbs * d.2.natAbs) :=
                        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hs_pos)
                    _ = V * (n.1.natAbs * (e.1 * e.2.2)) := by rw [hd_abs2]; ring
                    _ ≤ 4 * (L₂ * L₃) := (Nat.mul_le_mul_right _ hSe_ge).trans hpk.1
          have hQ13_pos : 0 < Q₁₃ := Nat.mul_pos (Nat.mul_pos hV hp₁_min) hp₃_min
          have hd1_13 : d.1.natAbs ≤ (4 * (L₁ * L₃)) / Q₁₃ :=
            (Nat.le_div_iff_mul_le hQ13_pos).mpr (by
            calc d.1.natAbs * Q₁₃ = V * (p₁_min * p₃_min) * d.1.natAbs := by ring
              _ ≤ V * (e.1 * e.2.2) * d.1.natAbs :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V
                      (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₃_ge _ hp3)))
              _ ≤ 4 * (L₁ * L₃) := hpair_bd.1)
          have hd2_13 : d.2.natAbs ≤ (4 * (L₂ * L₃)) / Q₁₃ :=
            (Nat.le_div_iff_mul_le hQ13_pos).mpr (by
            calc d.2.natAbs * Q₁₃ = V * (p₁_min * p₃_min) * d.2.natAbs := by ring
              _ ≤ V * (e.1 * e.2.2) * d.2.natAbs :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V
                      (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₃_ge _ hp3)))
              _ ≤ 4 * (L₂ * L₃) := hpair_bd.2)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨d, Finset.mem_filter.mpr
                ⟨mem_nonAxisPrimDirs_of_bounds hd_prim hna.1 hna.2 hd1_13 hd2_13, hbd_pos, hbd_le⟩,
                Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨hp2, h2dvd⟩, hp3⟩⟩⟩)))))
  have hcap1_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du →
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁ := fun d hpos hle ↦ by
    have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₁.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₁ _ hpos hle
  have hcap2_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du →
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂ := fun d hpos hle ↦ by
    have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₂.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₂ _ hpos hle
  have hcap3_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₃ := fun d hpos hle ↦ by
    have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₃.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₃ _ hpos hle
  have hB13 : B_13.card ≤ 2 * ((4 * (L₁ * L₃)) / Q₁₃) * ((4 * (L₂ * L₃)) / Q₁₃) *
      (P₁.card * D₂ * P₃.card) := by
    calc B_13.card ≤ ∑ d ∈ D_13,
            (P₁ ×ˢ ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₃)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D_13, (P₁.card * D₂ * P₃.card) := Finset.sum_le_sum fun d hd ↦ by
            simp only [Finset.card_product]; rw [← mul_assoc]
            exact Nat.mul_le_mul_right P₃.card (Nat.mul_le_mul_left P₁.card
              (hcap2_d d (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2))
      _ = D_13.card * (P₁.card * D₂ * P₃.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans
            (card_nonAxisPrimDirs_le _ _))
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
  have hBdu : B_du.card ≤ ∑ d ∈ D_du,
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
    refine Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ ?_)
    simp only [Finset.card_product]; ring
  have hBvert : B_vert.card ≤ D₁k * D₂k * D₃k := by
    have heq1 : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b_ker) = P₁.filter fun p ↦ p ∣ b_ker.natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    have heq2 : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b_ker) = P₂.filter fun p ↦ p ∣ b_ker.natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    have heq3 : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b_ker) = P₃.filter fun p ↦ p ∣ b_ker.natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    simp only [B_vert, Finset.card_product, heq1, heq2, heq3]
    rw [← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hcap₁k _ (Int.natAbs_pos.mpr hb_ker_ne0) hHker_vert)
      (hcap₂k _ (Int.natAbs_pos.mpr hb_ker_ne0) hHker_vert))
      (hcap₃k _ (Int.natAbs_pos.mpr hb_ker_ne0) hHker_vert)
  have hBker : B_ker.card ≤ ∑ d ∈ D_ker,
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card *
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card := by
    refine Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ ?_)
    simp only [Finset.card_product]; ring
  have hunion : M₂.card ≤
      B_13.card + B_1.card + B_3.card + B_du.card + B_vert.card + B_ker.card := by
    have h1 := (Finset.card_le_card hM_cov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (B_13 ∪ B_1 ∪ B_3 ∪ B_du) B_vert
    have h3 := Finset.card_union_le (B_13 ∪ B_1 ∪ B_3) B_du
    have h4 := Finset.card_union_le (B_13 ∪ B_1) B_3
    have h5 := Finset.card_union_le B_13 B_1
    omega
  omega

end Papers.rank2_umans_wang_refutation

end
