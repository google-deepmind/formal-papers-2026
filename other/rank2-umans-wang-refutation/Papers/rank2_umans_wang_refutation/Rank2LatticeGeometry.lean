module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete `ℤ²` Primitive-Line and Lattice-Packing Geometry

This module provides reusable discrete planar geometry lemmas on finite integer boxes
`[0, L₁) × [0, L₂)` used in zero-bounded-scale rank-2 GAP semiprime-cover lower bounds:

* `Papers.rank2_umans_wang_refutation.exists_collinear_line` and
  `Papers.rank2_umans_wang_refutation.line_eq_of_two_mem`: primitive-direction line representation
  for collinear point sets in `ℕ × ℕ`.
* `Papers.rank2_umans_wang_refutation.line_box_geometry`: arithmetic-progression parameterization
  and direction-length bounds for box intersections of primitive integer lines.
* `Papers.rank2_umans_wang_refutation.noncollinear_card_mul_prime_le`: discrete `ℤ²`
  fundamental-parallelogram packing bound `|S_p| * p ≤ 25 * L₁ * L₂` for non-collinear modular
  residue sets without any upper bound on the linear-form coefficients.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### Collinear Point Sets and Primitive Integer Lines -/

/-- Twice the signed area of the triangle `(u, v, w)` in `ℤ²`. -/
abbrev det2 (u v w : ℕ × ℕ) : ℤ :=
  ((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2) - ((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1)

/-- A finite subset of `ℕ × ℕ` is non-collinear if it contains three non-collinear points. -/
abbrev IsNonCollinear (T : Finset (ℕ × ℕ)) : Prop :=
  ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, det2 u v w ≠ 0

/-- Canonical primitive direction vector `(vx, vy) ∈ ℤ²` with `gcd(vx, vy) = 1` and
lexicographically positive orientation. -/
@[expose] def IsPrimDir (v : ℤ × ℤ) : Prop :=
  Int.gcd v.1 v.2 = 1 ∧ (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2))

/-- Incidence relation asserting that `u ∈ ℕ × ℕ` lies on the line
`ℓ.1.2 * x - ℓ.1.1 * y = ℓ.2`. -/
abbrev onLine (ℓ : (ℤ × ℤ) × ℤ) (u : ℕ × ℕ) : Prop :=
  ℓ.1.2 * (u.1 : ℤ) - ℓ.1.1 * (u.2 : ℤ) = ℓ.2

private def normDir (dx dy : ℤ) : ℤ × ℤ :=
  let g : ℤ := (Int.gcd dx dy : ℤ)
  let qx := dx / g; let qy := dy / g
  if 0 < qx ∨ (qx = 0 ∧ 0 < qy) then (qx, qy) else (-qx, -qy)

private theorem normDir_spec {dx dy : ℤ} (hne : dx ≠ 0 ∨ dy ≠ 0) :
    IsPrimDir (normDir dx dy) ∧
      ∃ s : ℤ, s ≠ 0 ∧ dx = s * (normDir dx dy).1 ∧ dy = s * (normDir dx dy).2 := by
  unfold normDir; dsimp only
  set gNat := Int.gcd dx dy
  have hg_pos : 0 < gNat := hne.elim (Int.gcd_pos_of_ne_zero_left dy)
    (Int.gcd_pos_of_ne_zero_right dx)
  have hmulx : (gNat : ℤ) * (dx / (gNat : ℤ)) = dx := Int.mul_ediv_cancel' (Int.gcd_dvd_left dx dy)
  have hmuly : (gNat : ℤ) * (dy / (gNat : ℤ)) = dy := Int.mul_ediv_cancel' (Int.gcd_dvd_right dx dy)
  set qx := dx / (gNat : ℤ); set qy := dy / (gNat : ℤ)
  have hgcd_q : Int.gcd qx qy = 1 := by
    set d := Int.gcd qx qy
    have hdx : ((gNat * d : ℕ) : ℤ) ∣ dx := by
      rcases Int.gcd_dvd_left qx qy with ⟨k, hk⟩
      exact ⟨k, by rw [Nat.cast_mul, mul_assoc, ← hk, hmulx]⟩
    have hdy : ((gNat * d : ℕ) : ℤ) ∣ dy := by
      rcases Int.gcd_dvd_right qx qy with ⟨k, hk⟩
      exact ⟨k, by rw [Nat.cast_mul, mul_assoc, ← hk, hmuly]⟩
    rcases Nat.dvd_gcd (Int.ofNat_dvd_left.mp hdx) (Int.ofNat_dvd_left.mp hdy) with ⟨k, hk⟩
    exact Nat.dvd_one.mp ⟨k, (Nat.eq_of_mul_eq_mul_left hg_pos (by
      change gNat = gNat * d * k at hk; linarith : gNat * (d * k) = gNat * 1)).symm⟩
  have hq_ne : qx ≠ 0 ∨ qy ≠ 0 := by
    by_contra hall; push Not at hall
    rw [hall.1, mul_zero] at hmulx; rw [hall.2, mul_zero] at hmuly
    exact hne.elim (· hmulx.symm) (· hmuly.symm)
  split_ifs with hpos
  · exact ⟨⟨hgcd_q, hpos⟩, (gNat : ℤ), by omega, hmulx.symm, hmuly.symm⟩
  · exact ⟨⟨by simpa only [Int.gcd, Int.natAbs_neg] using hgcd_q, by omega⟩, -(gNat : ℤ),
      by omega, by dsimp only; linarith, by dsimp only; linarith⟩

private theorem primDir_eq_of_cross_eq {v v' : ℤ × ℤ}
    (hv : IsPrimDir v) (hv' : IsPrimDir v') (hcross : v.1 * v'.2 = v.2 * v'.1) : v = v' := by
  have habs_eq : v.1.natAbs * v'.2.natAbs = v.2.natAbs * v'.1.natAbs := by
    simpa only [Int.natAbs_mul] using congrArg Int.natAbs hcross
  have h1_abs : v.1.natAbs = v'.1.natAbs := Nat.dvd_antisymm
    (Nat.Coprime.dvd_of_dvd_mul_left hv.1 ⟨v'.2.natAbs, habs_eq.symm⟩)
    (Nat.Coprime.dvd_of_dvd_mul_left hv'.1 ⟨v.2.natAbs, by linarith⟩)
  have hv1_nn : 0 ≤ v.1 := by rcases hv.2 with h | ⟨h, _⟩ <;> omega
  have hv1'_nn : 0 ≤ v'.1 := by rcases hv'.2 with h | ⟨h, _⟩ <;> omega
  have h1 : v.1 = v'.1 := by omega
  refine Prod.ext h1 ?_
  by_cases hz : v.1 = 0
  · have : 0 < v.2 := by rcases hv.2 with h | ⟨_, h⟩ <;> omega
    have : 0 < v'.2 := by rcases hv'.2 with h | ⟨_, h⟩ <;> omega
    have : v.2.natAbs = 1 := by have := hv.1; rw [hz] at this; simpa [Int.gcd] using this
    have : v'.2.natAbs = 1 := by have := hv'.1; rw [← h1, hz] at this; simpa [Int.gcd] using this
    omega
  · rw [← h1] at hcross; exact (mul_left_cancel₀ hz (by linarith : v.1 * v'.2 = v.1 * v.2)).symm

/-- Two primitive integer lines containing the same pair of distinct lattice points coincide. -/
theorem line_eq_of_two_mem {ℓ₁ ℓ₂ : (ℤ × ℤ) × ℤ} {u w : ℕ × ℕ}
    (h1 : IsPrimDir ℓ₁.1) (h2 : IsPrimDir ℓ₂.1) (hne : u ≠ w)
    (hu1 : onLine ℓ₁ u) (hw1 : onLine ℓ₁ w) (hu2 : onLine ℓ₂ u) (hw2 : onLine ℓ₂ w) : ℓ₁ = ℓ₂ := by
  have hd1 : ℓ₁.1.2 * ((w.1 : ℤ) - u.1) = ℓ₁.1.1 * ((w.2 : ℤ) - u.2) := by linarith
  have hd2 : ℓ₂.1.2 * ((w.1 : ℤ) - u.1) = ℓ₂.1.1 * ((w.2 : ℤ) - u.2) := by linarith
  have hcross : ℓ₁.1.1 * ℓ₂.1.2 = ℓ₁.1.2 * ℓ₂.1.1 := by
    by_cases hx : (w.1 : ℤ) - u.1 = 0
    · have hy : (w.2 : ℤ) - u.2 ≠ 0 := fun _ ↦ hne (Prod.ext (by omega) (by omega))
      have hprod : (ℓ₁.1.1 * ℓ₂.1.2 - ℓ₁.1.2 * ℓ₂.1.1) * ((w.2 : ℤ) - u.2) = 0 := by
        rw [show (ℓ₁.1.1 * ℓ₂.1.2 - ℓ₁.1.2 * ℓ₂.1.1) * ((w.2 : ℤ) - u.2) =
          ℓ₂.1.2 * (ℓ₁.1.1 * ((w.2 : ℤ) - u.2)) - ℓ₁.1.2 * (ℓ₂.1.1 * ((w.2 : ℤ) - u.2)) by ring,
          ← hd1, ← hd2]; ring
      linarith [(mul_eq_zero.mp hprod).resolve_right hy]
    · have hprod : (ℓ₁.1.1 * ℓ₂.1.2 - ℓ₁.1.2 * ℓ₂.1.1) * ((w.1 : ℤ) - u.1) = 0 := by
        rw [show (ℓ₁.1.1 * ℓ₂.1.2 - ℓ₁.1.2 * ℓ₂.1.1) * ((w.1 : ℤ) - u.1) =
          ℓ₁.1.1 * (ℓ₂.1.2 * ((w.1 : ℤ) - u.1)) - ℓ₂.1.1 * (ℓ₁.1.2 * ((w.1 : ℤ) - u.1)) by ring,
          hd2, hd1]; ring
      linarith [(mul_eq_zero.mp hprod).resolve_right hx]
  have hv := primDir_eq_of_cross_eq h1 h2 hcross
  exact Prod.ext hv (by rw [← hu1, ← hu2, hv])

/-- Every collinear subset of `ℕ × ℕ` with at least two points lies on a primitive integer line. -/
theorem exists_collinear_line {T : Finset (ℕ × ℕ)}
    (hcard : 2 ≤ T.card) (hcol : ¬ IsNonCollinear T) :
    ∃ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 ∧ ∀ w ∈ T, onLine ℓ w := by
  obtain ⟨u₀, hu₀, u₁, hu₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  set dx : ℤ := (u₁.1 : ℤ) - u₀.1; set dy : ℤ := (u₁.2 : ℤ) - u₀.2
  have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Prod.ext (by omega) (by omega))
  obtain ⟨hprim, s, hs_ne, hdx, hdy⟩ := normDir_spec hd_ne
  set v := normDir dx dy
  refine ⟨(v, v.2 * (u₀.1 : ℤ) - v.1 * (u₀.2 : ℤ)), hprim, fun w hw ↦ ?_⟩
  have hdet : det2 u₀ u₁ w = 0 := by by_contra hnz; exact hcol ⟨u₀, hu₀, u₁, hu₁, w, hw, hnz⟩
  have hmul : s * (v.1 * ((w.2 : ℤ) - u₀.2) - v.2 * ((w.1 : ℤ) - u₀.1)) = 0 := by
    rw [show s * (v.1 * ((w.2 : ℤ) - u₀.2) - v.2 * ((w.1 : ℤ) - u₀.1)) =
      (s * v.1) * ((w.2 : ℤ) - u₀.2) - (s * v.2) * ((w.1 : ℤ) - u₀.1) by ring, ← hdx, ← hdy]
    exact hdet
  linarith [(mul_eq_zero.mp hmul).resolve_left hs_ne]

private theorem onLine_step_param {ℓ : (ℤ × ℤ) × ℤ} {u₀ u : ℕ × ℕ}
    (hprim : IsPrimDir ℓ.1) (hu₀ : onLine ℓ u₀) (hu : onLine ℓ u) :
    ∃ t : ℤ, (u.1 : ℤ) = u₀.1 + t * ℓ.1.1 ∧ (u.2 : ℤ) = u₀.2 + t * ℓ.1.2 := by
  have hd : ℓ.1.2 * ((u.1 : ℤ) - u₀.1) = ℓ.1.1 * ((u.2 : ℤ) - u₀.2) := by linarith
  by_cases hz : ℓ.1.1 = 0
  · have hpos2 : 0 < ℓ.1.2 := by rcases hprim.2 with h | ⟨_, h⟩ <;> omega
    have hg1 : ℓ.1.2.natAbs = 1 := by have := hprim.1; rw [hz] at this; simpa [Int.gcd] using this
    have hv2 : ℓ.1.2 = 1 := by omega
    rw [hz, hv2] at hd
    exact ⟨(u.2 : ℤ) - u₀.2, by rw [hz]; omega, by rw [hv2]; omega⟩
  · obtain ⟨t, ht⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hprim.1).dvd_of_dvd_mul_left
      ⟨(u.2 : ℤ) - u₀.2, hd⟩
    exact ⟨t, by linarith, by
      linarith [mul_left_cancel₀ hz (show ℓ.1.1 * ((u.2 : ℤ) - u₀.2) = ℓ.1.1 * (t * ℓ.1.2) by
        rw [← hd, ht]; ring)]⟩

/-- Parameterization of the intersection of a primitive integer line `ℓ` with a finite box
`[0, L₁) × [0, L₂)`, yielding step bounds `k_max * |vx| < L₁`, `k_max * |vy| < L₂`, and an
in-box unit step when `1 ≤ k_max`. -/
theorem line_box_geometry {L₁ L₂ : ℕ} {ℓ : (ℤ × ℤ) × ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hprim : IsPrimDir ℓ.1)
    (hcard : 1 ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ)).card) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let Pts := B.filter (onLine ℓ)
    ∃ u_min ∈ Pts, ∃ k_max : ℕ,
      Pts.card ≤ k_max + 1 ∧ k_max * ℓ.1.1.natAbs < L₁ ∧ k_max * ℓ.1.2.natAbs < L₂ ∧
      k_max + 1 ≤ L₁ * L₂ ∧
      (∀ u ∈ Pts, ∃ k : ℕ, k ≤ k_max ∧
        (u.1 : ℤ) = u_min.1 + (k : ℤ) * ℓ.1.1 ∧ (u.2 : ℤ) = u_min.2 + (k : ℤ) * ℓ.1.2) ∧
      (1 ≤ k_max → ∃ u_step ∈ B,
        (u_step.1 : ℤ) = u_min.1 + ℓ.1.1 ∧ (u_step.2 : ℤ) = u_min.2 + ℓ.1.2) := by
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  set Pts := B.filter (onLine ℓ)
  let coord : ℕ × ℕ → ℕ := fun u ↦ if ℓ.1.1 = 0 then u.2 else u.1
  obtain ⟨u_min, hu_min, hmin⟩ := Finset.exists_min_image Pts coord (Finset.card_pos.mp (by omega))
  obtain ⟨u_max, hu_max, hmax⟩ := Finset.exists_max_image Pts coord (Finset.card_pos.mp (by omega))
  have hcoord_t : ∀ u w : ℕ × ℕ, ∀ t : ℤ,
      (w.1 : ℤ) = u.1 + t * ℓ.1.1 → (w.2 : ℤ) = u.2 + t * ℓ.1.2 →
      (coord u ≤ coord w ↔ 0 ≤ t) := by
    intro u w t h1 h2; simp only [coord]; split_ifs with hz
    · have : 0 < ℓ.1.2 := by rcases hprim.2 with h | ⟨_, h⟩ <;> omega
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · have : 0 < ℓ.1.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  obtain ⟨t_max, htm1, htm2⟩ := onLine_step_param hprim
    (Finset.mem_filter.mp hu_min).2 (Finset.mem_filter.mp hu_max).2
  have htm_nn : 0 ≤ t_max := (hcoord_t u_min u_max t_max htm1 htm2).mp (hmin u_max hu_max)
  set k_max : ℕ := t_max.toNat
  have hk_max_eq : (k_max : ℤ) = t_max := Int.toNat_of_nonneg htm_nn
  rw [← hk_max_eq] at htm1 htm2
  have hparam : ∀ u ∈ Pts, ∃ k : ℕ, k ≤ k_max ∧
      (u.1 : ℤ) = u_min.1 + (k : ℤ) * ℓ.1.1 ∧ (u.2 : ℤ) = u_min.2 + (k : ℤ) * ℓ.1.2 := fun u hu ↦ by
    obtain ⟨t, ht1, ht2⟩ := onLine_step_param hprim
      (Finset.mem_filter.mp hu_min).2 (Finset.mem_filter.mp hu).2
    have ht_nn : 0 ≤ t := (hcoord_t u_min u t ht1 ht2).mp (hmin u hu)
    have ht_le : t ≤ k_max := by
      have := (hcoord_t u u_max ((k_max : ℤ) - t) (by linarith) (by linarith)).mp (hmax u hu)
      linarith
    exact ⟨t.toNat, by omega, by rw [Int.toNat_of_nonneg ht_nn]; exact ht1,
      by rw [Int.toNat_of_nonneg ht_nn]; exact ht2⟩
  have hcard_le : Pts.card ≤ k_max + 1 := by
    refine (Finset.card_le_card (t := (Finset.range (k_max + 1)).image (fun (k : ℕ) ↦
      ((u_min.1 + (k : ℤ) * ℓ.1.1).toNat, (u_min.2 + (k : ℤ) * ℓ.1.2).toNat)))
      fun u hu ↦ ?_).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
    obtain ⟨k, hk, h1, h2⟩ := hparam u hu
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), Prod.ext (by omega) (by omega)⟩
  have hmin1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu_min).1).1
  have hmin2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu_min).1).2
  have hmax1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu_max).1).1
  have hmax2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu_max).1).2
  have hbd1 : k_max * ℓ.1.1.natAbs < L₁ := by
    have : k_max * ℓ.1.1.natAbs = ((u_max.1 : ℤ) - u_min.1).natAbs := by
      rw [show (u_max.1 : ℤ) - u_min.1 = (k_max : ℤ) * ℓ.1.1 by linarith, Int.natAbs_mul]; simp
    omega
  have hbd2 : k_max * ℓ.1.2.natAbs < L₂ := by
    have : k_max * ℓ.1.2.natAbs = ((u_max.2 : ℤ) - u_min.2).natAbs := by
      rw [show (u_max.2 : ℤ) - u_min.2 = (k_max : ℤ) * ℓ.1.2 by linarith, Int.natAbs_mul]; simp
    omega
  have hkL : k_max + 1 ≤ L₁ * L₂ := by
    rcases hprim.2 with _ | ⟨_, _⟩
    · have : k_max < L₁ := by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]
      have := Nat.le_mul_of_pos_right L₁ hL₂; omega
    · have : k_max < L₂ := by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]
      have := Nat.le_mul_of_pos_left L₂ hL₁; omega
  refine ⟨u_min, hu_min, k_max, hcard_le, hbd1, hbd2, hkL, hparam, fun hk1 ↦ ?_⟩
  have hconv : ∀ (a b d L : ℤ), 0 ≤ a → a < L → 0 ≤ b → b < L → b = a + (k_max : ℤ) * d →
      0 ≤ a + d ∧ a + d < L := fun a b d L ha haL hb hbL hba ↦ by
    by_cases hs : 0 ≤ d
    · have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ k_max by exact_mod_cast hk1) hs; omega
    · have := mul_le_mul_of_nonpos_right (show (1 : ℤ) ≤ k_max by exact_mod_cast hk1)
        (show d ≤ 0 by omega); omega
  have hstep1 := hconv u_min.1 u_max.1 ℓ.1.1 L₁ (by omega) (by omega) (by omega) (by omega) htm1
  have hstep2 := hconv u_min.2 u_max.2 ℓ.1.2 L₂ (by omega) (by omega) (by omega) (by omega) htm2
  exact ⟨(((u_min.1 : ℤ) + ℓ.1.1).toNat, ((u_min.2 : ℤ) + ℓ.1.2).toNat),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
    by omega, by omega⟩

/-- Double-counting bound: if `|Lines| ≥ 2` and every distinct pair of elements satisfies
`w ℓ₁ + w ℓ₂ ≤ K`, then `2 * ∑ ℓ ∈ Lines, w ℓ ≤ Lines.card * K`. -/
theorem pairwise_weight_cap_sum {α : Type*}
    (Lines : Finset α) (w : α → ℕ) (K : ℕ) (hM : 2 ≤ Lines.card)
    (hpair : ∀ ℓ₁ ∈ Lines, ∀ ℓ₂ ∈ Lines, ℓ₁ ≠ ℓ₂ → w ℓ₁ + w ℓ₂ ≤ K) :
    2 * ∑ ℓ ∈ Lines, w ℓ ≤ Lines.card * K := by
  classical
  have hsum_le :
      ∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines.erase ℓ₁, (w ℓ₁ + w ℓ₂) ≤
        Lines.card * ((Lines.card - 1) * K) :=
    (Finset.sum_le_sum fun ℓ₁ hℓ₁ ↦ (Finset.sum_le_sum fun ℓ₂ hℓ₂ ↦
      hpair ℓ₁ hℓ₁ ℓ₂ (Finset.mem_of_mem_erase hℓ₂) (Finset.ne_of_mem_erase hℓ₂).symm).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hℓ₁])).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hsum_eq :
      (∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines.erase ℓ₁, (w ℓ₁ + w ℓ₂)) + 2 * ∑ ℓ ∈ Lines, w ℓ =
        2 * Lines.card * ∑ ℓ ∈ Lines, w ℓ := by
    have htot : (∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines.erase ℓ₁, (w ℓ₁ + w ℓ₂)) +
        ∑ ℓ₁ ∈ Lines, (w ℓ₁ + w ℓ₁) = ∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines, (w ℓ₁ + w ℓ₂) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ by
        rw [add_comm]; exact Finset.add_sum_erase Lines (fun ℓ₂ ↦ w ℓ₁ + w ℓ₂) hℓ₁
    rw [Finset.sum_add_distrib, ← two_mul] at htot
    have hright : ∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines, (w ℓ₁ + w ℓ₂) =
        2 * Lines.card * ∑ ℓ ∈ Lines, w ℓ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
    linarith
  have hL : (Lines.card - 1) * (2 * ∑ ℓ ∈ Lines, w ℓ) + 2 * ∑ ℓ ∈ Lines, w ℓ =
      2 * Lines.card * ∑ ℓ ∈ Lines, w ℓ := by
    cases hc : Lines.card with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
  have hR : (Lines.card - 1) * (Lines.card * K) = Lines.card * ((Lines.card - 1) * K) := by ring
  exact Nat.le_of_mul_le_mul_left (by omega :
    (Lines.card - 1) * (2 * ∑ ℓ ∈ Lines, w ℓ) ≤ (Lines.card - 1) * (Lines.card * K)) (by omega)

/-- Algebraic elimination step combining `2 * V₁ ≤ M * K` and `(M - 2) * (T₀ - 1)^2 ≤ 2 * L` into
`(V₁ - K) * (T₀ - 1)^2 ≤ L * K`. -/
theorem cube_algebra_step {V₁ K M T₀ L : ℕ}
    (hMK : 2 * V₁ ≤ M * K) (hdir : (M - 2) * ((T₀ - 1) * (T₀ - 1)) ≤ 2 * L) :
    (V₁ - K) * ((T₀ - 1) * (T₀ - 1)) ≤ L * K := by
  by_cases hVK : V₁ ≤ K
  · simp [Nat.sub_eq_zero_of_le hVK]
  · have hM2 : 2 * (V₁ - K) ≤ (M - 2) * K := by
      by_cases hM : M < 2
      · have := Nat.mul_le_mul_right K (by omega : M ≤ 1); omega
      · have : (M - 2) * K + 2 * K = M * K := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
    set S := (T₀ - 1) * (T₀ - 1)
    have := Nat.mul_le_mul_right S hM2; have := Nat.mul_le_mul_left K hdir
    nlinarith

/-- Cube-law direction-counting bound on a finite box `[0, L₁) × [0, L₂)`: given a finite family
`Lines` of primitive integer lines with pairwise distinct directions (`Set.InjOn Prod.fst Lines`)
such that `2 * V₁ ≤ Lines.card * K` and every `ℓ ∈ Lines` contains at least `T₀` box points, we
have `(V₁ - K) * ((T₀ - 1) * (T₀ - 1)) ≤ (L₁ * L₂) * K`. -/
theorem collinear_lines_cube_bound {L₁ L₂ V₁ K T₀ : ℕ}
    {Lines : Finset ((ℤ × ℤ) × ℤ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hLines_prim : ∀ ℓ ∈ Lines, IsPrimDir ℓ.1)
    (hdir_inj : Set.InjOn Prod.fst (Lines : Set ((ℤ × ℤ) × ℤ)))
    (hMK : 2 * V₁ ≤ Lines.card * K)
    (hline_pts : ∀ ℓ ∈ Lines,
      T₀ ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ)).card) :
    (V₁ - K) * ((T₀ - 1) * (T₀ - 1)) ≤ (L₁ * L₂) * K := by
  classical
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  set M_L := Lines.card
  by_cases hT : T₀ ≤ 1
  · simp [show T₀ - 1 = 0 by omega]
  · set D := T₀ - 1; have hD_pos : 0 < D := by omega
    have hbox_dir : ∀ ℓ ∈ Lines, D * ℓ.1.1.natAbs < L₁ ∧ D * ℓ.1.2.natAbs < L₂ := fun ℓ hℓ ↦ by
      have := hline_pts ℓ hℓ
      obtain ⟨_, _, k_max, hkle, hbd1, hbd2, _, _, _⟩ :=
        line_box_geometry hL₁ hL₂ (hLines_prim ℓ hℓ)
          (show 1 ≤ (B.filter (onLine ℓ)).card by omega)
      change (B.filter (onLine ℓ)).card ≤ k_max + 1 at hkle
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : D ≤ k_max)) hbd1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : D ≤ k_max)) hbd2⟩
    set L_axis := Lines.filter fun ℓ ↦ ℓ.1.1 = 0 ∨ ℓ.1.2 = 0
    set L_diag := Lines.filter fun ℓ ↦ ¬ (ℓ.1.1 = 0 ∨ ℓ.1.2 = 0)
    have haxis_le : L_axis.card ≤ 2 := by
      have hsub : L_axis.image Prod.fst ⊆
          ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset _) := fun _ hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨ℓ, hℓ, rfl⟩
        have hpr := hLines_prim ℓ (Finset.mem_filter.mp hℓ).1
        rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
        · have : 0 < ℓ.1.2 := by rcases hpr.2 with h | ⟨_, h⟩ <;> omega
          have : ℓ.1.2.natAbs = 1 := by
            have := hpr.1; rw [h1] at this; simpa [Int.gcd] using this
          rw [show ℓ.1 = (0, 1) from Prod.ext h1 (by omega)]; simp
        · have : 0 < ℓ.1.1 := by rcases hpr.2 with h | ⟨_, h⟩ <;> omega
          have : ℓ.1.1.natAbs = 1 := by
            have := hpr.1; rw [h2] at this; simpa [Int.gcd] using this
          rw [show ℓ.1 = (1, 0) from Prod.ext (by omega) h2]; simp
      have hinj := hdir_inj.mono (Finset.filter_subset (fun ℓ ↦ ℓ.1.1 = 0 ∨ ℓ.1.2 = 0) Lines)
      exact (Finset.card_image_of_injOn hinj).symm.trans_le
        ((Finset.card_le_card hsub).trans (by decide))
    have hdiag_le : L_diag.card ≤ 2 * (L₁ / D) * (L₂ / D) := by
      let enc : (ℤ × ℤ) × ℤ → ℕ × Bool × ℕ :=
        fun ℓ ↦ (ℓ.1.1.natAbs, decide (0 < ℓ.1.2), ℓ.1.2.natAbs)
      set BoxEnc := Finset.Icc 1 (L₁ / D) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 (L₂ / D))
      have hsub : L_diag.image enc ⊆ BoxEnc := fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨ℓ, hℓ, rfl⟩
        have hnz := (Finset.mem_filter.mp hℓ).2; push Not at hnz
        obtain ⟨hb1, hb2⟩ := hbox_dir ℓ (Finset.mem_filter.mp hℓ).1
        have h1 : ℓ.1.1.natAbs ≤ L₁ / D :=
          (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; omega)
        have h2 : ℓ.1.2.natAbs ≤ L₂ / D :=
          (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; omega)
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hnz.1, h1⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hnz.2, h2⟩⟩⟩
      have hinj : Set.InjOn enc (L_diag : Set _) := fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by
        have h1L := (Finset.mem_filter.mp hℓ₁).1; have h2L := (Finset.mem_filter.mp hℓ₂).1
        have h1nz := (Finset.mem_filter.mp hℓ₁).2; have h2nz := (Finset.mem_filter.mp hℓ₂).2
        push Not at h1nz h2nz
        have hx1 : 0 < ℓ₁.1.1 := by rcases (hLines_prim ℓ₁ h1L).2 with h | ⟨h, _⟩ <;> omega
        have hx2 : 0 < ℓ₂.1.1 := by rcases (hLines_prim ℓ₂ h2L).2 with h | ⟨h, _⟩ <;> omega
        have h1eq : ℓ₁.1.1.natAbs = ℓ₂.1.1.natAbs := congrArg Prod.fst heq
        have h2sgn : 0 < ℓ₁.1.2 ↔ 0 < ℓ₂.1.2 :=
          decide_eq_decide.mp (congrArg (Prod.fst ∘ Prod.snd) heq)
        have h2abs : ℓ₁.1.2.natAbs = ℓ₂.1.2.natAbs := congrArg (Prod.snd ∘ Prod.snd) heq
        exact hdir_inj h1L h2L (Prod.ext (by omega) (by omega))
      calc L_diag.card = (L_diag.image enc).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ BoxEnc.card := Finset.card_le_card hsub
        _ = 2 * (L₁ / D) * (L₂ / D) := by
            simp only [BoxEnc, Finset.card_product, Nat.card_Icc, Finset.card_univ,
              Fintype.card_bool, Nat.add_sub_cancel]; ring
    have hM_le_sum : M_L ≤ 2 + 2 * (L₁ / D) * (L₂ / D) := by
      have htot : L_axis.card + L_diag.card = M_L := Finset.card_filter_add_card_filter_not
        (s := Lines) (p := fun ℓ ↦ ℓ.1.1 = 0 ∨ ℓ.1.2 = 0)
      omega
    have hdir_ineq : (M_L - 2) * (D * D) ≤ 2 * (L₁ * L₂) := by
      refine (Nat.mul_le_mul_right (D * D) (by omega :
        M_L - 2 ≤ 2 * (L₁ / D) * (L₂ / D))).trans ?_
      rw [show 2 * (L₁ / D) * (L₂ / D) * (D * D) =
        2 * (((L₁ / D) * D) * ((L₂ / D) * D)) by ring]
      have := Nat.div_mul_le_self L₁ D; have := Nat.div_mul_le_self L₂ D; gcongr
    exact cube_algebra_step hMK hdir_ineq

/-! ### Discrete `ℤ²` Lattice Basis and Parallelogram Packing (`|S_p| * p ≤ 25 * L₁ * L₂`) -/

private def vecDet (w₁ w₂ : ℤ × ℤ) : ℤ := w₁.1 * w₂.2 - w₁.2 * w₂.1

private theorem vecDet_cramer (w₁ w₂ z : ℤ × ℤ) :
    vecDet w₁ w₂ * z.1 = vecDet z w₂ * w₁.1 + vecDet w₁ z * w₂.1 ∧
      vecDet w₁ w₂ * z.2 = vecDet z w₂ * w₁.2 + vecDet w₁ z * w₂.2 := by
  unfold vecDet; exact ⟨by ring, by ring⟩

private theorem prime_dvd_vecDet_of_inLat {p : ℕ} {a₁ a₂ : ℤ} {w₁ w₂ : ℤ × ℤ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (h1 : (p : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2) (h2 : (p : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2) :
    (p : ℤ) ∣ vecDet w₁ w₂ := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd1 : (p : ℤ) ∣ a₁ * vecDet w₁ w₂ := ⟨k₁ * w₂.2 - k₂ * w₁.2, by
    unfold vecDet
    rw [show a₁ * (w₁.1 * w₂.2 - w₁.2 * w₂.1) = (a₁ * w₁.1 + a₂ * w₁.2) * w₂.2 -
      (a₁ * w₂.1 + a₂ * w₂.2) * w₁.2 by ring, hk₁, hk₂]; ring⟩
  have hdvd2 : (p : ℤ) ∣ a₂ * vecDet w₁ w₂ := ⟨k₂ * w₁.1 - k₁ * w₂.1, by
    unfold vecDet
    rw [show a₂ * (w₁.1 * w₂.2 - w₁.2 * w₂.1) = (a₁ * w₂.1 + a₂ * w₂.2) * w₁.1 -
      (a₁ * w₁.1 + a₂ * w₁.2) * w₂.1 by ring, hk₁, hk₂]; ring⟩
  by_cases ha₁ : (p : ℤ) ∣ a₁
  · exact (hprimeZ.dvd_or_dvd hdvd2).resolve_left fun ha₂ ↦ hnot ⟨ha₁, ha₂⟩
  · exact (hprimeZ.dvd_or_dvd hdvd1).resolve_left ha₁

private theorem exists_bezout_mul {p : ℕ} {a b : ℤ} (hp : Nat.Prime p) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ x : ℤ, (p : ℤ) ∣ a * x + b := by
  have hgcd : Int.gcd a (p : ℤ) = 1 :=
    ((Nat.dvd_prime hp).mp (by simpa [Int.gcd] using Nat.gcd_dvd_right a.natAbs p)).resolve_right
      fun hp' ↦ ha (hp' ▸ Int.gcd_dvd_left a (p : ℤ))
  have hbez : (1 : ℤ) = a * Int.gcdA a (p : ℤ) + (p : ℤ) * Int.gcdB a (p : ℤ) := by
    have := Int.gcd_eq_gcd_ab a (p : ℤ); rw [hgcd] at this; exact_mod_cast this
  exact ⟨-b * Int.gcdA a (p : ℤ), b * Int.gcdB a (p : ℤ), by
    have := congrArg (b * ·) hbez; linarith⟩

private theorem exists_bezout_lat_vec {p : ℕ} {a₁ a₂ : ℤ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂)) :
    ∃ e₁ e₂ : ℤ × ℤ,
      (p : ℤ) ∣ a₁ * e₁.1 + a₂ * e₁.2 ∧ (p : ℤ) ∣ a₁ * e₂.1 + a₂ * e₂.2 ∧
      vecDet e₁ e₂ = (p : ℤ) := by
  by_cases ha₁ : (p : ℤ) ∣ a₁
  · obtain ⟨b, hb⟩ := exists_bezout_mul hp (b := a₁) (fun ha₂ ↦ hnot ⟨ha₁, ha₂⟩)
    exact ⟨(1, b), (0, (p : ℤ)), by simpa only [mul_one, add_comm] using hb,
      ⟨a₂, by ring⟩, by unfold vecDet; ring⟩
  · obtain ⟨b, hb⟩ := exists_bezout_mul hp (b := a₂) ha₁
    exact ⟨((p : ℤ), 0), (b, 1), ⟨a₁, by ring⟩, by simpa only [mul_one] using hb,
      by unfold vecDet; ring⟩

private theorem exists_lat_basis_in_box {L₁ L₂ p : ℕ} {c a₁ a₂ : ℤ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hnc : IsNonCollinear
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ∃ w₁ w₂ : ℤ × ℤ,
      (p : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2 ∧ (p : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2 ∧
      |w₁.1| ≤ (L₁ : ℤ) ∧ |w₁.2| ≤ (L₂ : ℤ) ∧ |w₂.1| ≤ (L₁ : ℤ) ∧ |w₂.2| ≤ (L₂ : ℤ) ∧
      vecDet w₁ w₂ = (p : ℤ) := by
  classical
  let Pred : ℕ → Prop := fun d ↦
    0 < d ∧ ∃ w₁ w₂ : ℤ × ℤ,
      (p : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2 ∧ (p : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2 ∧
      |w₁.1| ≤ (L₁ : ℤ) ∧ |w₁.2| ≤ (L₂ : ℤ) ∧ |w₂.1| ≤ (L₁ : ℤ) ∧ |w₂.2| ≤ (L₂ : ℤ) ∧
      vecDet w₁ w₂ = (d : ℤ)
  have hex : ∃ d : ℕ, Pred d := by
    obtain ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, hdet_ne⟩ := hnc
    set v₁ : ℤ × ℤ := ((u₁.1 : ℤ) - u₀.1, (u₁.2 : ℤ) - u₀.2)
    set v₂ : ℤ × ℤ := ((u₂.1 : ℤ) - u₀.1, (u₂.2 : ℤ) - u₀.2)
    have hvd : vecDet v₁ v₂ ≠ 0 := hdet_ne
    have hv₁_lat : (p : ℤ) ∣ a₁ * v₁.1 + a₂ * v₁.2 := by
      rw [show a₁ * v₁.1 + a₂ * v₁.2 = (c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ)) -
        (c + a₁ * (u₀.1 : ℤ) + a₂ * (u₀.2 : ℤ)) by dsimp only [v₁]; ring]
      exact dvd_sub (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₀).2
    have hv₂_lat : (p : ℤ) ∣ a₁ * v₂.1 + a₂ * v₂.2 := by
      rw [show a₁ * v₂.1 + a₂ * v₂.2 = (c + a₁ * (u₂.1 : ℤ) + a₂ * (u₂.2 : ℤ)) -
        (c + a₁ * (u₀.1 : ℤ) + a₂ * (u₀.2 : ℤ)) by dsimp only [v₂]; ring]
      exact dvd_sub (Finset.mem_filter.mp hu₂).2 (Finset.mem_filter.mp hu₀).2
    have h01 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₀).1).1
    have h02 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₀).1).2
    have h11 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₁).1).1
    have h12 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₁).1).2
    have h21 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₂).1).1
    have h22 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₂).1).2
    have hv₁b : |v₁.1| ≤ (L₁ : ℤ) ∧ |v₁.2| ≤ (L₂ : ℤ) :=
      ⟨abs_le.mpr (by dsimp only [v₁]; omega), abs_le.mpr (by dsimp only [v₁]; omega)⟩
    have hv₂b : |v₂.1| ≤ (L₁ : ℤ) ∧ |v₂.2| ≤ (L₂ : ℤ) :=
      ⟨abs_le.mpr (by dsimp only [v₂]; omega), abs_le.mpr (by dsimp only [v₂]; omega)⟩
    by_cases hpos : 0 < vecDet v₁ v₂
    · exact ⟨(vecDet v₁ v₂).toNat, by omega, v₁, v₂, hv₁_lat, hv₂_lat,
        hv₁b.1, hv₁b.2, hv₂b.1, hv₂b.2, by omega⟩
    · have : vecDet v₂ v₁ = -vecDet v₁ v₂ := by unfold vecDet; ring
      exact ⟨(vecDet v₂ v₁).toNat, by omega, v₂, v₁, hv₂_lat, hv₁_lat,
        hv₂b.1, hv₂b.2, hv₁b.1, hv₁b.2, by omega⟩
  obtain ⟨hD_pos, w₁, w₂, hw₁_lat, hw₂_lat, hw₁1, hw₁2, hw₂1, hw₂2, hdetD⟩ := Nat.find_spec hex
  have hmin : ∀ d < Nat.find hex, ¬ Pred d := fun d hd ↦ Nat.find_min hex hd
  generalize Nat.find hex = D at hD_pos hdetD hmin
  have hp_le_D : p ≤ D := Nat.le_of_dvd hD_pos
    (Int.ofNat_dvd.mp (hdetD ▸ prime_dvd_vecDet_of_inLat hp hnot hw₁_lat hw₂_lat))
  by_cases hEq : D = p
  · rw [hEq] at hdetD; exact ⟨w₁, w₂, hw₁_lat, hw₂_lat, hw₁1, hw₁2, hw₂1, hw₂2, hdetD⟩
  · exfalso
    obtain ⟨e₁, e₂, he₁_lat, he₂_lat, he_det⟩ := exists_bezout_lat_vec hp hnot
    have hD_posZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
    have hnot_both : ¬ ((∃ α₁ β₁ : ℤ, e₁.1 = α₁ * w₁.1 + β₁ * w₂.1 ∧ e₁.2 = α₁ * w₁.2 + β₁ * w₂.2)
        ∧ (∃ α₂ β₂ : ℤ, e₂.1 = α₂ * w₁.1 + β₂ * w₂.1 ∧ e₂.2 = α₂ * w₁.2 + β₂ * w₂.2)) := by
      rintro ⟨⟨α₁, β₁, h1x, h1y⟩, ⟨α₂, β₂, h2x, h2y⟩⟩
      have hdet_mul : vecDet e₁ e₂ = (α₁ * β₂ - β₁ * α₂) * vecDet w₁ w₂ := by
        unfold vecDet; rw [h1x, h1y, h2x, h2y]; ring
      rw [he_det, hdetD] at hdet_mul
      have hD_dvd : (D : ℤ) ∣ (p : ℤ) := ⟨α₁ * β₂ - β₁ * α₂, by linarith⟩
      have hD_le_p := Nat.le_of_dvd hp.pos (Int.ofNat_dvd.mp hD_dvd)
      omega
    have hex_z : ∃ z : ℤ × ℤ, (p : ℤ) ∣ a₁ * z.1 + a₂ * z.2 ∧
        ¬ (∃ α β : ℤ, z.1 = α * w₁.1 + β * w₂.1 ∧ z.2 = α * w₁.2 + β * w₂.2) := by
      by_cases h1 : ∃ α β : ℤ, e₁.1 = α * w₁.1 + β * w₂.1 ∧ e₁.2 = α * w₁.2 + β * w₂.2
      · exact ⟨e₂, he₂_lat, fun h2 ↦ hnot_both ⟨h1, h2⟩⟩
      · exact ⟨e₁, he₁_lat, h1⟩
    obtain ⟨z, hz_lat, hz_not⟩ := hex_z
    set q₁ := vecDet z w₂ / (D : ℤ); set q₂ := vecDet w₁ z / (D : ℤ)
    set u : ℤ × ℤ := (z.1 - q₁ * w₁.1 - q₂ * w₂.1, z.2 - q₁ * w₁.2 - q₂ * w₂.2)
    have hu_lat : (p : ℤ) ∣ a₁ * u.1 + a₂ * u.2 := by
      rw [show a₁ * u.1 + a₂ * u.2 = (a₁ * z.1 + a₂ * z.2) - q₁ * (a₁ * w₁.1 + a₂ * w₁.2) -
          q₂ * (a₁ * w₂.1 + a₂ * w₂.2) by dsimp only [u]; ring]
      exact dvd_sub (dvd_sub hz_lat (dvd_mul_of_dvd_right hw₁_lat q₁))
        (dvd_mul_of_dvd_right hw₂_lat q₂)
    set c₁ := vecDet u w₂; set c₂ := vecDet w₁ u
    have hc₁_eq : c₁ = vecDet z w₂ % (D : ℤ) := by
      rw [show c₁ = vecDet z w₂ - q₁ * vecDet w₁ w₂ by dsimp only [c₁, u]; unfold vecDet; ring,
        hdetD]; linarith [Int.mul_ediv_add_emod (vecDet z w₂) (D : ℤ)]
    have hc₂_eq : c₂ = vecDet w₁ z % (D : ℤ) := by
      rw [show c₂ = vecDet w₁ z - q₂ * vecDet w₁ w₂ by dsimp only [c₂, u]; unfold vecDet; ring,
        hdetD]; linarith [Int.mul_ediv_add_emod (vecDet w₁ z) (D : ℤ)]
    have hc₁_lo : 0 ≤ c₁ := hc₁_eq ▸ Int.emod_nonneg _ (by omega)
    have hc₁_hi : c₁ < (D : ℤ) := hc₁_eq ▸ Int.emod_lt_of_pos _ hD_posZ
    have hc₂_lo : 0 ≤ c₂ := hc₂_eq ▸ Int.emod_nonneg _ (by omega)
    have hc₂_hi : c₂ < (D : ℤ) := hc₂_eq ▸ Int.emod_lt_of_pos _ hD_posZ
    have hcr1 : (D : ℤ) * u.1 = c₁ * w₁.1 + c₂ * w₂.1 := hdetD ▸ (vecDet_cramer w₁ w₂ u).1
    have hcr2 : (D : ℤ) * u.2 = c₁ * w₁.2 + c₂ * w₂.2 := hdetD ▸ (vecDet_cramer w₁ w₂ u).2
    have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 : u.1 = 0 := (mul_eq_zero.mp (by rw [hcr1, hall.1, hall.2]; ring)).resolve_left
        (by omega)
      have h2 : u.2 = 0 := (mul_eq_zero.mp (by rw [hcr2, hall.1, hall.2]; ring)).resolve_left
        (by omega)
      exact hz_not ⟨q₁, q₂, by dsimp only [u] at h1; linarith, by dsimp only [u] at h2; linarith⟩
    have box_of_comb : ∀ (v : ℤ × ℤ) (a b : ℤ), 0 ≤ a → 0 ≤ b → a + b ≤ (D : ℤ) →
        (D : ℤ) * v.1 = a * w₁.1 + b * w₂.1 → (D : ℤ) * v.2 = a * w₁.2 + b * w₂.2 →
        |v.1| ≤ (L₁ : ℤ) ∧ |v.2| ≤ (L₂ : ℤ) := fun v a b ha hb hab hv1 hv2 ↦ by
      have h11 := abs_le.mp hw₁1; have h21 := abs_le.mp hw₂1
      have h12 := abs_le.mp hw₁2; have h22 := abs_le.mp hw₂2
      exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hsum : c₁ + c₂ ≤ (D : ℤ)
    · have hb := box_of_comb u c₁ c₂ hc₁_lo hc₂_lo hsum hcr1 hcr2
      by_cases hc1p : 0 < c₁
      · exact hmin c₁.toNat (by omega)
          ⟨by omega, u, w₂, hu_lat, hw₂_lat, hb.1, hb.2, hw₂1, hw₂2, by omega⟩
      · exact hmin c₂.toNat (by omega)
          ⟨by omega, w₁, u, hw₁_lat, hu_lat, hw₁1, hw₁2, hb.1, hb.2, by omega⟩
    · set u' : ℤ × ℤ := (w₁.1 + w₂.1 - u.1, w₁.2 + w₂.2 - u.2)
      have hu'_lat : (p : ℤ) ∣ a₁ * u'.1 + a₂ * u'.2 := by
        rw [show a₁ * u'.1 + a₂ * u'.2 = (a₁ * w₁.1 + a₂ * w₁.2) + (a₁ * w₂.1 + a₂ * w₂.2) -
          (a₁ * u.1 + a₂ * u.2) by dsimp only [u']; ring]
        exact dvd_sub (dvd_add hw₁_lat hw₂_lat) hu_lat
      have hc₁'_eq : vecDet u' w₂ = (D : ℤ) - c₁ := by
        rw [show vecDet u' w₂ = vecDet w₁ w₂ - vecDet u w₂ by dsimp only [u']; unfold vecDet; ring,
          hdetD]
      have hb := box_of_comb u' ((D : ℤ) - c₁) ((D : ℤ) - c₂) (by omega) (by omega) (by omega)
        (by dsimp only [u']; linarith) (by dsimp only [u']; linarith)
      exact hmin ((D : ℤ) - c₁).toNat (by omega)
        ⟨by omega, u', w₂, hu'_lat, hw₂_lat, hb.1, hb.2, hw₂1, hw₂2, by omega⟩

private theorem card_fundamental_parallelogram_ge {L₁ L₂ p : ℕ} {a₁ a₂ : ℤ} {w₁ w₂ : ℤ × ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hw₁_lat : (p : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2) (hw₂_lat : (p : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2)
    (hw₁1 : |w₁.1| ≤ (L₁ : ℤ)) (hw₁2 : |w₁.2| ≤ (L₂ : ℤ))
    (hw₂1 : |w₂.1| ≤ (L₁ : ℤ)) (hw₂2 : |w₂.2| ≤ (L₂ : ℤ))
    (hdetp : vecDet w₁ w₂ = (p : ℤ)) :
    p ≤ ((Finset.Ioo (-2 * (L₁ : ℤ)) (2 * (L₁ : ℤ)) ×ˢ
      Finset.Ioo (-2 * (L₂ : ℤ)) (2 * (L₂ : ℤ))).filter fun u ↦
        0 ≤ vecDet u w₂ ∧ vecDet u w₂ < (p : ℤ) ∧
        0 ≤ vecDet w₁ u ∧ vecDet w₁ u < (p : ℤ)).card := by
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set F : Finset (ℤ × ℤ) :=
    (Finset.Ioo (-2 * (L₁ : ℤ)) (2 * (L₁ : ℤ)) ×ˢ Finset.Ioo (-2 * (L₂ : ℤ)) (2 * (L₂ : ℤ))).filter
      fun u ↦ 0 ≤ vecDet u w₂ ∧ vecDet u w₂ < (p : ℤ) ∧ 0 ≤ vecDet w₁ u ∧ vecDet w₁ u < (p : ℤ)
  let red : ℤ × ℤ → ℤ × ℤ := fun z ↦
    let q₁ := vecDet z w₂ / (p : ℤ); let q₂ := vecDet w₁ z / (p : ℤ)
    (z.1 - q₁ * w₁.1 - q₂ * w₂.1, z.2 - q₁ * w₁.2 - q₂ * w₂.2)
  have red_mem_F : ∀ z : ℤ × ℤ, red z ∈ F := fun z ↦ by
    have h1 : vecDet (red z) w₂ = vecDet z w₂ % (p : ℤ) := by
      rw [show vecDet (red z) w₂ = vecDet z w₂ - (vecDet z w₂ / (p : ℤ)) * vecDet w₁ w₂ by
        dsimp only [red]; unfold vecDet; ring, hdetp]
      linarith [Int.mul_ediv_add_emod (vecDet z w₂) (p : ℤ)]
    have h2 : vecDet w₁ (red z) = vecDet w₁ z % (p : ℤ) := by
      rw [show vecDet w₁ (red z) = vecDet w₁ z - (vecDet w₁ z / (p : ℤ)) * vecDet w₁ w₂ by
        dsimp only [red]; unfold vecDet; ring, hdetp]
      linarith [Int.mul_ediv_add_emod (vecDet w₁ z) (p : ℤ)]
    have h1l : 0 ≤ vecDet (red z) w₂ := h1 ▸ Int.emod_nonneg _ (by omega)
    have h1h : vecDet (red z) w₂ < (p : ℤ) := h1 ▸ Int.emod_lt_of_pos _ hp_posZ
    have h2l : 0 ≤ vecDet w₁ (red z) := h2 ▸ Int.emod_nonneg _ (by omega)
    have h2h : vecDet w₁ (red z) < (p : ℤ) := h2 ▸ Int.emod_lt_of_pos _ hp_posZ
    have hcr := vecDet_cramer w₁ w₂ (red z); rw [hdetp] at hcr
    have := abs_le.mp hw₁1; have := abs_le.mp hw₂1; have := abs_le.mp hw₁2; have := abs_le.mp hw₂2
    have : (1 : ℤ) ≤ (L₁ : ℤ) := by exact_mod_cast hL₁
    have : (1 : ℤ) ≤ (L₂ : ℤ) := by exact_mod_cast hL₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩,
       Finset.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩⟩, h1l, h1h, h2l, h2h⟩
  have hlat_eq : ∀ z₁ z₂ : ℤ × ℤ, red z₁ = red z₂ →
      (p : ℤ) ∣ a₁ * (z₁.1 - z₂.1) + a₂ * (z₁.2 - z₂.2) := fun z₁ z₂ heq ↦ by
    set dq₁ := vecDet z₁ w₂ / (p : ℤ) - vecDet z₂ w₂ / (p : ℤ)
    set dq₂ := vecDet w₁ z₁ / (p : ℤ) - vecDet w₁ z₂ / (p : ℤ)
    have hx : z₁.1 - z₂.1 = dq₁ * w₁.1 + dq₂ * w₂.1 := by
      have := congrArg Prod.fst heq; dsimp only [red, dq₁, dq₂] at this ⊢; linarith
    have hy : z₁.2 - z₂.2 = dq₁ * w₁.2 + dq₂ * w₂.2 := by
      have := congrArg Prod.snd heq; dsimp only [red, dq₁, dq₂] at this ⊢; linarith
    rw [hx, hy, show a₁ * (dq₁ * w₁.1 + dq₂ * w₂.1) + a₂ * (dq₁ * w₁.2 + dq₂ * w₂.2) =
      dq₁ * (a₁ * w₁.1 + a₂ * w₁.2) + dq₂ * (a₁ * w₂.1 + a₂ * w₂.2) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hw₁_lat dq₁) (dvd_mul_of_dvd_right hw₂_lat dq₂)
  let φ : ℕ → ℤ × ℤ := fun k ↦ if (p : ℤ) ∣ a₁ then red (0, (k : ℤ)) else red ((k : ℤ), 0)
  have hsub : (Finset.range p).image φ ⊆ F := fun _ hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; dsimp only [φ]; split_ifs <;> exact red_mem_F _
  have hinj : Set.InjOn φ (Finset.range p : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have hk1 := Finset.mem_range.mp hk₁; have hk2 := Finset.mem_range.mp hk₂
    have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd : (p : ℤ) ∣ ((k₁ : ℤ) - k₂) := by
      dsimp only [φ] at heq; split_ifs at heq with ha₁
      · have hlat := hlat_eq _ _ heq; simp only [sub_self, mul_zero, zero_add] at hlat
        exact (hprimeZ.dvd_or_dvd hlat).resolve_left fun ha₂ ↦ hnot ⟨ha₁, ha₂⟩
      · have hlat := hlat_eq _ _ heq; simp only [sub_self, mul_zero, add_zero] at hlat
        exact (hprimeZ.dvd_or_dvd hlat).resolve_left ha₁
    rcases hdvd with ⟨q, hq⟩; have : q = 0 := by nlinarith
    rw [this, mul_zero] at hq; omega
  exact (Finset.card_range p).symm.trans_le
    ((Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub))

/-- Discrete lattice-packing upper bound: if a prime `p` does not divide both `a₁` and `a₂`, and
its solution set `S_p = {u ∈ [0, L₁) × [0, L₂) | p ∣ c + a₁ * u.1 + a₂ * u.2}` is non-collinear,
then `|S_p| * p ≤ 25 * (L₁ * L₂)`. -/
theorem noncollinear_card_mul_prime_le {L₁ L₂ p : ℕ} {c a₁ a₂ : ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card * p ≤ 25 * (L₁ * L₂) := by
  set Sp := (Finset.range L₁ ×ˢ Finset.range L₂).filter
    fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  obtain ⟨w₁, w₂, hw₁_lat, hw₂_lat, hw₁1, hw₁2, hw₂1, hw₂2, hdetp⟩ :=
    exists_lat_basis_in_box hp hnot hnc
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set F : Finset (ℤ × ℤ) :=
    (Finset.Ioo (-2 * (L₁ : ℤ)) (2 * (L₁ : ℤ)) ×ˢ Finset.Ioo (-2 * (L₂ : ℤ)) (2 * (L₂ : ℤ))).filter
      fun u ↦ 0 ≤ vecDet u w₂ ∧ vecDet u w₂ < (p : ℤ) ∧ 0 ≤ vecDet w₁ u ∧ vecDet w₁ u < (p : ℤ)
  have hF_ge : p ≤ F.card :=
    card_fundamental_parallelogram_ge hL₁ hL₂ hp hnot hw₁_lat hw₂_lat hw₁1 hw₁2 hw₂1 hw₂2 hdetp
  let Target : Finset (ℤ × ℤ) :=
    Finset.Ico (-2 * (L₁ : ℤ)) (3 * (L₁ : ℤ)) ×ˢ Finset.Ico (-2 * (L₂ : ℤ)) (3 * (L₂ : ℤ))
  let pack : (ℕ × ℕ) × (ℤ × ℤ) → ℤ × ℤ := fun xu ↦ ((xu.1.1 : ℤ) + xu.2.1, (xu.1.2 : ℤ) + xu.2.2)
  have hpack_mem : (Sp ×ˢ F).image pack ⊆ Target := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨⟨x, u⟩, hxu, rfl⟩
    rcases Finset.mem_product.mp hxu with ⟨hx, hu⟩; dsimp only at hx hu
    have hx1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    have hx2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
    have hu1 := Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1
    have hu2 := Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).2
    simp only [pack, Target]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hpack_inj : Set.InjOn pack ((Sp ×ˢ F : Finset _) : Set _) := by
    rintro ⟨x₁, u₁⟩ h1 ⟨x₂, u₂⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hx₁, hu₁⟩
    rcases Finset.mem_product.mp h2 with ⟨hx₂, hu₂⟩; dsimp only at hx₁ hu₁ hx₂ hu₂
    have hpx : (x₁.1 : ℤ) + u₁.1 = (x₂.1 : ℤ) + u₂.1 := congrArg Prod.fst heq
    have hpy : (x₁.2 : ℤ) + u₁.2 = (x₂.2 : ℤ) + u₂.2 := congrArg Prod.snd heq
    set du : ℤ × ℤ := (u₁.1 - u₂.1, u₁.2 - u₂.2)
    have hdu_lat : (p : ℤ) ∣ a₁ * du.1 + a₂ * du.2 := by
      rw [show du.1 = (x₂.1 : ℤ) - x₁.1 by dsimp only [du]; omega,
        show du.2 = (x₂.2 : ℤ) - x₁.2 by dsimp only [du]; omega,
        show a₁ * ((x₂.1 : ℤ) - x₁.1) + a₂ * ((x₂.2 : ℤ) - x₁.2) =
          (c + a₁ * (x₂.1 : ℤ) + a₂ * (x₂.2 : ℤ)) - (c + a₁ * (x₁.1 : ℤ) + a₂ * (x₁.2 : ℤ)) by ring]
      exact dvd_sub (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2
    have hu₁_det := (Finset.mem_filter.mp hu₁).2; have hu₂_det := (Finset.mem_filter.mp hu₂).2
    have hz1 : vecDet du w₂ = 0 := by
      rcases prime_dvd_vecDet_of_inLat hp hnot hdu_lat hw₂_lat with ⟨q, hq⟩
      have : vecDet du w₂ = vecDet u₁ w₂ - vecDet u₂ w₂ := by dsimp only [du]; unfold vecDet; ring
      have : q = 0 := by nlinarith
      rw [hq, this, mul_zero]
    have hz2 : vecDet w₁ du = 0 := by
      rcases prime_dvd_vecDet_of_inLat hp hnot hw₁_lat hdu_lat with ⟨q, hq⟩
      have : vecDet w₁ du = vecDet w₁ u₁ - vecDet w₁ u₂ := by dsimp only [du]; unfold vecDet; ring
      have : q = 0 := by nlinarith
      rw [hq, this, mul_zero]
    have hcr := vecDet_cramer w₁ w₂ du
    simp only [hdetp, hz1, hz2, zero_mul, add_zero] at hcr
    have hdu1z : u₁.1 - u₂.1 = 0 := (mul_eq_zero.mp hcr.1).resolve_left (by omega)
    have hdu2z : u₁.2 - u₂.2 = 0 := (mul_eq_zero.mp hcr.2).resolve_left (by omega)
    have hx_eq : x₁ = x₂ := Prod.ext (by omega) (by omega)
    have hu_eq : u₁ = u₂ := Prod.ext (by omega) (by omega)
    exact Prod.ext hx_eq hu_eq
  have hTarget_card : Target.card = 25 * (L₁ * L₂) := by
    simp only [Target, Finset.card_product, Int.card_Ico]
    rw [show (3 * (L₁ : ℤ) - -2 * (L₁ : ℤ)).toNat = 5 * L₁ by omega,
      show (3 * (L₂ : ℤ) - -2 * (L₂ : ℤ)).toNat = 5 * L₂ by omega]; ring
  calc Sp.card * p ≤ Sp.card * F.card := Nat.mul_le_mul_left Sp.card hF_ge
    _ = ((Sp ×ˢ F).image pack).card := by
        rw [Finset.card_image_of_injOn hpack_inj, Finset.card_product]
    _ ≤ 25 * (L₁ * L₂) := (Finset.card_le_card hpack_mem).trans_eq hTarget_card

end Papers.rank2_umans_wang_refutation

end
