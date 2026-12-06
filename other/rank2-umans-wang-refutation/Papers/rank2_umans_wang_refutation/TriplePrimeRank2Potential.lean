module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composite-Modulus Lattice Packing, KST Bounds, Line Capacity, and Potential-Drop Iteration

This module provides the finite combinatorial and discrete lattice-geometry engine underlying
the unconditional super-Chebyshev refutation of unrestricted rank-2 Umans-Wang
(`BoundedRankStrongDivisorConjecture 2 α β`):

* `Papers.rank2_umans_wang_refutation.noncollinear_card_mul_coprime_le`: composite-modulus
  lattice-packing bound `|T| * m ≤ 25 * (L₁ * L₂)` for any positive integer `m` coprime to `a₁`.
* `Papers.rank2_umans_wang_refutation.shrunken_box_primDir_card_le`: shifted-box primitive-vector
  congruence count `|D'_p| ≤ 1 + 200 * A * B / p` for any prime `p ∤ a₁`.
* `Papers.rank2_umans_wang_refutation.ordered_noncollinear_triples_ge_cube`: for every finite
  set `N ⊆ ℕ × ℕ`, there is a primitive line `ℓ` whose complement `r = |N \ L|` satisfies
  `r ^ 3 ≤ #{(u, v, w) ∈ N^3 : det2 u v w ≠ 0}`.
* `Papers.rank2_umans_wang_refutation.forward_kst_bound`, `reverse_kst_s1_bound`,
  `reverse_kst_general_bound`: forward and reverse Kovari-Sos-Turan incidence bounds.
* `Papers.rank2_umans_wang_refutation.line_pair_capacity_bound`: finite 1D line pair-capacity
  upper bound via constant/variable prime splitting, dyadic bucketing, and pair-overlap KST.
* `Papers.rank2_umans_wang_refutation.potential_drop_iteration`: finite potential-drop induction
  yielding a uniformly bounded-degree subgraph `(U*, G*, T*, Δ*)` with
  `(Δ*)^3 ≤ s₃ * lam^(-3) * |P₃|^2`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### Primitive Direction Helpers and Kernel Projection -/

private def normDir' (dx dy : ℤ) : ℤ × ℤ :=
  let g : ℤ := (Int.gcd dx dy : ℤ)
  let qx := dx / g; let qy := dy / g
  if 0 < qx ∨ (qx = 0 ∧ 0 < qy) then (qx, qy) else (-qx, -qy)

private theorem normDir'_spec {dx dy : ℤ} (hne : dx ≠ 0 ∨ dy ≠ 0) :
    IsPrimDir (normDir' dx dy) ∧
      ∃ s : ℤ, s ≠ 0 ∧ dx = s * (normDir' dx dy).1 ∧ dy = s * (normDir' dx dy).2 := by
  unfold normDir'; dsimp only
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

/-- Two distinct canonical primitive direction vectors are linearly independent over `ℤ`. -/
theorem primDir_det_ne_zero {v v' : ℤ × ℤ}
    (hv : IsPrimDir v) (hv' : IsPrimDir v') (hne : v ≠ v') :
    v.1 * v'.2 - v.2 * v'.1 ≠ 0 := by
  intro hzero
  have hcross : v.1 * v'.2 = v.2 * v'.1 := by linarith
  have habs_eq : v.1.natAbs * v'.2.natAbs = v.2.natAbs * v'.1.natAbs := by
    simpa only [Int.natAbs_mul] using congrArg Int.natAbs hcross
  have h1_abs : v.1.natAbs = v'.1.natAbs := Nat.dvd_antisymm
    (Nat.Coprime.dvd_of_dvd_mul_left hv.1 ⟨v'.2.natAbs, habs_eq.symm⟩)
    (Nat.Coprime.dvd_of_dvd_mul_left hv'.1 ⟨v.2.natAbs, by linarith⟩)
  have hv1_nn : 0 ≤ v.1 := by rcases hv.2 with h | ⟨h, _⟩ <;> omega
  have hv1'_nn : 0 ≤ v'.1 := by rcases hv'.2 with h | ⟨h, _⟩ <;> omega
  have h1 : v.1 = v'.1 := by omega
  apply hne; refine Prod.ext h1 ?_
  by_cases hz : v.1 = 0
  · have : 0 < v.2 := by rcases hv.2 with h | ⟨_, h⟩ <;> omega
    have : 0 < v'.2 := by rcases hv'.2 with h | ⟨_, h⟩ <;> omega
    have : v.2.natAbs = 1 := by have := hv.1; rw [hz] at this; simpa [Int.gcd] using this
    have : v'.2.natAbs = 1 := by have := hv'.1; rw [← h1, hz] at this; simpa [Int.gcd] using this
    omega
  · rw [← h1] at hcross
    exact (mul_left_cancel₀ hz (by linarith : v.1 * v'.2 = v.1 * v.2)).symm

/-! ### Composite-Modulus `ℤ²` Lattice Basis and Parallelogram Packing -/

private def vecDetC (w₁ w₂ : ℤ × ℤ) : ℤ := w₁.1 * w₂.2 - w₁.2 * w₂.1

private theorem vecDetC_cramer (w₁ w₂ z : ℤ × ℤ) :
    vecDetC w₁ w₂ * z.1 = vecDetC z w₂ * w₁.1 + vecDetC w₁ z * w₂.1 ∧
      vecDetC w₁ w₂ * z.2 = vecDetC z w₂ * w₁.2 + vecDetC w₁ z * w₂.2 := by
  unfold vecDetC; exact ⟨by ring, by ring⟩

private theorem coprime_dvd_vecDetC_of_inLat {m : ℕ} {a₁ a₂ : ℤ} {w₁ w₂ : ℤ × ℤ}
    (hcop : IsCoprime (m : ℤ) a₁)
    (h1 : (m : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2) (h2 : (m : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2) :
    (m : ℤ) ∣ vecDetC w₁ w₂ := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  exact hcop.dvd_of_dvd_mul_left ⟨k₁ * w₂.2 - k₂ * w₁.2, by
    unfold vecDetC
    rw [show a₁ * (w₁.1 * w₂.2 - w₁.2 * w₂.1) = (a₁ * w₁.1 + a₂ * w₁.2) * w₂.2 -
      (a₁ * w₂.1 + a₂ * w₂.2) * w₁.2 by ring, hk₁, hk₂]; ring⟩

private theorem exists_bezout_lat_vec_coprime {m : ℕ} {a₁ a₂ : ℤ}
    (hcop : IsCoprime (m : ℤ) a₁) :
    ∃ e₁ e₂ : ℤ × ℤ,
      (m : ℤ) ∣ a₁ * e₁.1 + a₂ * e₁.2 ∧ (m : ℤ) ∣ a₁ * e₂.1 + a₂ * e₂.2 ∧
      vecDetC e₁ e₂ = (m : ℤ) := by
  rcases hcop with ⟨u, v, huv⟩
  refine ⟨((m : ℤ), 0), (-a₂ * v, 1), ⟨a₁, by ring⟩, ⟨a₂ * u, ?_⟩, by unfold vecDetC; ring⟩
  have h := congrArg (a₂ * ·) huv; linarith

private theorem exists_lat_basis_in_box_coprime {L₁ L₂ m : ℕ} {c a₁ a₂ : ℤ}
    (hm : 1 ≤ m) (hcop : IsCoprime (m : ℤ) a₁)
    (hnc : IsNonCollinear
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ∃ w₁ w₂ : ℤ × ℤ,
      (m : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2 ∧ (m : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2 ∧
      |w₁.1| ≤ (L₁ : ℤ) ∧ |w₁.2| ≤ (L₂ : ℤ) ∧ |w₂.1| ≤ (L₁ : ℤ) ∧ |w₂.2| ≤ (L₂ : ℤ) ∧
      vecDetC w₁ w₂ = (m : ℤ) := by
  classical
  let Pred : ℕ → Prop := fun d ↦
    0 < d ∧ ∃ w₁ w₂ : ℤ × ℤ,
      (m : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2 ∧ (m : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2 ∧
      |w₁.1| ≤ (L₁ : ℤ) ∧ |w₁.2| ≤ (L₂ : ℤ) ∧ |w₂.1| ≤ (L₁ : ℤ) ∧ |w₂.2| ≤ (L₂ : ℤ) ∧
      vecDetC w₁ w₂ = (d : ℤ)
  have hex : ∃ d : ℕ, Pred d := by
    obtain ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, hdet_ne⟩ := hnc
    set v₁ : ℤ × ℤ := ((u₁.1 : ℤ) - u₀.1, (u₁.2 : ℤ) - u₀.2)
    set v₂ : ℤ × ℤ := ((u₂.1 : ℤ) - u₀.1, (u₂.2 : ℤ) - u₀.2)
    have hvd : vecDetC v₁ v₂ ≠ 0 := hdet_ne
    have hv₁_lat : (m : ℤ) ∣ a₁ * v₁.1 + a₂ * v₁.2 := by
      rw [show a₁ * v₁.1 + a₂ * v₁.2 = (c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ)) -
        (c + a₁ * (u₀.1 : ℤ) + a₂ * (u₀.2 : ℤ)) by dsimp only [v₁]; ring]
      exact dvd_sub (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₀).2
    have hv₂_lat : (m : ℤ) ∣ a₁ * v₂.1 + a₂ * v₂.2 := by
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
    by_cases hpos : 0 < vecDetC v₁ v₂
    · exact ⟨(vecDetC v₁ v₂).toNat, by omega, v₁, v₂, hv₁_lat, hv₂_lat,
        hv₁b.1, hv₁b.2, hv₂b.1, hv₂b.2, by omega⟩
    · have : vecDetC v₂ v₁ = -vecDetC v₁ v₂ := by unfold vecDetC; ring
      exact ⟨(vecDetC v₂ v₁).toNat, by omega, v₂, v₁, hv₂_lat, hv₁_lat,
        hv₂b.1, hv₂b.2, hv₁b.1, hv₁b.2, by omega⟩
  obtain ⟨hD_pos, w₁, w₂, hw₁_lat, hw₂_lat, hw₁1, hw₁2, hw₂1, hw₂2, hdetD⟩ := Nat.find_spec hex
  have hmin : ∀ d < Nat.find hex, ¬ Pred d := fun d hd ↦ Nat.find_min hex hd
  generalize Nat.find hex = D at hD_pos hdetD hmin
  have hm_le_D : m ≤ D := Nat.le_of_dvd hD_pos
    (Int.ofNat_dvd.mp (hdetD ▸ coprime_dvd_vecDetC_of_inLat hcop hw₁_lat hw₂_lat))
  by_cases hEq : D = m
  · rw [hEq] at hdetD; exact ⟨w₁, w₂, hw₁_lat, hw₂_lat, hw₁1, hw₁2, hw₂1, hw₂2, hdetD⟩
  · exfalso
    obtain ⟨e₁, e₂, he₁_lat, he₂_lat, he_det⟩ := exists_bezout_lat_vec_coprime hcop (a₂ := a₂)
    have hD_posZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
    have hnot_both : ¬ ((∃ α₁ β₁ : ℤ, e₁.1 = α₁ * w₁.1 + β₁ * w₂.1 ∧ e₁.2 = α₁ * w₁.2 + β₁ * w₂.2)
        ∧ (∃ α₂ β₂ : ℤ, e₂.1 = α₂ * w₁.1 + β₂ * w₂.1 ∧ e₂.2 = α₂ * w₁.2 + β₂ * w₂.2)) := by
      rintro ⟨⟨α₁, β₁, h1x, h1y⟩, ⟨α₂, β₂, h2x, h2y⟩⟩
      have hdet_mul : vecDetC e₁ e₂ = (α₁ * β₂ - β₁ * α₂) * vecDetC w₁ w₂ := by
        unfold vecDetC; rw [h1x, h1y, h2x, h2y]; ring
      rw [he_det, hdetD] at hdet_mul
      have hD_le_m := Nat.le_of_dvd (by omega : 0 < m)
        (Int.ofNat_dvd.mp (⟨α₁ * β₂ - β₁ * α₂, by linarith⟩ : (D : ℤ) ∣ (m : ℤ)))
      omega
    have hex_z : ∃ z : ℤ × ℤ, (m : ℤ) ∣ a₁ * z.1 + a₂ * z.2 ∧
        ¬ (∃ α β : ℤ, z.1 = α * w₁.1 + β * w₂.1 ∧ z.2 = α * w₁.2 + β * w₂.2) := by
      by_cases h1 : ∃ α β : ℤ, e₁.1 = α * w₁.1 + β * w₂.1 ∧ e₁.2 = α * w₁.2 + β * w₂.2
      · exact ⟨e₂, he₂_lat, fun h2 ↦ hnot_both ⟨h1, h2⟩⟩
      · exact ⟨e₁, he₁_lat, h1⟩
    obtain ⟨z, hz_lat, hz_not⟩ := hex_z
    set q₁ := vecDetC z w₂ / (D : ℤ); set q₂ := vecDetC w₁ z / (D : ℤ)
    set u : ℤ × ℤ := (z.1 - q₁ * w₁.1 - q₂ * w₂.1, z.2 - q₁ * w₁.2 - q₂ * w₂.2)
    have hu_lat : (m : ℤ) ∣ a₁ * u.1 + a₂ * u.2 := by
      rw [show a₁ * u.1 + a₂ * u.2 = (a₁ * z.1 + a₂ * z.2) - q₁ * (a₁ * w₁.1 + a₂ * w₁.2) -
          q₂ * (a₁ * w₂.1 + a₂ * w₂.2) by dsimp only [u]; ring]
      exact dvd_sub (dvd_sub hz_lat (dvd_mul_of_dvd_right hw₁_lat q₁))
        (dvd_mul_of_dvd_right hw₂_lat q₂)
    set c₁ := vecDetC u w₂; set c₂ := vecDetC w₁ u
    have hc₁_eq : c₁ = vecDetC z w₂ % (D : ℤ) := by
      rw [show c₁ = vecDetC z w₂ - q₁ * vecDetC w₁ w₂ by dsimp only [c₁, u]; unfold vecDetC; ring,
        hdetD]; linarith [Int.mul_ediv_add_emod (vecDetC z w₂) (D : ℤ)]
    have hc₂_eq : c₂ = vecDetC w₁ z % (D : ℤ) := by
      rw [show c₂ = vecDetC w₁ z - q₂ * vecDetC w₁ w₂ by dsimp only [c₂, u]; unfold vecDetC; ring,
        hdetD]; linarith [Int.mul_ediv_add_emod (vecDetC w₁ z) (D : ℤ)]
    have hc₁_lo : 0 ≤ c₁ := hc₁_eq ▸ Int.emod_nonneg _ (by omega)
    have hc₁_hi : c₁ < (D : ℤ) := hc₁_eq ▸ Int.emod_lt_of_pos _ hD_posZ
    have hc₂_lo : 0 ≤ c₂ := hc₂_eq ▸ Int.emod_nonneg _ (by omega)
    have hc₂_hi : c₂ < (D : ℤ) := hc₂_eq ▸ Int.emod_lt_of_pos _ hD_posZ
    have hcr1 : (D : ℤ) * u.1 = c₁ * w₁.1 + c₂ * w₂.1 := hdetD ▸ (vecDetC_cramer w₁ w₂ u).1
    have hcr2 : (D : ℤ) * u.2 = c₁ * w₁.2 + c₂ * w₂.2 := hdetD ▸ (vecDetC_cramer w₁ w₂ u).2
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
      have := abs_le.mp hw₁1; have := abs_le.mp hw₂1
      have := abs_le.mp hw₁2; have := abs_le.mp hw₂2
      exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hsum : c₁ + c₂ ≤ (D : ℤ)
    · have hb := box_of_comb u c₁ c₂ hc₁_lo hc₂_lo hsum hcr1 hcr2
      by_cases hc1p : 0 < c₁
      · exact hmin c₁.toNat (by omega)
          ⟨by omega, u, w₂, hu_lat, hw₂_lat, hb.1, hb.2, hw₂1, hw₂2, by omega⟩
      · exact hmin c₂.toNat (by omega)
          ⟨by omega, w₁, u, hw₁_lat, hu_lat, hw₁1, hw₁2, hb.1, hb.2, by omega⟩
    · set u' : ℤ × ℤ := (w₁.1 + w₂.1 - u.1, w₁.2 + w₂.2 - u.2)
      have hu'_lat : (m : ℤ) ∣ a₁ * u'.1 + a₂ * u'.2 := by
        rw [show a₁ * u'.1 + a₂ * u'.2 = (a₁ * w₁.1 + a₂ * w₁.2) + (a₁ * w₂.1 + a₂ * w₂.2) -
          (a₁ * u.1 + a₂ * u.2) by dsimp only [u']; ring]
        exact dvd_sub (dvd_add hw₁_lat hw₂_lat) hu_lat
      have hc₁'_eq : vecDetC u' w₂ = (D : ℤ) - c₁ := by
        rw [show vecDetC u' w₂ = vecDetC w₁ w₂ - vecDetC u w₂ by
          dsimp only [u']; unfold vecDetC; ring, hdetD]
      have hb := box_of_comb u' ((D : ℤ) - c₁) ((D : ℤ) - c₂) (by omega) (by omega) (by omega)
        (by dsimp only [u']; linarith) (by dsimp only [u']; linarith)
      exact hmin ((D : ℤ) - c₁).toNat (by omega)
        ⟨by omega, u', w₂, hu'_lat, hw₂_lat, hb.1, hb.2, hw₂1, hw₂2, by omega⟩

private theorem card_fundamental_parallelogram_ge_coprime {L₁ L₂ m : ℕ} {a₁ a₂ : ℤ} {w₁ w₂ : ℤ × ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hm : 1 ≤ m) (hcop : IsCoprime (m : ℤ) a₁)
    (hw₁_lat : (m : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2) (hw₂_lat : (m : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2)
    (hw₁1 : |w₁.1| ≤ (L₁ : ℤ)) (hw₁2 : |w₁.2| ≤ (L₂ : ℤ))
    (hw₂1 : |w₂.1| ≤ (L₁ : ℤ)) (hw₂2 : |w₂.2| ≤ (L₂ : ℤ))
    (hdetm : vecDetC w₁ w₂ = (m : ℤ)) :
    m ≤ ((Finset.Ioo (-2 * (L₁ : ℤ)) (2 * (L₁ : ℤ)) ×ˢ
      Finset.Ioo (-2 * (L₂ : ℤ)) (2 * (L₂ : ℤ))).filter fun u ↦
        0 ≤ vecDetC u w₂ ∧ vecDetC u w₂ < (m : ℤ) ∧
        0 ≤ vecDetC w₁ u ∧ vecDetC w₁ u < (m : ℤ)).card := by
  have hm_posZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
  set F : Finset (ℤ × ℤ) :=
    (Finset.Ioo (-2 * (L₁ : ℤ)) (2 * (L₁ : ℤ)) ×ˢ Finset.Ioo (-2 * (L₂ : ℤ)) (2 * (L₂ : ℤ))).filter
      fun u ↦ 0 ≤ vecDetC u w₂ ∧ vecDetC u w₂ < (m : ℤ) ∧
        0 ≤ vecDetC w₁ u ∧ vecDetC w₁ u < (m : ℤ)
  let red : ℤ × ℤ → ℤ × ℤ := fun z ↦
    let q₁ := vecDetC z w₂ / (m : ℤ); let q₂ := vecDetC w₁ z / (m : ℤ)
    (z.1 - q₁ * w₁.1 - q₂ * w₂.1, z.2 - q₁ * w₁.2 - q₂ * w₂.2)
  have red_mem_F : ∀ z : ℤ × ℤ, red z ∈ F := fun z ↦ by
    have h1 : vecDetC (red z) w₂ = vecDetC z w₂ % (m : ℤ) := by
      rw [show vecDetC (red z) w₂ = vecDetC z w₂ - (vecDetC z w₂ / (m : ℤ)) * vecDetC w₁ w₂ by
        dsimp only [red]; unfold vecDetC; ring, hdetm]
      linarith [Int.mul_ediv_add_emod (vecDetC z w₂) (m : ℤ)]
    have h2 : vecDetC w₁ (red z) = vecDetC w₁ z % (m : ℤ) := by
      rw [show vecDetC w₁ (red z) = vecDetC w₁ z - (vecDetC w₁ z / (m : ℤ)) * vecDetC w₁ w₂ by
        dsimp only [red]; unfold vecDetC; ring, hdetm]
      linarith [Int.mul_ediv_add_emod (vecDetC w₁ z) (m : ℤ)]
    have h1l : 0 ≤ vecDetC (red z) w₂ := h1 ▸ Int.emod_nonneg _ (by omega)
    have h1h : vecDetC (red z) w₂ < (m : ℤ) := h1 ▸ Int.emod_lt_of_pos _ hm_posZ
    have h2l : 0 ≤ vecDetC w₁ (red z) := h2 ▸ Int.emod_nonneg _ (by omega)
    have h2h : vecDetC w₁ (red z) < (m : ℤ) := h2 ▸ Int.emod_lt_of_pos _ hm_posZ
    have hcr := vecDetC_cramer w₁ w₂ (red z); rw [hdetm] at hcr
    have := abs_le.mp hw₁1; have := abs_le.mp hw₂1; have := abs_le.mp hw₁2; have := abs_le.mp hw₂2
    have : (1 : ℤ) ≤ (L₁ : ℤ) := by exact_mod_cast hL₁
    have : (1 : ℤ) ≤ (L₂ : ℤ) := by exact_mod_cast hL₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩,
       Finset.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩⟩, h1l, h1h, h2l, h2h⟩
  have hlat_eq : ∀ z₁ z₂ : ℤ × ℤ, red z₁ = red z₂ →
      (m : ℤ) ∣ a₁ * (z₁.1 - z₂.1) + a₂ * (z₁.2 - z₂.2) := fun z₁ z₂ heq ↦ by
    set dq₁ := vecDetC z₁ w₂ / (m : ℤ) - vecDetC z₂ w₂ / (m : ℤ)
    set dq₂ := vecDetC w₁ z₁ / (m : ℤ) - vecDetC w₁ z₂ / (m : ℤ)
    have hx : z₁.1 - z₂.1 = dq₁ * w₁.1 + dq₂ * w₂.1 := by
      have := congrArg Prod.fst heq; dsimp only [red, dq₁, dq₂] at this ⊢; linarith
    have hy : z₁.2 - z₂.2 = dq₁ * w₁.2 + dq₂ * w₂.2 := by
      have := congrArg Prod.snd heq; dsimp only [red, dq₁, dq₂] at this ⊢; linarith
    rw [hx, hy, show a₁ * (dq₁ * w₁.1 + dq₂ * w₂.1) + a₂ * (dq₁ * w₁.2 + dq₂ * w₂.2) =
      dq₁ * (a₁ * w₁.1 + a₂ * w₁.2) + dq₂ * (a₁ * w₂.1 + a₂ * w₂.2) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hw₁_lat dq₁) (dvd_mul_of_dvd_right hw₂_lat dq₂)
  let φ : ℕ → ℤ × ℤ := fun k ↦ red ((k : ℤ), 0)
  have hsub : (Finset.range m).image φ ⊆ F := fun _ hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; exact red_mem_F _
  have hinj : Set.InjOn φ (Finset.range m : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have hk1 := Finset.mem_range.mp hk₁; have hk2 := Finset.mem_range.mp hk₂
    have hlat := hlat_eq _ _ heq
    simp only [sub_self, mul_zero, add_zero] at hlat
    rcases hcop.dvd_of_dvd_mul_left hlat with ⟨q, hq⟩
    have : q = 0 := by nlinarith
    rw [this, mul_zero] at hq; omega
  exact (Finset.card_range m).symm.trans_le
    ((Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub))

/-- Composite-modulus discrete lattice-packing upper bound: if `1 ≤ m` is coprime to `a₁` and
its solution set `T = {u ∈ [0, L₁) × [0, L₂) | m ∣ c + a₁ * u.1 + a₂ * u.2}` is non-collinear,
then `|T| * m ≤ 25 * (L₁ * L₂)`. -/
theorem noncollinear_card_mul_coprime_le {L₁ L₂ m : ℕ} {c a₁ a₂ : ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hm : 1 ≤ m) (hcop : IsCoprime (m : ℤ) a₁)
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card * m ≤ 25 * (L₁ * L₂) := by
  set Sm := (Finset.range L₁ ×ˢ Finset.range L₂).filter
    fun u ↦ (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  obtain ⟨w₁, w₂, hw₁_lat, hw₂_lat, hw₁1, hw₁2, hw₂1, hw₂2, hdetm⟩ :=
    exists_lat_basis_in_box_coprime hm hcop hnc
  set F : Finset (ℤ × ℤ) :=
    (Finset.Ioo (-2 * (L₁ : ℤ)) (2 * (L₁ : ℤ)) ×ˢ Finset.Ioo (-2 * (L₂ : ℤ)) (2 * (L₂ : ℤ))).filter
      fun u ↦ 0 ≤ vecDetC u w₂ ∧ vecDetC u w₂ < (m : ℤ) ∧
        0 ≤ vecDetC w₁ u ∧ vecDetC w₁ u < (m : ℤ)
  have hF_ge : m ≤ F.card :=
    card_fundamental_parallelogram_ge_coprime hL₁ hL₂ hm hcop hw₁_lat hw₂_lat
      hw₁1 hw₁2 hw₂1 hw₂2 hdetm
  let Target : Finset (ℤ × ℤ) :=
    Finset.Ico (-2 * (L₁ : ℤ)) (3 * (L₁ : ℤ)) ×ˢ Finset.Ico (-2 * (L₂ : ℤ)) (3 * (L₂ : ℤ))
  let pack : (ℕ × ℕ) × (ℤ × ℤ) → ℤ × ℤ := fun xu ↦ ((xu.1.1 : ℤ) + xu.2.1, (xu.1.2 : ℤ) + xu.2.2)
  have hpack_mem : (Sm ×ˢ F).image pack ⊆ Target := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨⟨x, u⟩, hxu, rfl⟩
    rcases Finset.mem_product.mp hxu with ⟨hx, hu⟩; dsimp only at hx hu
    have hx1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    have hx2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
    have hu1 := Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1
    have hu2 := Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).2
    simp only [pack, Target]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hpack_inj : Set.InjOn pack ((Sm ×ˢ F : Finset _) : Set _) := by
    rintro ⟨x₁, u₁⟩ h1 ⟨x₂, u₂⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hx₁, hu₁⟩
    rcases Finset.mem_product.mp h2 with ⟨hx₂, hu₂⟩; dsimp only at hx₁ hu₁ hx₂ hu₂
    have hpx : (x₁.1 : ℤ) + u₁.1 = (x₂.1 : ℤ) + u₂.1 := congrArg Prod.fst heq
    have hpy : (x₁.2 : ℤ) + u₁.2 = (x₂.2 : ℤ) + u₂.2 := congrArg Prod.snd heq
    set du : ℤ × ℤ := (u₁.1 - u₂.1, u₁.2 - u₂.2)
    have hdu_lat : (m : ℤ) ∣ a₁ * du.1 + a₂ * du.2 := by
      rw [show du.1 = (x₂.1 : ℤ) - x₁.1 by dsimp only [du]; omega,
        show du.2 = (x₂.2 : ℤ) - x₁.2 by dsimp only [du]; omega,
        show a₁ * ((x₂.1 : ℤ) - x₁.1) + a₂ * ((x₂.2 : ℤ) - x₁.2) =
          (c + a₁ * (x₂.1 : ℤ) + a₂ * (x₂.2 : ℤ)) -
            (c + a₁ * (x₁.1 : ℤ) + a₂ * (x₁.2 : ℤ)) by ring]
      exact dvd_sub (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2
    have hu₁_det := (Finset.mem_filter.mp hu₁).2; have hu₂_det := (Finset.mem_filter.mp hu₂).2
    have hz1 : vecDetC du w₂ = 0 := by
      rcases coprime_dvd_vecDetC_of_inLat hcop hdu_lat hw₂_lat with ⟨q, hq⟩
      have : vecDetC du w₂ = vecDetC u₁ w₂ - vecDetC u₂ w₂ := by
        dsimp only [du]; unfold vecDetC; ring
      have : q = 0 := by nlinarith
      rw [hq, this, mul_zero]
    have hz2 : vecDetC w₁ du = 0 := by
      rcases coprime_dvd_vecDetC_of_inLat hcop hw₁_lat hdu_lat with ⟨q, hq⟩
      have : vecDetC w₁ du = vecDetC w₁ u₁ - vecDetC w₁ u₂ := by
        dsimp only [du]; unfold vecDetC; ring
      have : q = 0 := by nlinarith
      rw [hq, this, mul_zero]
    have hcr := vecDetC_cramer w₁ w₂ du
    simp only [hdetm, hz1, hz2, zero_mul, add_zero] at hcr
    have hdu1z : u₁.1 - u₂.1 = 0 := (mul_eq_zero.mp hcr.1).resolve_left (by omega)
    have hdu2z : u₁.2 - u₂.2 = 0 := (mul_eq_zero.mp hcr.2).resolve_left (by omega)
    have hx_eq : x₁ = x₂ := Prod.ext (by omega) (by omega)
    have hu_eq : u₁ = u₂ := Prod.ext (by omega) (by omega)
    exact Prod.ext hx_eq hu_eq
  have hTarget_card : Target.card = 25 * (L₁ * L₂) := by
    simp only [Target, Finset.card_product, Int.card_Ico]
    rw [show (3 * (L₁ : ℤ) - -2 * (L₁ : ℤ)).toNat = 5 * L₁ by omega,
      show (3 * (L₂ : ℤ) - -2 * (L₂ : ℤ)).toNat = 5 * L₂ by omega]; ring
  calc Sm.card * m ≤ Sm.card * F.card := Nat.mul_le_mul_left Sm.card hF_ge
    _ = ((Sm ×ˢ F).image pack).card := by
        rw [Finset.card_image_of_injOn hpack_inj, Finset.card_product]
    _ ≤ 25 * (L₁ * L₂) := (Finset.card_le_card hpack_mem).trans_eq hTarget_card

/-- Shifted-box primitive-vector congruence bound: for any set `D'` of canonical primitive vectors
with `1 ≤ d.1 ≤ A` and `1 ≤ |d.2| ≤ B` and any prime `p ∤ a₁`, at most `1 + 200 * A * B / p`
vectors `d ∈ D'` satisfy `p ∣ a₁ * d.1 + a₂ * d.2`. -/
theorem shrunken_box_primDir_card_le {A B p : ℕ} {a₁ a₂ : ℤ} {D' : Finset (ℤ × ℤ)}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : Nat.Prime p) (ha₁ : ¬ (p : ℤ) ∣ a₁)
    (hD' : ∀ d ∈ D', IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B) :
    (D'.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ 1 + 200 * A * B / p := by
  set S := D'.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2
  by_cases hS1 : S.card ≤ 1
  · exact hS1.trans (Nat.le_add_right _ _)
  · obtain ⟨d₁, hd₁, d₂, hd₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hdet_ne : d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 :=
      primDir_det_ne_zero (hD' d₁ (Finset.mem_filter.mp hd₁).1).1
        (hD' d₂ (Finset.mem_filter.mp hd₂).1).1 hne
    let c' : ℤ := -a₂ * (B : ℤ)
    let shift : ℤ × ℤ → ℕ × ℕ := fun d ↦ (d.1.toNat, (d.2 + (B : ℤ)).toNat)
    set T := (Finset.range (A + 1) ×ˢ Finset.range (2 * B + 1)).filter
      fun u ↦ (p : ℤ) ∣ c' + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
    have hshift_mem : ∀ d ∈ S, shift d ∈ T := fun d hd ↦ by
      have hs := hD' d (Finset.mem_filter.mp hd).1
      have hx : ((shift d).1 : ℤ) = d.1 := by dsimp only [shift]; omega
      have hy : ((shift d).2 : ℤ) = d.2 + (B : ℤ) := by dsimp only [shift]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp only [shift]; omega),
         Finset.mem_range.mpr (by dsimp only [shift]; omega)⟩, ?_⟩
      rw [hx, hy, show c' + a₁ * d.1 + a₂ * (d.2 + (B : ℤ)) = a₁ * d.1 + a₂ * d.2 by
        dsimp only [c']; ring]
      exact (Finset.mem_filter.mp hd).2
    have hshift_inj : Set.InjOn shift (S : Set (ℤ × ℤ)) := fun x hx y hy heq ↦ by
      have hx' := hD' x (Finset.mem_filter.mp hx).1; have hy' := hD' y (Finset.mem_filter.mp hy).1
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [shift] at h1 h2; exact Prod.ext (by omega) (by omega)
    have hu₀_mem : ((0 : ℕ), B) ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
       by rw [show c' + a₁ * ((0 : ℕ) : ℤ) + a₂ * (B : ℤ) = 0 by dsimp only [c']; ring]; simp⟩
    have hnc : IsNonCollinear T := by
      refine ⟨(0, B), hu₀_mem, shift d₁, hshift_mem d₁ hd₁, shift d₂, hshift_mem d₂ hd₂, ?_⟩
      have h1 := hD' d₁ (Finset.mem_filter.mp hd₁).1; have h2 := hD' d₂ (Finset.mem_filter.mp hd₂).1
      have hx1 : ((shift d₁).1 : ℤ) = d₁.1 := by dsimp only [shift]; omega
      have hy1 : ((shift d₁).2 : ℤ) = d₁.2 + (B : ℤ) := by dsimp only [shift]; omega
      have hx2 : ((shift d₂).1 : ℤ) = d₂.1 := by dsimp only [shift]; omega
      have hy2 : ((shift d₂).2 : ℤ) = d₂.2 + (B : ℤ) := by dsimp only [shift]; omega
      rw [show det2 (0, B) (shift d₁) (shift d₂) = d₁.1 * d₂.2 - d₁.2 * d₂.1 by
        unfold det2; rw [hx1, hy1, hx2, hy2]; push_cast; ring]
      exact hdet_ne
    have hcop : IsCoprime (p : ℤ) a₁ :=
      (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr ha₁
    have hpack := noncollinear_card_mul_coprime_le (L₁ := A + 1) (L₂ := 2 * B + 1)
      (by omega) (by omega) hp.one_le hcop hnc
    have hS_le_T : S.card ≤ T.card := by
      rw [← Finset.card_image_of_injOn hshift_inj]
      exact Finset.card_le_card fun _ hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨d, hd, rfl⟩; exact hshift_mem d hd
    have hmul_le : S.card * p ≤ 200 * A * B := by
      have : 25 * ((A + 1) * (2 * B + 1)) ≤ 200 * A * B := by nlinarith
      exact (Nat.mul_le_mul_right p hS_le_T).trans (hpack.trans this)
    exact ((Nat.le_div_iff_mul_le hp.pos).mpr hmul_le).trans (Nat.le_add_left _ _)

/-! ### Ordered Non-Collinear Triples Cube Bound -/

private def primLineOfPair (u v : ℕ × ℕ) : (ℤ × ℤ) × ℤ :=
  let dir := normDir' ((v.1 : ℤ) - u.1) ((v.2 : ℤ) - u.2)
  (dir, dir.2 * (u.1 : ℤ) - dir.1 * (u.2 : ℤ))

private theorem primLineOfPair_spec {u v : ℕ × ℕ} (hne : u ≠ v) :
    IsPrimDir (primLineOfPair u v).1 ∧
      ∀ w : ℕ × ℕ, onLine (primLineOfPair u v) w ↔ det2 u v w = 0 := by
  have hd_ne : (v.1 : ℤ) - u.1 ≠ 0 ∨ (v.2 : ℤ) - u.2 ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Prod.ext (by omega) (by omega))
  obtain ⟨hprim, s, hs_ne, hdx, hdy⟩ := normDir'_spec hd_ne
  set dir := normDir' ((v.1 : ℤ) - u.1) ((v.2 : ℤ) - u.2)
  refine ⟨hprim, fun w ↦ ?_⟩
  have hid : det2 u v w =
      -s * (dir.2 * (w.1 : ℤ) - dir.1 * (w.2 : ℤ) - (dir.2 * (u.1 : ℤ) - dir.1 * (u.2 : ℤ))) := by
    unfold det2; rw [hdx, hdy]; ring
  constructor
  · intro hon
    have hsub : dir.2 * (w.1 : ℤ) - dir.1 * (w.2 : ℤ) -
        (dir.2 * (u.1 : ℤ) - dir.1 * (u.2 : ℤ)) = 0 := by
      change dir.2 * (w.1 : ℤ) - dir.1 * (w.2 : ℤ) = dir.2 * (u.1 : ℤ) - dir.1 * (u.2 : ℤ) at hon
      linarith
    rw [hid, hsub, mul_zero]
  · intro hdet
    rw [hid] at hdet
    have hz : dir.2 * (w.1 : ℤ) - dir.1 * (w.2 : ℤ) -
        (dir.2 * (u.1 : ℤ) - dir.1 * (u.2 : ℤ)) = 0 :=
      (mul_eq_zero.mp hdet).resolve_left (neg_ne_zero.mpr hs_ne)
    change dir.2 * (w.1 : ℤ) - dir.1 * (w.2 : ℤ) = dir.2 * (u.1 : ℤ) - dir.1 * (u.2 : ℤ)
    linarith

/-- For every finite point set `N ⊆ ℕ × ℕ`, there exists a primitive integer line `ℓ` such that
setting `L := N.filter (onLine ℓ)` and `r := (N \ L).card`, we have
`r ^ 3 ≤ #{(u, v, w) ∈ N^3 : det2 u v w ≠ 0}`. -/
theorem ordered_noncollinear_triples_ge_cube (N : Finset (ℕ × ℕ)) :
    ∃ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 ∧
      (N \ N.filter (onLine ℓ)).card ^ 3 ≤
        ((N ×ˢ (N ×ˢ N)).filter fun t ↦ det2 t.1 t.2.1 t.2.2 ≠ 0).card := by
  classical
  have hprim10 : IsPrimDir ((1 : ℤ), (0 : ℤ)) := ⟨by decide, Or.inl (by decide)⟩
  by_cases hN2 : N.card ≤ 1
  · by_cases hN0 : N = ∅
    · exact ⟨((1, 0), 0), hprim10, by simp [hN0]⟩
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hN0
      have hN_eq : N = {u₀} := by
        ext u; simp only [Finset.mem_singleton]
        refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hu₀⟩
        by_contra hne; have := Finset.one_lt_card.mpr ⟨u, hu, u₀, hu₀, hne⟩; omega
      refine ⟨((1, 0), -(u₀.2 : ℤ)), hprim10, ?_⟩
      have hfil : N.filter (onLine ((1, 0), -(u₀.2 : ℤ))) = N := by
        rw [hN_eq]; simp [onLine]
      rw [hfil, Finset.sdiff_self]; simp
  · have hNE : N.offDiag.Nonempty := by
      obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < N.card)
      exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, hne⟩⟩
    let lineCard : (ℕ × ℕ) × (ℕ × ℕ) → ℕ :=
      fun uv ↦ (N.filter (onLine (primLineOfPair uv.1 uv.2))).card
    obtain ⟨⟨u₀, v₀⟩, huv₀, hmax⟩ := Finset.exists_max_image N.offDiag lineCard hNE
    rcases Finset.mem_offDiag.mp huv₀ with ⟨hu₀, hv₀, hne₀⟩
    set ℓ₀ := primLineOfPair u₀ v₀
    obtain ⟨hprim₀, hon₀⟩ := primLineOfPair_spec hne₀
    set L := N.filter (onLine ℓ₀)
    set r := (N \ L).card
    have hm₀_add_r : L.card + r = N.card := by
      have hcs : (N \ L).card + L.card = N.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ N)
      change r + L.card = N.card at hcs; omega
    have hm₀_ge2 : 2 ≤ L.card := by
      have hu₀L : u₀ ∈ L := Finset.mem_filter.mpr ⟨hu₀, (hon₀ u₀).mpr (by unfold det2; ring)⟩
      have hv₀L : v₀ ∈ L := Finset.mem_filter.mpr ⟨hv₀, (hon₀ v₀).mpr (by unfold det2; ring)⟩
      exact Nat.succ_le_of_lt (Finset.one_lt_card.mpr ⟨u₀, hu₀L, v₀, hv₀L, hne₀⟩)
    refine ⟨ℓ₀, hprim₀, ?_⟩
    set Triples := (N ×ˢ (N ×ˢ N)).filter fun t ↦ det2 t.1 t.2.1 t.2.2 ≠ 0
    have htri_ge : ∑ uv ∈ N.offDiag, (N.filter fun w ↦ det2 uv.1 uv.2 w ≠ 0).card ≤
        Triples.card := by
      have hbi_eq :
          (N.offDiag.biUnion fun uv ↦
            (N.filter fun w ↦ det2 uv.1 uv.2 w ≠ 0).image fun w ↦ (uv.1, (uv.2, w))).card =
          ∑ uv ∈ N.offDiag, (N.filter fun w ↦ det2 uv.1 uv.2 w ≠ 0).card := by
        rw [Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun uv _ ↦
            Finset.card_image_of_injective _ fun w₁ w₂ h ↦ congrArg (Prod.snd ∘ Prod.snd) h
        · intro uv₁ _ uv₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ht₂ with ⟨_, _, h⟩
          exact hne (Prod.ext (congrArg Prod.fst h).symm (congrArg (Prod.fst ∘ Prod.snd) h).symm)
      rw [← hbi_eq]
      refine Finset.card_le_card fun t ht ↦ ?_
      rcases Finset.mem_biUnion.mp ht with ⟨uv, huv, ht'⟩
      rcases Finset.mem_image.mp ht' with ⟨w, hw, rfl⟩
      rcases Finset.mem_offDiag.mp huv with ⟨hu, hv, _⟩
      rcases Finset.mem_filter.mp hw with ⟨hwN, hdet⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hwN⟩⟩, hdet⟩
    have hfiber_ge : ∀ uv ∈ N.offDiag, r ≤ (N.filter fun w ↦ det2 uv.1 uv.2 w ≠ 0).card := by
      intro uv huv
      have hspec := (primLineOfPair_spec (Finset.mem_offDiag.mp huv).2.2).2
      have hzero_le : (N.filter fun w ↦ det2 uv.1 uv.2 w = 0).card ≤ L.card := by
        have hzero_eq : (N.filter fun w ↦ det2 uv.1 uv.2 w = 0) =
            N.filter (onLine (primLineOfPair uv.1 uv.2)) := by
          ext w; simp only [Finset.mem_filter, hspec w]
        rw [hzero_eq]; exact hmax uv huv
      have htot := Finset.card_filter_add_card_filter_not (s := N)
        (p := fun w ↦ det2 uv.1 uv.2 w = 0)
      change (N.filter fun w ↦ det2 uv.1 uv.2 w = 0).card +
        (N.filter fun w ↦ det2 uv.1 uv.2 w ≠ 0).card = N.card at htot
      omega
    have hsum_ge : N.card * (N.card - 1) * r ≤ Triples.card := by
      calc N.card * (N.card - 1) * r
          = N.offDiag.card * r := by
              rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
        _ = ∑ _uv ∈ N.offDiag, r := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ uv ∈ N.offDiag, (N.filter fun w ↦ det2 uv.1 uv.2 w ≠ 0).card :=
              Finset.sum_le_sum hfiber_ge
        _ ≤ Triples.card := htri_ge
    have hcube : r ^ 3 ≤ N.card * (N.card - 1) * r := by
      rw [pow_three, ← mul_assoc]
      exact Nat.mul_le_mul_right r (Nat.mul_le_mul (by omega) (by omega))
    exact hcube.trans hsum_ge

/-! ### Forward and Reverse Kovari-Sos-Turan Incidence Bounds -/

/-- Exact quadratic Kovari-Sos-Turan double-counting bound on a bipartite incidence relation:
if every pair of distinct elements of `D` shares at most `s` neighbors in `P`, then
`E ^ 2 ≤ |P| * (s * |D| ^ 2 + E)` where `E = ∑ d ∈ D, |(P.filter (inc d))|`. -/
theorem forward_kst_quad_bound {α β : Type*}
    (D : Finset α) (P : Finset β) (inc : α → β → Prop) [DecidableRel inc] {s : ℕ}
    (hpair : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      (P.filter fun p ↦ inc d₁ p ∧ inc d₂ p).card ≤ s) :
    (∑ d ∈ D, (P.filter (inc d)).card) ^ 2 ≤
      P.card * (s * D.card ^ 2 + ∑ d ∈ D, (P.filter (inc d)).card) := by
  classical
  let degP : β → ℕ := fun p ↦ (D.filter fun d ↦ inc d p).card
  set E := ∑ d ∈ D, (P.filter (inc d)).card
  have hE_eq : E = ∑ p ∈ P, degP p := by
    simp only [E, degP, Finset.card_filter]; exact Finset.sum_comm
  have hcs : E ^ 2 ≤ P.card * ∑ p ∈ P, degP p ^ 2 := by
    rw [hE_eq]; exact sq_sum_le_card_mul_sum_sq
  have hsq_split : ∑ p ∈ P, degP p ^ 2 = (∑ p ∈ P, degP p * (degP p - 1)) + E := by
    rw [hE_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    cases degP p with | zero => simp | succ k => simp [pow_two]; ring
  have hpair_sum : ∑ p ∈ P, degP p * (degP p - 1) ≤ s * D.card ^ 2 := by
    have hrew : ∑ p ∈ P, degP p * (degP p - 1) =
        ∑ uv ∈ D.offDiag, (P.filter fun p ↦ inc uv.1 p ∧ inc uv.2 p).card := by
      have h1 : ∀ p ∈ P, degP p * (degP p - 1) = (D.filter fun d ↦ inc d p).offDiag.card := by
        intro p _; rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [Finset.sum_congr rfl h1]
      have h2 : ∀ p ∈ P, (D.filter fun d ↦ inc d p).offDiag.card =
          ∑ uv ∈ D.offDiag, if inc uv.1 p ∧ inc uv.2 p then 1 else 0 := fun p _ ↦ by
        rw [← Finset.card_filter]; congr 1; ext uv
        simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun uv _ ↦ by rw [Finset.card_filter]
    rw [hrew]
    calc ∑ uv ∈ D.offDiag, (P.filter fun p ↦ inc uv.1 p ∧ inc uv.2 p).card
        ≤ ∑ _uv ∈ D.offDiag, s := Finset.sum_le_sum fun uv huv ↦ by
            rcases Finset.mem_offDiag.mp huv with ⟨h1, h2, hne⟩; exact hpair uv.1 h1 uv.2 h2 hne
      _ = D.offDiag.card * s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D.card ^ 2 * s := by
            rw [Finset.offDiag_card, pow_two]; exact Nat.mul_le_mul_right s (Nat.sub_le _ _)
      _ = s * D.card ^ 2 := mul_comm _ _
  calc E ^ 2 ≤ P.card * ∑ p ∈ P, degP p ^ 2 := hcs
    _ = P.card * ((∑ p ∈ P, degP p * (degP p - 1)) + E) := by rw [hsq_split]
    _ ≤ P.card * (s * D.card ^ 2 + E) :=
        Nat.mul_le_mul_left P.card (Nat.add_le_add_right hpair_sum E)

/-- Forward Kovari-Sos-Turan dichotomy: under minimum degree `W` on `D` and pairwise codegree
bound `s`, either `|D| * W ≤ 2 * |P|` or `(|D| * W) ^ 2 ≤ 2 * s * |P| * |D| ^ 2`. -/
theorem forward_kst_bound {α β : Type*}
    (D : Finset α) (P : Finset β) (inc : α → β → Prop) [DecidableRel inc]
    {W s : ℕ}
    (hdeg : ∀ d ∈ D, W ≤ (P.filter (inc d)).card)
    (hpair : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      (P.filter fun p ↦ inc d₁ p ∧ inc d₂ p).card ≤ s) :
    D.card * W ≤ 2 * P.card ∨ (D.card * W) ^ 2 ≤ 2 * s * P.card * D.card ^ 2 := by
  set E := ∑ d ∈ D, (P.filter (inc d)).card
  have hDW_le : D.card * W ≤ E := by
    calc D.card * W = ∑ _d ∈ D, W := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ E := Finset.sum_le_sum hdeg
  have hquad : E ^ 2 ≤ P.card * (s * D.card ^ 2 + E) := forward_kst_quad_bound D P inc hpair
  by_cases hE : E ≤ 2 * P.card
  · exact Or.inl (hDW_le.trans hE)
  · right
    have h2PE : 2 * P.card * E ≤ E ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right E (by omega)
    have hE2 : E ^ 2 ≤ 2 * s * P.card * D.card ^ 2 := by
      have hmul : P.card * (s * D.card ^ 2 + E) = s * P.card * D.card ^ 2 + P.card * E := by ring
      rw [hmul] at hquad; nlinarith
    exact (Nat.pow_le_pow_left hDW_le 2).trans hE2

/-- General reverse Kovari-Sos-Turan bound via disjoint `(s + 1)`-subsets:
if every `d ∈ D` has at least `W` neighbors in `P` and every distinct pair in `D` shares at most
`s` neighbors, then `|D| * Nat.choose W (s + 1) ≤ Nat.choose |P| (s + 1)`. -/
theorem reverse_kst_general_bound {α β : Type*}
    (D : Finset α) (P : Finset β) (inc : α → β → Prop) [DecidableRel inc]
    {W s : ℕ}
    (hdeg : ∀ d ∈ D, W ≤ (P.filter (inc d)).card)
    (hpair : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      (P.filter fun p ↦ inc d₁ p ∧ inc d₂ p).card ≤ s) :
    D.card * Nat.choose W (s + 1) ≤ Nat.choose P.card (s + 1) := by
  classical
  let C : α → Finset (Finset β) := fun d ↦ (P.filter (inc d)).powersetCard (s + 1)
  have hdisj : (D : Set α).PairwiseDisjoint C := fun d₁ hd₁ d₂ hd₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rcases Finset.mem_powersetCard.mp hS₁ with ⟨hsub₁, hcard⟩
    rcases Finset.mem_powersetCard.mp hS₂ with ⟨hsub₂, _⟩
    have hsub : S ⊆ P.filter fun p ↦ inc d₁ p ∧ inc d₂ p := fun p hp ↦
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (hsub₁ hp)).1, (Finset.mem_filter.mp (hsub₁ hp)).2,
         (Finset.mem_filter.mp (hsub₂ hp)).2⟩
    have hle := (Finset.card_le_card hsub).trans (hpair d₁ hd₁ d₂ hd₂ hne)
    omega
  have hsub : D.biUnion C ⊆ P.powersetCard (s + 1) := fun S hS ↦ by
    rcases Finset.mem_biUnion.mp hS with ⟨d, _, hSd⟩
    exact Finset.powersetCard_mono (Finset.filter_subset _ _) hSd
  calc D.card * Nat.choose W (s + 1)
      = ∑ _d ∈ D, Nat.choose W (s + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ d ∈ D, (C d).card := Finset.sum_le_sum fun d hd ↦ by
          dsimp only [C]; rw [Finset.card_powersetCard]; exact Nat.choose_le_choose _ (hdeg d hd)
    _ = (D.biUnion C).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (P.powersetCard (s + 1)).card := Finset.card_le_card hsub
    _ = Nat.choose P.card (s + 1) := Finset.card_powersetCard _ _

/-- Reverse Kovari-Sos-Turan bound for `s = 1`:
`|D| * W * (W - 1) ≤ |P| * (|P| - 1)` when every distinct pair in `D` shares at most `1`
neighbor in `P`. -/
theorem reverse_kst_s1_bound {α β : Type*}
    (D : Finset α) (P : Finset β) (inc : α → β → Prop) [DecidableRel inc] {W : ℕ}
    (hdeg : ∀ d ∈ D, W ≤ (P.filter (inc d)).card)
    (hpair : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      (P.filter fun p ↦ inc d₁ p ∧ inc d₂ p).card ≤ 1) :
    D.card * (W * (W - 1)) ≤ P.card * (P.card - 1) := by
  have h := reverse_kst_general_bound D P inc (W := W) (s := 1) hdeg hpair
  have h2 : ∀ k : ℕ, 2 * Nat.choose k 2 = k * (k - 1) := fun k ↦ by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  have hm := Nat.mul_le_mul_left 2 h
  rw [show 2 * (D.card * Nat.choose W 2) = D.card * (2 * Nat.choose W 2) by ring, h2 W, h2 P.card]
    at hm
  exact hm

/-- Reverse Kovari-Sos-Turan cubic bound for `s = 2`:
if `3 ≤ W` and every distinct pair in `D` shares at most `2` neighbors in `P`, then
`|D| * W ^ 3 ≤ 27 * |P| ^ 3`. -/
theorem reverse_kst_s2_bound {α β : Type*}
    (D : Finset α) (P : Finset β) (inc : α → β → Prop) [DecidableRel inc] {W : ℕ}
    (hW3 : 3 ≤ W)
    (hdeg : ∀ d ∈ D, W ≤ (P.filter (inc d)).card)
    (hpair : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      (P.filter fun p ↦ inc d₁ p ∧ inc d₂ p).card ≤ 2) :
    D.card * W ^ 3 ≤ 27 * P.card ^ 3 := by
  have h := reverse_kst_general_bound D P inc (W := W) (s := 2) hdeg hpair
  have h3 : ∀ k : ℕ, 6 * Nat.choose k 3 = k * (k - 1) * (k - 2) := fun k ↦ by
    induction k with
    | zero => decide
    | succ m ih =>
      rw [Nat.choose_succ_succ, mul_add, ih]
      have h2m : 2 * Nat.choose m 2 = m * (m - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
      cases m with
      | zero => decide
      | succ r =>
        cases r with
        | zero => decide
        | succ q =>
          have h6 : 6 * Nat.choose (q + 2) 2 = 3 * ((q + 2) * (q + 1)) := by
            have : (q + 2) - 1 = q + 1 := by omega
            rw [this] at h2m; linarith
          have hs1 : q + 2 - 1 = q + 1 := by omega
          have hs2 : q + 2 - 2 = q := by omega
          have hs3 : q + 3 - 1 = q + 2 := by omega
          have hs4 : q + 3 - 2 = q + 1 := by omega
          rw [hs1, hs2, hs3, hs4]; linarith [show 3 * ((q + 2) * (q + 1)) + (q + 2) * (q + 1) * q =
            (q + 3) * (q + 2) * (q + 1) by ring]
  have hW_lb : W ^ 3 ≤ 27 * Nat.choose W 3 := by
    have hmul : 6 * W ^ 3 ≤ 6 * (27 * Nat.choose W 3) := by
      rw [show 6 * (27 * Nat.choose W 3) = 27 * (6 * Nat.choose W 3) by ring, h3 W]
      obtain ⟨m, rfl⟩ : ∃ m, W = m + 3 := ⟨W - 3, by omega⟩
      have h1 : m + 3 - 1 = m + 2 := by omega
      have h2 : m + 3 - 2 = m + 1 := by omega
      rw [h1, h2]
      calc 6 * (m + 3) ^ 3 ≤ 6 * (m + 3) ^ 3 + (21 * m ^ 3 + 108 * m ^ 2 + 135 * m) :=
            Nat.le_add_right _ _
        _ = 27 * ((m + 3) * (m + 2) * (m + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  have hP_ub : Nat.choose P.card 3 ≤ P.card ^ 3 := by
    have hmul : 6 * Nat.choose P.card 3 ≤ 6 * P.card ^ 3 := by
      calc 6 * Nat.choose P.card 3 = P.card * (P.card - 1) * (P.card - 2) := h3 P.card
        _ ≤ P.card * P.card * P.card :=
            Nat.mul_le_mul (Nat.mul_le_mul_left P.card (Nat.sub_le P.card 1)) (Nat.sub_le P.card 2)
        _ ≤ 6 * (P.card * P.card * P.card) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 6 * P.card ^ 3 := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  calc D.card * W ^ 3 ≤ D.card * (27 * Nat.choose W 3) := Nat.mul_le_mul_left _ hW_lb
    _ = 27 * (D.card * Nat.choose W 3) := by ring
    _ ≤ 27 * Nat.choose P.card 3 := Nat.mul_le_mul_left 27 h
    _ ≤ 27 * P.card ^ 3 := Nat.mul_le_mul_left 27 hP_ub

/-! ### Finite 1D Line Pair-Capacity Lemma -/

private theorem line_var_bucket_bound
    {I : Finset (ℕ × ℕ)} {P₁_v P₂_v : Finset ℕ} {f : ℕ × ℕ → ℤ}
    {P₁c P₂c D₂ r₁ M_max p₂_min k : ℕ}
    (hP₁v : P₁_v.card ≤ P₁c) (hp₂ : 1 ≤ p₂_min)
    (hd₂_le : ∀ u ∈ I, (P₂_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₂)
    (hpair : ∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ ≠ u₂ →
      (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₁ ∧ (p : ℤ) ∣ f u₂).card ≤ r₁)
    (hsum_d₂ : ((∑ u ∈ I, (P₂_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card : ℕ) : ℝ) ≤
      (P₂c : ℝ) * (1 + (M_max : ℝ) / (p₂_min : ℝ))) :
    let d₁ : ℕ × ℕ → ℕ := fun u ↦ (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
    let d₂ : ℕ × ℕ → ℕ := fun u ↦ (P₂_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
    let Wk := I.filter fun u ↦ 2 ^ k ≤ d₁ u ∧ d₁ u < 2 ^ (k + 1)
    ((∑ u ∈ Wk, d₁ u * d₂ u : ℕ) : ℝ) ≤
      4 * (P₁c : ℝ) * (D₂ : ℝ) +
        2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁c : ℝ)) *
          ((P₂c : ℝ) * (1 + (M_max : ℝ) / (p₂_min : ℝ))) := by
  dsimp only
  let d₁ : ℕ × ℕ → ℕ := fun u ↦ (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
  let d₂ : ℕ × ℕ → ℕ := fun u ↦ (P₂_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
  set Wk := I.filter fun u ↦ 2 ^ k ≤ d₁ u ∧ d₁ u < 2 ^ (k + 1)
  set δ₁ := 2 ^ k
  have hA_nn : (0 : ℝ) ≤ 4 * (P₁c : ℝ) * (D₂ : ℝ) := by positivity
  have hB_nn : (0 : ℝ) ≤ 2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁c : ℝ)) *
      ((P₂c : ℝ) * (1 + (M_max : ℝ) / (p₂_min : ℝ))) := by positivity
  have hkst := forward_kst_bound Wk P₁_v (fun u p ↦ (p : ℤ) ∣ f u) (W := δ₁) (s := r₁)
    (fun u hu ↦ (Finset.mem_filter.mp hu).2.1)
    (fun u₁ hu₁ u₂ hu₂ hne ↦
      hpair u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1 hne)
  rcases hkst with hsmall | hbig
  · have hnat : ∑ u ∈ Wk, d₁ u * d₂ u ≤ 4 * P₁c * D₂ := by
      calc ∑ u ∈ Wk, d₁ u * d₂ u
          ≤ ∑ _u ∈ Wk, (2 * δ₁) * D₂ := Finset.sum_le_sum fun u hu ↦ by
              have h1 : d₁ u ≤ 2 * δ₁ := by
                have := (Finset.mem_filter.mp hu).2.2; rw [pow_succ'] at this; omega
              exact Nat.mul_le_mul h1 (hd₂_le u (Finset.mem_filter.mp hu).1)
        _ = Wk.card * ((2 * δ₁) * D₂) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * (Wk.card * δ₁) * D₂ := by ring
        _ ≤ 2 * (2 * P₁_v.card) * D₂ := by gcongr
        _ ≤ 4 * P₁c * D₂ := by nlinarith
    have hreal : ((∑ u ∈ Wk, d₁ u * d₂ u : ℕ) : ℝ) ≤ 4 * (P₁c : ℝ) * (D₂ : ℝ) := by
      exact_mod_cast hnat
    linarith
  · by_cases hW0 : Wk.card = 0
    · rw [Finset.card_eq_zero.mp hW0, Finset.sum_empty, Nat.cast_zero]; linarith
    · have hWpos : 0 < Wk.card ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hW0)
      have hδ_sq : δ₁ ^ 2 ≤ 2 * r₁ * P₁c := by
        have h1 : Wk.card ^ 2 * δ₁ ^ 2 ≤ Wk.card ^ 2 * (2 * r₁ * P₁_v.card) := by
          linarith [show (Wk.card * δ₁) ^ 2 = Wk.card ^ 2 * δ₁ ^ 2 by ring,
            show 2 * r₁ * P₁_v.card * Wk.card ^ 2 = Wk.card ^ 2 * (2 * r₁ * P₁_v.card) by ring]
        exact (Nat.le_of_mul_le_mul_left h1 hWpos).trans (Nat.mul_le_mul_left _ hP₁v)
      have hδ_real : (δ₁ : ℝ) ≤ Real.sqrt (2 * (r₁ : ℝ) * (P₁c : ℝ)) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg δ₁)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hδ_sq)
      have hsum_nat : ∑ u ∈ Wk, d₁ u * d₂ u ≤ (2 * δ₁) * ∑ u ∈ I, d₂ u := by
        calc ∑ u ∈ Wk, d₁ u * d₂ u
            ≤ ∑ u ∈ Wk, (2 * δ₁) * d₂ u := Finset.sum_le_sum fun u hu ↦ by
                have h1 : d₁ u ≤ 2 * δ₁ := by
                  have := (Finset.mem_filter.mp hu).2.2; rw [pow_succ'] at this; omega
                exact Nat.mul_le_mul_right _ h1
          _ = (2 * δ₁) * ∑ u ∈ Wk, d₂ u := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * δ₁) * ∑ u ∈ I, d₂ u :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ I))
      have hsum_real : ((∑ u ∈ Wk, d₁ u * d₂ u : ℕ) : ℝ) ≤
          (2 * (δ₁ : ℝ)) * ((∑ u ∈ I, d₂ u : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hsum_nat
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
      have h2δ : 2 * (δ₁ : ℝ) ≤ 2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁c : ℝ)) := by linarith
      have hprod := hsum_real.trans
        (mul_le_mul h2δ hsum_d₂ (Nat.cast_nonneg _) (by positivity))
      linarith

/-- Finite Line Pair-Capacity Lemma: on any primitive integer line `ℓ` intersecting the box
`B = [0, L₁) × [0, L₂)`, the number of pairs `(p₁, p₂) ∈ P₁ × P₂` simultaneously dividing `f(u)`
at some point `u ∈ B ∩ ℓ` is bounded using constant/variable prime splitting, dyadic bucketing
on `P₁`-degrees, 1D pair-overlap Cauchy-Schwarz (`r₁`), and 1D spacing (`max L₁ L₂ / p₂_min`). -/
theorem line_pair_capacity_bound
    {L₁ L₂ H D₁ D₂ p₂_min r₁ : ℕ} {c a₁ a₂ : ℤ} {P₁ P₂ : Finset ℕ}
    {ℓ : (ℤ × ℤ) × ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hp₂_min : 1 ≤ p₂_min)
    (hprim : IsPrimDir ℓ.1)
    (hP₁_prime : ∀ p ∈ P₁, Nat.Prime p) (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p)
    (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hB_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hr₁ : ∀ t : ℕ, 0 < t → t < max L₁ L₂ → (P₁.filter fun p ↦ p ∣ t).card ≤ r₁) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
    (((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B.filter (onLine ℓ), (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).card : ℝ) ≤
      (D₁ : ℝ) * (D₂ : ℝ) + (D₁ : ℝ) * (P₂.card : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) +
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
          (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
            2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
              ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)))) := by
  classical
  dsimp only
  set M_max := max L₁ L₂
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set I := B.filter (onLine ℓ)
  set Cov := (P₁ ×ˢ P₂).filter fun pq ↦ ∃ u ∈ I, (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u
  have hcap₁_u : ∀ u ∈ B, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₁ := fun u hu ↦ by
    have hv := hB_val u hu
    have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = P₁.filter fun p ↦ p ∣ (f u).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₁ (f u).natAbs (by dsimp only [f]; omega) (by dsimp only [f]; omega)
  have hcap₂_u : ∀ u ∈ B, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₂ := fun u hu ↦ by
    have hv := hB_val u hu
    have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = P₂.filter fun p ↦ p ∣ (f u).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₂ (f u).natAbs (by dsimp only [f]; omega) (by dsimp only [f]; omega)
  have hsingle : ∀ u₀ ∈ B, (∀ u ∈ I, f u = f u₀) → (Cov.card : ℝ) ≤ (D₁ : ℝ) * (D₂ : ℝ) := by
    intro u₀ hu₀ hconst
    have hsub : Cov ⊆ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀) ×ˢ
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀) := fun pq hpq ↦ by
      rcases Finset.mem_filter.mp hpq with ⟨hmem, u, huI, h1, h2⟩
      rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
      rw [hconst u huI] at h1 h2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩
    exact_mod_cast (Finset.card_le_card hsub).trans
      (by rw [Finset.card_product]; exact Nat.mul_le_mul (hcap₁_u u₀ hu₀) (hcap₂_u u₀ hu₀))
  have htail_nn : (0 : ℝ) ≤ (D₁ : ℝ) * (P₂.card : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) +
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
        (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
          2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
            ((P₂.card : ℝ) * (1 + (M_max : ℝ) / (p₂_min : ℝ)))) := by positivity
  by_cases hI0 : I.card = 0
  · have hCov0 : Cov = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun pq hpq ↦ by
      rcases (Finset.mem_filter.mp hpq).2 with ⟨u, huI, _, _⟩
      exact absurd (Finset.card_pos.mpr ⟨u, huI⟩) (by omega)
    rw [hCov0, Finset.card_empty, Nat.cast_zero]
    linarith [show (0 : ℝ) ≤ (D₁ : ℝ) * (D₂ : ℝ) by positivity]
  by_cases hI1 : I.card = 1
  · obtain ⟨u₀, hu₀I⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have hall : ∀ u ∈ I, f u = f u₀ := fun u hu ↦ by
      have : u = u₀ := by
        by_contra hne; have := Finset.one_lt_card.mpr ⟨u, hu, u₀, hu₀I, hne⟩; omega
      rw [this]
    linarith [hsingle u₀ (Finset.mem_filter.mp hu₀I).1 hall]
  obtain ⟨u_min, hu_min, k_max, hI_le, hbd1, hbd2, _, hparam, hstep⟩ :=
    line_box_geometry hL₁ hL₂ hprim (by omega : 1 ≤ I.card)
  change I.card ≤ k_max + 1 at hI_le
  obtain ⟨u_step, hu_step_B, hst1, hst2⟩ := hstep (by omega)
  have hu_min_B : u_min ∈ B := (Finset.mem_filter.mp hu_min).1
  set b' : ℤ := a₁ * ℓ.1.1 + a₂ * ℓ.1.2
  have hb'_eq : b' = f u_step - f u_min := by dsimp only [b', f]; rw [hst1, hst2]; ring
  by_cases hb0 : b' = 0
  · have hall : ∀ u ∈ I, f u = f u_min := fun u hu ↦ by
      obtain ⟨k, _, hu1, hu2⟩ := hparam u hu
      have : f u - f u_min = (k : ℤ) * b' := by dsimp only [f, b']; rw [hu1, hu2]; ring
      rw [hb0, mul_zero] at this; linarith
    linarith [hsingle u_min hu_min_B hall]
  have hb'_leH : b'.natAbs ≤ H := by
    have := hB_val u_step hu_step_B; have := hB_val u_min hu_min_B
    dsimp only [f] at hb'_eq; omega
  have hkmax_lt : k_max < M_max := by
    rcases hprim.2 with h1 | ⟨_, h2⟩
    · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]) (le_max_left _ _)
    · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]) (le_max_right _ _)
  set P₁_c := P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b'
  set P₂_c := P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b'
  set P₁_v := P₁ \ P₁_c; set P₂_v := P₂ \ P₂_c
  have hP₁c_le : P₁_c.card ≤ D₁ := by
    have heq : P₁_c = P₁.filter fun p ↦ p ∣ b'.natAbs := by
      ext p; simp only [P₁_c, Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₁ b'.natAbs (Int.natAbs_pos.mpr hb0) hb'_leH
  have hP₂c_le : P₂_c.card ≤ D₂ := by
    have heq : P₂_c = P₂.filter fun p ↦ p ∣ b'.natAbs := by
      ext p; simp only [P₂_c, Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₂ b'.natAbs (Int.natAbs_pos.mpr hb0) hb'_leH
  set Cov_v := (P₁_v ×ˢ P₂_v).filter fun pq ↦ ∃ u ∈ I, (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u
  have hCov_split : Cov.card ≤ D₁ * P₂.card + P₁.card * D₂ + Cov_v.card := by
    have hsub : Cov ⊆ (P₁_c ×ˢ P₂) ∪ (P₁ ×ˢ P₂_c) ∪ Cov_v := fun pq hpq ↦ by
      rcases Finset.mem_filter.mp hpq with ⟨hmem, hex⟩
      rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
      by_cases h1 : (pq.1 : ℤ) ∣ b'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, hp2⟩))
      · by_cases h2 : (pq.2 : ℤ) ∣ b'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hp1, fun hc ↦ h1 (Finset.mem_filter.mp hc).2⟩,
               Finset.mem_sdiff.mpr ⟨hp2, fun hc ↦ h2 (Finset.mem_filter.mp hc).2⟩⟩, hex⟩)
    calc Cov.card ≤ ((P₁_c ×ˢ P₂) ∪ (P₁ ×ˢ P₂_c) ∪ Cov_v).card := Finset.card_le_card hsub
      _ ≤ (P₁_c ×ˢ P₂).card + (P₁ ×ˢ P₂_c).card + Cov_v.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ = P₁_c.card * P₂.card + P₁.card * P₂_c.card + Cov_v.card := by
          simp only [Finset.card_product]
      _ ≤ D₁ * P₂.card + P₁.card * D₂ + Cov_v.card := by gcongr
  let kOf : ℕ × ℕ → ℕ := fun u ↦ if hu : u ∈ I then Classical.choose (hparam u hu) else 0
  have hkOf : ∀ u ∈ I, kOf u ≤ k_max ∧ (u.1 : ℤ) = u_min.1 + (kOf u : ℤ) * ℓ.1.1 ∧
      (u.2 : ℤ) = u_min.2 + (kOf u : ℤ) * ℓ.1.2 := fun u hu ↦ by
    dsimp only [kOf]; split_ifs; exact Classical.choose_spec (hparam u hu)
  have hkOf_inj : Set.InjOn kOf (I : Set (ℕ × ℕ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have h1 := hkOf u₁ hu₁; have h2 := hkOf u₂ hu₂
    rw [heq] at h1; exact Prod.ext (by omega) (by omega)
  let d₁ : ℕ × ℕ → ℕ := fun u ↦ (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
  let d₂ : ℕ × ℕ → ℕ := fun u ↦ (P₂_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
  have hd₁_le : ∀ u ∈ I, d₁ u ≤ D₁ := fun u hu ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
      (hcap₁_u u (Finset.mem_filter.mp hu).1)
  have hd₂_le : ∀ u ∈ I, d₂ u ≤ D₂ := fun u hu ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
      (hcap₂_u u (Finset.mem_filter.mp hu).1)
  have hsum_d₂ : ((∑ u ∈ I, d₂ u : ℕ) : ℝ) ≤
      (P₂.card : ℝ) * (1 + (M_max : ℝ) / (p₂_min : ℝ)) := by
    have hdeg₂ : ∀ p ∈ P₂_v, (I.filter fun u ↦ (p : ℤ) ∣ f u).card ≤ M_max / p₂_min + 1 := by
      intro p hp
      have hpP₂ := (Finset.mem_sdiff.mp hp).1
      have hp_ndvd : ¬ (p : ℤ) ∣ b' := fun h ↦
        (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpP₂, h⟩)
      have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (hP₂_prime p hpP₂)
      let qMap : ℕ × ℕ → ℕ := fun u ↦ kOf u / p
      have hq_sub : (I.filter fun u ↦ (p : ℤ) ∣ f u).image qMap ⊆
          Finset.range (k_max / p + 1) := fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (hkOf u (Finset.mem_filter.mp hu).1).1))
      have hq_inj : Set.InjOn qMap ((I.filter fun u ↦ (p : ℤ) ∣ f u : Finset _) : Set _) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hs1 := hkOf u₁ (Finset.mem_filter.mp hu₁).1
        have hs2 := hkOf u₂ (Finset.mem_filter.mp hu₂).1
        have hdiff : (p : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂) * b' := by
          rw [show ((kOf u₁ : ℤ) - kOf u₂) * b' = f u₁ - f u₂ by
            dsimp only [f, b']; rw [hs1.2.1, hs1.2.2, hs2.2.1, hs2.2.2]; ring]
          exact dvd_sub (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
        have hmod : kOf u₁ % p = kOf u₂ % p := by
          exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
            ((hp_primeZ.dvd_or_dvd hdiff).resolve_right hp_ndvd))
        have hk_eq : kOf u₁ = kOf u₂ := by
          have h1 := Nat.div_add_mod (kOf u₁) p; have h2 := Nat.div_add_mod (kOf u₂) p
          have hdiv : kOf u₁ / p = kOf u₂ / p := heq; rw [hdiv, hmod] at h1; omega
        exact hkOf_inj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hk_eq
      have hcard_p := (Finset.card_image_of_injOn hq_inj).symm.trans_le
        ((Finset.card_le_card hq_sub).trans_eq (Finset.card_range _))
      have hdiv_le := (Nat.div_le_div_right (by omega : k_max ≤ M_max)).trans
        (Nat.div_le_div_left (hP₂_ge p hpP₂) (by omega : 0 < p₂_min))
      omega
    have hsum_nat : ∑ u ∈ I, d₂ u ≤ P₂.card * (M_max / p₂_min + 1) := by
      rw [show ∑ u ∈ I, d₂ u = ∑ p ∈ P₂_v, (I.filter fun u ↦ (p : ℤ) ∣ f u).card by
        simp only [d₂, Finset.card_filter]; exact Finset.sum_comm]
      calc ∑ p ∈ P₂_v, (I.filter fun u ↦ (p : ℤ) ∣ f u).card
          ≤ ∑ _p ∈ P₂_v, (M_max / p₂_min + 1) := Finset.sum_le_sum hdeg₂
        _ = P₂_v.card * (M_max / p₂_min + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ P₂.card * (M_max / p₂_min + 1) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    have hdiv_real : ((M_max / p₂_min : ℕ) : ℝ) ≤ (M_max : ℝ) / (p₂_min : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < p₂_min))]
      exact_mod_cast Nat.div_mul_le_self M_max p₂_min
    have hcast : ((∑ u ∈ I, d₂ u : ℕ) : ℝ) ≤
        (P₂.card : ℝ) * (((M_max / p₂_min : ℕ) : ℝ) + 1) := by exact_mod_cast hsum_nat
    nlinarith [Nat.cast_nonneg (α := ℝ) P₂.card]
  have hpair_I : ∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ ≠ u₂ →
      (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₁ ∧ (p : ℤ) ∣ f u₂).card ≤ r₁ := by
    intro u₁ hu₁ u₂ hu₂ hne
    have hs1 := hkOf u₁ hu₁; have hs2 := hkOf u₂ hu₂
    have hk_ne : kOf u₁ ≠ kOf u₂ := fun heq ↦ hne (hkOf_inj hu₁ hu₂ heq)
    set t := ((kOf u₁ : ℤ) - kOf u₂).natAbs
    refine (Finset.card_le_card (t := P₁.filter fun p ↦ p ∣ t) fun p hp ↦ ?_).trans
      (hr₁ t (Int.natAbs_pos.mpr (by omega)) (by omega))
    rcases Finset.mem_filter.mp hp with ⟨hpv, h1, h2⟩
    have hpP₁ := (Finset.mem_sdiff.mp hpv).1
    have hp_ndvd : ¬ (p : ℤ) ∣ b' := fun h ↦
      (Finset.mem_sdiff.mp hpv).2 (Finset.mem_filter.mpr ⟨hpP₁, h⟩)
    have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (hP₁_prime p hpP₁)
    have hdiff : (p : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂) * b' := by
      rw [show ((kOf u₁ : ℤ) - kOf u₂) * b' = f u₁ - f u₂ by
        dsimp only [f, b']; rw [hs1.2.1, hs1.2.2, hs2.2.1, hs2.2.2]; ring]
      exact dvd_sub h1 h2
    exact Finset.mem_filter.mpr
      ⟨hpP₁, Int.ofNat_dvd_left.mp ((hp_primeZ.dvd_or_dvd hdiff).resolve_right hp_ndvd)⟩
  set K₁ := Nat.log 2 D₁ + 1
  let W : ℕ → Finset (ℕ × ℕ) := fun k ↦ I.filter fun u ↦ 2 ^ k ≤ d₁ u ∧ d₁ u < 2 ^ (k + 1)
  have hCov_v_le : Cov_v.card ≤ ∑ k ∈ Finset.range K₁, ∑ u ∈ W k, d₁ u * d₂ u := by
    have hbi_sub : Cov_v ⊆ (Finset.range K₁).biUnion fun k ↦
        (W k).biUnion fun u ↦
          (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ×ˢ
            (P₂_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) := fun pq hpq ↦ by
      rcases Finset.mem_filter.mp hpq with ⟨hmem, u, huI, h1, h2⟩
      rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
      have hd1_pos : 0 < d₁ u := Finset.card_pos.mpr ⟨pq.1, Finset.mem_filter.mpr ⟨hp1, h1⟩⟩
      set k := Nat.log 2 (d₁ u)
      exact Finset.mem_biUnion.mpr ⟨k,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hd₁_le u huI))),
        Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huI,
          Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d₁ u)⟩,
          Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩⟩
    calc Cov_v.card
        ≤ ((Finset.range K₁).biUnion fun k ↦ (W k).biUnion fun u ↦
            (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ×ˢ
              (P₂_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u)).card := Finset.card_le_card hbi_sub
      _ ≤ ∑ k ∈ Finset.range K₁,
            ((W k).biUnion fun u ↦
              (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ×ˢ
                (P₂_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u)).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range K₁, ∑ u ∈ W k, d₁ u * d₂ u := Finset.sum_le_sum fun k _ ↦
            Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun u _ ↦ Finset.card_product _ _)
  have hCov_v_real : (Cov_v.card : ℝ) ≤ (K₁ : ℝ) *
      (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
        2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
          ((P₂.card : ℝ) * (1 + (M_max : ℝ) / (p₂_min : ℝ)))) := by
    have h1 : (Cov_v.card : ℝ) ≤ ∑ k ∈ Finset.range K₁, ((∑ u ∈ W k, d₁ u * d₂ u : ℕ) : ℝ) := by
      exact_mod_cast hCov_v_le
    refine h1.trans ((Finset.sum_le_sum fun k _ ↦
      line_var_bucket_bound (Finset.card_le_card Finset.sdiff_subset) hp₂_min hd₂_le hpair_I
        hsum_d₂).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hCov_cast : (Cov.card : ℝ) ≤
      (D₁ : ℝ) * (P₂.card : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) + (Cov_v.card : ℝ) := by
    exact_mod_cast hCov_split
  linarith [show (0 : ℝ) ≤ (D₁ : ℝ) * (D₂ : ℝ) by positivity]

/-! ### Finite Potential-Drop Iteration -/

private theorem cube_sum_le_sq_card_mul_sum_cube {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, g i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, g i ^ 3 := by
  set S₁ := ∑ i ∈ s, g i
  set S₂ := ∑ i ∈ s, g i ^ 2
  set S₃ := ∑ i ∈ s, g i ^ 3
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg hg
  have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hg i hi) 3
  by_cases h0 : S₁ = 0
  · rw [h0, zero_pow (by decide : 3 ≠ 0)]; positivity
  have hS₁_pos : 0 < S₁ := lt_of_le_of_ne hS₁_nn (Ne.symm h0)
  have hcs1 : S₁ ^ 2 ≤ (s.card : ℝ) * S₂ := sq_sum_le_card_mul_sum_sq
  have hcs2 : S₂ ^ 2 ≤ S₁ * S₃ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (g i))
      (fun i ↦ g i * Real.sqrt (g i))
    have hL : ∑ i ∈ s, Real.sqrt (g i) * (g i * Real.sqrt (g i)) = S₂ :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [show Real.sqrt (g i) * (g i * Real.sqrt (g i)) =
          g i * (Real.sqrt (g i) * Real.sqrt (g i)) by ring, Real.mul_self_sqrt (hg i hi), pow_two]
    have hR1 : ∑ i ∈ s, Real.sqrt (g i) ^ 2 = S₁ :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hg i hi)
    have hR2 : ∑ i ∈ s, (g i * Real.sqrt (g i)) ^ 2 = S₃ :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [mul_pow, Real.sq_sqrt (hg i hi)]; ring
    rw [hL, hR1, hR2] at h; exact h
  have h4 : S₁ ^ 4 ≤ S₁ * ((s.card : ℝ) ^ 2 * S₃) := by
    calc S₁ ^ 4 = (S₁ ^ 2) ^ 2 := by ring
      _ ≤ ((s.card : ℝ) * S₂) ^ 2 := pow_le_pow_left₀ (sq_nonneg S₁) hcs1 2
      _ = (s.card : ℝ) ^ 2 * S₂ ^ 2 := by ring
      _ ≤ (s.card : ℝ) ^ 2 * (S₁ * S₃) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = S₁ * ((s.card : ℝ) ^ 2 * S₃) := by ring
  rw [show S₁ ^ 4 = S₁ * S₁ ^ 3 by ring] at h4
  exact le_of_mul_le_mul_left h4 hS₁_pos

/-- Finite Potential-Drop Iteration: starting from `P₁ × P₂ × P₃` covered by `B` under `f`,
assuming every non-collinear triple in `B` is divisible by at most `s₃` primes in `P₃` and every
primitive line covers at most `C_line` pairs in `P₁ × P₂`, after at most `T_max` steps (whenever
`(|B| * D₃) * lam ^ T_max < 1` and cumulative line-deletion loss is below `|P₁| * |P₂| * |P₃|`),
the iteration halts with `(U*, G*, T*, Δ*)` satisfying uniform degree `< 2 * Δ*` and
`(Δ* : ℝ) ^ 3 ≤ s₃ * lam ^ (-3 : ℝ) * (P₃.card : ℝ) ^ 2`. -/
theorem potential_drop_iteration
    {B : Finset (ℕ × ℕ)} {P₁ P₂ P₃ : Finset ℕ} {f : ℕ × ℕ → ℤ}
    {D₃ s₃ C_line T_max : ℕ} {lam : ℝ}
    (hlam₀ : 0 < lam)
    (hcap₃ : ∀ u ∈ B, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₃)
    (htriple : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, det2 u v w ≠ 0 →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u ∧ (p : ℤ) ∣ f v ∧ (p : ℤ) ∣ f w).card ≤ s₃)
    (hline : ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B.filter (onLine ℓ), (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).card ≤ C_line)
    (hcov₀ : ∀ t ∈ P₁ ×ˢ (P₂ ×ˢ P₃),
      ∃ u ∈ B, (t.1 : ℤ) ∣ f u ∧ (t.2.1 : ℤ) ∣ f u ∧ (t.2.2 : ℤ) ∣ f u)
    (hhalt : ((B.card * D₃ : ℕ) : ℝ) * lam ^ T_max < 1)
    (hsurv : P₃.card * C_line * T_max * (Nat.log 2 D₃ + 1) ^ T_max <
      P₁.card * P₂.card * P₃.card) :
    ∃ (U' : Finset (ℕ × ℕ)) (G' : Finset ((ℕ × ℕ) × ℕ)) (T' : Finset (ℕ × ℕ × ℕ)) (Δ : ℕ),
      U' ⊆ B ∧ G' ⊆ U' ×ˢ P₃ ∧ T' ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) ∧
      1 ≤ Δ ∧
      (∀ u ∈ U', (P₃.filter fun p₃ ↦ (u, p₃) ∈ G').card < 2 * Δ) ∧
      (∀ x ∈ T', ∃ u ∈ U', (x.1 : ℤ) ∣ f u ∧ (x.2.1 : ℤ) ∣ f u ∧ (u, x.2.2) ∈ G') ∧
      (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * lam ^ (-3 : ℝ) * (P₃.card : ℝ) ^ 2 ∧
      P₁.card * P₂.card * P₃.card ≤
        (Nat.log 2 D₃ + 1) ^ (T_max + 1) * T'.card +
          P₃.card * C_line * T_max * (Nat.log 2 D₃ + 1) ^ T_max := by
  classical
  set K_b := Nat.log 2 D₃ + 1
  have hKb_pos : 1 ≤ K_b := Nat.succ_pos _
  let Halted : Prop :=
    ∃ (U' : Finset (ℕ × ℕ)) (G' : Finset ((ℕ × ℕ) × ℕ)) (T' : Finset (ℕ × ℕ × ℕ)) (Δ : ℕ),
      U' ⊆ B ∧ G' ⊆ U' ×ˢ P₃ ∧ T' ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) ∧ 1 ≤ Δ ∧
      (∀ u ∈ U', (P₃.filter fun p₃ ↦ (u, p₃) ∈ G').card < 2 * Δ) ∧
      (∀ x ∈ T', ∃ u ∈ U', (x.1 : ℤ) ∣ f u ∧ (x.2.1 : ℤ) ∣ f u ∧ (u, x.2.2) ∈ G') ∧
      (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * lam ^ (-3 : ℝ) * (P₃.card : ℝ) ^ 2 ∧
      P₁.card * P₂.card * P₃.card ≤
        K_b ^ (T_max + 1) * T'.card + P₃.card * C_line * T_max * K_b ^ T_max
  let State : ℕ → Prop := fun t ↦
    ∃ (U : Finset (ℕ × ℕ)) (G : Finset ((ℕ × ℕ) × ℕ)) (T : Finset (ℕ × ℕ × ℕ)),
      U ⊆ B ∧ G ⊆ U ×ˢ P₃ ∧ (∀ e ∈ G, (e.2 : ℤ) ∣ f e.1) ∧ T ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) ∧
      (∀ x ∈ T, ∃ u ∈ U, (x.1 : ℤ) ∣ f u ∧ (x.2.1 : ℤ) ∣ f u ∧ (u, x.2.2) ∈ G) ∧
      (G.card : ℝ) ≤ ((B.card * D₃ : ℕ) : ℝ) * lam ^ t ∧
      P₁.card * P₂.card * P₃.card ≤ K_b ^ t * T.card + P₃.card * C_line * t * K_b ^ t
  have hState0 : State 0 := by
    refine ⟨B, (B ×ˢ P₃).filter fun e ↦ (e.2 : ℤ) ∣ f e.1, P₁ ×ˢ (P₂ ×ˢ P₃),
      Finset.Subset.refl _, Finset.filter_subset _ _, fun e he ↦ (Finset.mem_filter.mp he).2,
      Finset.Subset.refl _, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, huB, h1, h2, h3⟩ := hcov₀ x hx
      have hp3 : x.2.2 ∈ P₃ := (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2
      exact ⟨u, huB, h1, h2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huB, hp3⟩, h3⟩⟩
    · rw [pow_zero, mul_one]
      have hG0 : ((B ×ˢ P₃).filter fun e ↦ (e.2 : ℤ) ∣ f e.1).card ≤ B.card * D₃ := by
        rw [Finset.card_filter, Finset.sum_product]
        calc ∑ u ∈ B, ∑ p ∈ P₃, (if (p : ℤ) ∣ f u then 1 else 0)
            = ∑ u ∈ B, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card :=
                Finset.sum_congr rfl fun u _ ↦ (Finset.card_filter _ _).symm
          _ ≤ ∑ _u ∈ B, D₃ := Finset.sum_le_sum hcap₃
          _ = B.card * D₃ := by rw [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hG0
    · simp only [pow_zero, one_mul, mul_zero, zero_mul, add_zero, Finset.card_product]
      linarith [mul_assoc P₁.card P₂.card P₃.card]
  have hStep : ∀ t < T_max, State t → Halted ∨ State (t + 1) := by
    intro t ht ⟨U, G, T, hUB, hGsub, hGdvd, hTsub, hTwit, hGpot, hTlb⟩
    have hT_pos : 0 < T.card := by
      have hmono : P₃.card * C_line * t * K_b ^ t ≤ P₃.card * C_line * T_max * K_b ^ T_max :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (Nat.pow_le_pow_right hKb_pos ht.le)
      exact Nat.pos_of_mul_pos_left (by omega : 0 < K_b ^ t * T.card)
    let wit : ℕ × ℕ × ℕ → ℕ × ℕ := fun x ↦
      if hx : x ∈ T then Classical.choose (hTwit x hx) else (0, 0)
    have hwit : ∀ x ∈ T, wit x ∈ U ∧ (x.1 : ℤ) ∣ f (wit x) ∧ (x.2.1 : ℤ) ∣ f (wit x) ∧
        (wit x, x.2.2) ∈ G := fun x hx ↦ by
      dsimp only [wit]; split_ifs; exact Classical.choose_spec (hTwit x hx)
    let degG : ℕ × ℕ → ℕ := fun u ↦ (P₃.filter fun p₃ ↦ (u, p₃) ∈ G).card
    have hdeg_le : ∀ u ∈ U, degG u ≤ D₃ := fun u hu ↦
      (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, hGdvd _ (Finset.mem_filter.mp hp).2⟩).trans
        (hcap₃ u (hUB hu))
    let buck : ℕ → Finset (ℕ × ℕ × ℕ) := fun k ↦
      T.filter fun x ↦ 2 ^ k ≤ degG (wit x) ∧ degG (wit x) < 2 ^ (k + 1)
    have hT_cov : T ⊆ (Finset.range K_b).biUnion buck := fun x hx ↦ by
      have hwx := hwit x hx
      have hp3 : x.2.2 ∈ P₃ := (Finset.mem_product.mp (hGsub hwx.2.2.2)).2
      have hd_pos : 0 < degG (wit x) :=
        Finset.card_pos.mpr ⟨x.2.2, Finset.mem_filter.mpr ⟨hp3, hwx.2.2.2⟩⟩
      set k := Nat.log 2 (degG (wit x))
      exact Finset.mem_biUnion.mpr ⟨k,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hdeg_le (wit x) hwx.1))),
        Finset.mem_filter.mpr ⟨hx, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (degG (wit x))⟩⟩
    obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image (Finset.range K_b)
      (fun j ↦ (buck j).card) ⟨0, Finset.mem_range.mpr (by omega)⟩
    set Δ := 2 ^ k; set U' := U.filter fun u ↦ Δ ≤ degG u ∧ degG u < 2 * Δ; set T' := buck k
    have hT'_ge : T.card ≤ K_b * T'.card := by
      calc T.card ≤ ((Finset.range K_b).biUnion buck).card := Finset.card_le_card hT_cov
        _ ≤ ∑ j ∈ Finset.range K_b, (buck j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range K_b, T'.card := Finset.sum_le_sum fun j hj ↦ hk_max j hj
        _ = K_b * T'.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hT'_wit : ∀ x ∈ T', wit x ∈ U' := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxT, hlo, hhi⟩
      rw [pow_succ'] at hhi
      exact Finset.mem_filter.mpr ⟨(hwit x hxT).1, hlo, hhi⟩
    have hU'_pos : 0 < U'.card := by
      have hT'_pos : 0 < T'.card := by
        by_contra h0; have : T'.card = 0 := by omega
        rw [this, mul_zero] at hT'_ge; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hT'_pos
      exact Finset.card_pos.mpr ⟨wit x, hT'_wit x hx⟩
    set G' := G.filter fun e ↦ e.1 ∈ U'
    have hG'_sub : G' ⊆ U' ×ˢ P₃ := fun e he ↦
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2,
        (Finset.mem_product.mp (hGsub (Finset.mem_filter.mp he).1)).2⟩
    have hdeg_eq : ∀ u ∈ U', (P₃.filter fun p₃ ↦ (u, p₃) ∈ G').card = degG u := fun u hu ↦ by
      congr 1; ext p₃; simp only [G', Finset.mem_filter, hu, and_true]
    have hG'_card_ge : Δ * U'.card ≤ G'.card := by
      have hG'_eq : G'.card = ∑ u ∈ U', (P₃.filter fun p₃ ↦ (u, p₃) ∈ G').card := by
        have hsub' : G' = (U' ×ˢ P₃).filter fun e ↦ e ∈ G' := by
          ext e; simp only [Finset.mem_filter, iff_and_self]; exact fun h ↦ hG'_sub h
        conv_lhs => rw [hsub', Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.card_filter _ _).symm
      rw [hG'_eq]
      calc Δ * U'.card = ∑ _u ∈ U', Δ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ U', (P₃.filter fun p₃ ↦ (u, p₃) ∈ G').card := Finset.sum_le_sum fun u hu ↦ by
              rw [hdeg_eq u hu]; exact (Finset.mem_filter.mp hu).2.1
    let N : ℕ → Finset (ℕ × ℕ) := fun p₃ ↦ U'.filter fun u ↦ (u, p₃) ∈ G'
    let ℓ : ℕ → (ℤ × ℤ) × ℤ := fun p₃ ↦
      Classical.choose (ordered_noncollinear_triples_ge_cube (N p₃))
    have hℓ_spec : ∀ p₃, IsPrimDir (ℓ p₃).1 ∧
        (N p₃ \ (N p₃).filter (onLine (ℓ p₃))).card ^ 3 ≤
          ((N p₃ ×ˢ (N p₃ ×ˢ N p₃)).filter fun q ↦ det2 q.1 q.2.1 q.2.2 ≠ 0).card := fun p₃ ↦
      Classical.choose_spec (ordered_noncollinear_triples_ge_cube (N p₃))
    let R : ℕ → Finset (ℕ × ℕ) := fun p₃ ↦ N p₃ \ (N p₃).filter (onLine (ℓ p₃))
    by_cases hbranch : lam * (G'.card : ℝ) ≤ ∑ p₃ ∈ P₃, ((R p₃).card : ℝ)
    · left
      refine ⟨U', G', T', Δ, (Finset.filter_subset _ U).trans hUB, hG'_sub,
        (Finset.filter_subset _ T).trans hTsub, Nat.one_le_pow k 2 (by decide),
        fun u hu ↦ (hdeg_eq u hu).symm ▸ (Finset.mem_filter.mp hu).2.2,
        fun x hx ↦ ⟨wit x, hT'_wit x hx, (hwit x (Finset.mem_filter.mp hx).1).2.1,
          (hwit x (Finset.mem_filter.mp hx).1).2.2.1,
          Finset.mem_filter.mpr ⟨(hwit x (Finset.mem_filter.mp hx).1).2.2.2, hT'_wit x hx⟩⟩,
        ?_, ?_⟩
      · have hsum_cube_nat : ∑ p₃ ∈ P₃, (R p₃).card ^ 3 ≤ s₃ * U'.card ^ 3 := by
          set TriU := (U' ×ˢ (U' ×ˢ U')).filter fun q ↦ det2 q.1 q.2.1 q.2.2 ≠ 0
          calc ∑ p₃ ∈ P₃, (R p₃).card ^ 3
              ≤ ∑ p₃ ∈ P₃, ((N p₃ ×ˢ (N p₃ ×ˢ N p₃)).filter fun q ↦
                  det2 q.1 q.2.1 q.2.2 ≠ 0).card := Finset.sum_le_sum fun p₃ _ ↦ (hℓ_spec p₃).2
            _ = ∑ p₃ ∈ P₃, ∑ q ∈ TriU,
                  if (q.1, p₃) ∈ G' ∧ (q.2.1, p₃) ∈ G' ∧ (q.2.2, p₃) ∈ G' then 1 else 0 := by
                  refine Finset.sum_congr rfl fun p₃ _ ↦ ?_
                  rw [← Finset.card_filter]; congr 1; ext q
                  simp only [TriU, N, Finset.mem_filter, Finset.mem_product]; tauto
            _ = ∑ q ∈ TriU, (P₃.filter fun p₃ ↦
                  (q.1, p₃) ∈ G' ∧ (q.2.1, p₃) ∈ G' ∧ (q.2.2, p₃) ∈ G').card := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun q _ ↦ (Finset.card_filter _ _).symm
            _ ≤ ∑ _q ∈ TriU, s₃ := Finset.sum_le_sum fun q hq ↦ by
                  rcases Finset.mem_filter.mp hq with ⟨hqU, hdet⟩
                  rcases Finset.mem_product.mp hqU with ⟨hq1, hq23⟩
                  rcases Finset.mem_product.mp hq23 with ⟨hq2, hq3⟩
                  have hsub : (P₃.filter fun p₃ ↦
                      (q.1, p₃) ∈ G' ∧ (q.2.1, p₃) ∈ G' ∧ (q.2.2, p₃) ∈ G') ⊆
                      P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f q.1 ∧ (p : ℤ) ∣ f q.2.1 ∧
                        (p : ℤ) ∣ f q.2.2 := fun p hp ↦ by
                    rcases Finset.mem_filter.mp hp with ⟨hpP, h1, h2, h3⟩
                    exact Finset.mem_filter.mpr ⟨hpP, hGdvd _ (Finset.mem_filter.mp h1).1,
                      hGdvd _ (Finset.mem_filter.mp h2).1, hGdvd _ (Finset.mem_filter.mp h3).1⟩
                  exact (Finset.card_le_card hsub).trans (htriple q.1
                    (hUB (Finset.mem_filter.mp hq1).1) q.2.1 (hUB (Finset.mem_filter.mp hq2).1)
                    q.2.2 (hUB (Finset.mem_filter.mp hq3).1) hdet)
            _ = TriU.card * s₃ := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (U' ×ˢ (U' ×ˢ U')).card * s₃ :=
                  Nat.mul_le_mul_right s₃ (Finset.card_le_card (Finset.filter_subset _ _))
            _ = s₃ * U'.card ^ 3 := by simp only [Finset.card_product]; ring
        have hsum_cube : ∑ p₃ ∈ P₃, ((R p₃).card : ℝ) ^ 3 ≤ (s₃ : ℝ) * (U'.card : ℝ) ^ 3 := by
          exact_mod_cast hsum_cube_nat
        have hΔU_le : lam * (Δ : ℝ) * (U'.card : ℝ) ≤ ∑ p₃ ∈ P₃, ((R p₃).card : ℝ) := by
          have hG'_real : (Δ : ℝ) * (U'.card : ℝ) ≤ (G'.card : ℝ) := by exact_mod_cast hG'_card_ge
          linarith [mul_le_mul_of_nonneg_left hG'_real hlam₀.le]
        have hpow3 : (lam * (Δ : ℝ) * (U'.card : ℝ)) ^ 3 ≤
            (P₃.card : ℝ) ^ 2 * ((s₃ : ℝ) * (U'.card : ℝ) ^ 3) := by
          calc (lam * (Δ : ℝ) * (U'.card : ℝ)) ^ 3
              ≤ (∑ p₃ ∈ P₃, ((R p₃).card : ℝ)) ^ 3 :=
                  pow_le_pow_left₀ (by positivity) hΔU_le 3
            _ ≤ (P₃.card : ℝ) ^ 2 * ∑ p₃ ∈ P₃, ((R p₃).card : ℝ) ^ 3 :=
                  cube_sum_le_sq_card_mul_sum_cube P₃ (fun p₃ ↦ ((R p₃).card : ℝ))
                    (fun _ _ ↦ Nat.cast_nonneg _)
            _ ≤ (P₃.card : ℝ) ^ 2 * ((s₃ : ℝ) * (U'.card : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_left hsum_cube (sq_nonneg _)
        have hU3_pos : (0 : ℝ) < (U'.card : ℝ) ^ 3 := by positivity
        have hEqL : (lam * (Δ : ℝ) * (U'.card : ℝ)) ^ 3 =
            (U'.card : ℝ) ^ 3 * (lam ^ 3 * (Δ : ℝ) ^ 3) := by ring
        have hEqR : (P₃.card : ℝ) ^ 2 * ((s₃ : ℝ) * (U'.card : ℝ) ^ 3) =
            (U'.card : ℝ) ^ 3 * ((s₃ : ℝ) * (P₃.card : ℝ) ^ 2) := by ring
        have hlam3 : lam ^ 3 * (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * (P₃.card : ℝ) ^ 2 :=
          le_of_mul_le_mul_left (by linarith) hU3_pos
        have hneg3 : lam ^ (-3 : ℝ) = (lam ^ 3)⁻¹ := by
          rw [Real.rpow_neg hlam₀.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hneg3, show (s₃ : ℝ) * (lam ^ 3)⁻¹ * (P₃.card : ℝ) ^ 2 =
          ((s₃ : ℝ) * (P₃.card : ℝ) ^ 2) / lam ^ 3 by ring]
        exact (le_div_iff₀ (pow_pos hlam₀ 3)).mpr (by linarith)
      · have hp1 : K_b ^ (t + 1) ≤ K_b ^ (T_max + 1) := Nat.pow_le_pow_right hKb_pos (by omega)
        have hp2 : P₃.card * C_line * t * K_b ^ t ≤ P₃.card * C_line * T_max * K_b ^ T_max :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (Nat.pow_le_pow_right hKb_pos ht.le)
        calc P₁.card * P₂.card * P₃.card
            ≤ K_b ^ t * T.card + P₃.card * C_line * t * K_b ^ t := hTlb
          _ ≤ K_b ^ t * (K_b * T'.card) + P₃.card * C_line * T_max * K_b ^ T_max :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hT'_ge) hp2
          _ = K_b ^ (t + 1) * T'.card + P₃.card * C_line * T_max * K_b ^ T_max := by
              rw [pow_succ]; ring
          _ ≤ K_b ^ (T_max + 1) * T'.card + P₃.card * C_line * T_max * K_b ^ T_max :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hp1) _
    · right
      set G_next := G'.filter fun e ↦ e.1 ∈ R e.2
      set T_next := T'.filter fun x ↦ wit x ∈ R x.2.2
      refine ⟨U', G_next, T_next, (Finset.filter_subset _ U).trans hUB,
        (Finset.filter_subset _ G').trans hG'_sub,
        fun e he ↦ hGdvd e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
        (Finset.filter_subset _ T').trans ((Finset.filter_subset _ T).trans hTsub),
        fun x hx ↦ ?_, ?_, ?_⟩
      · have hxT' := (Finset.mem_filter.mp hx).1
        have hxT := (Finset.mem_filter.mp hxT').1
        exact ⟨wit x, hT'_wit x hxT', (hwit x hxT).2.1, (hwit x hxT).2.2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hwit x hxT).2.2.2, hT'_wit x hxT'⟩,
            (Finset.mem_filter.mp hx).2⟩⟩
      · have hGn_eq : G_next.card = ∑ p₃ ∈ P₃, (R p₃).card := by
          have hsub' : G_next = (P₃.biUnion fun p₃ ↦ (R p₃).image fun u ↦ (u, p₃)) := by
            ext ⟨u, p₃⟩
            simp only [G_next, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
            constructor
            · intro ⟨heG', huR⟩
              exact ⟨p₃, (Finset.mem_product.mp (hG'_sub heG')).2, u, huR, rfl⟩
            · rintro ⟨p₃', _, u', huR, heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp huR).1).2, huR⟩
          rw [hsub', Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun p₃ _ ↦
              Finset.card_image_of_injective _ fun u₁ u₂ h ↦ congrArg Prod.fst h
          · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro e h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
            exact hne (congrArg Prod.snd h).symm
        have hGn_lt : (G_next.card : ℝ) < lam * (G'.card : ℝ) := by
          rw [hGn_eq, Nat.cast_sum]; linarith
        have hG'_le : (G'.card : ℝ) ≤ (G.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ G)
        calc (G_next.card : ℝ) ≤ lam * (G'.card : ℝ) := hGn_lt.le
          _ ≤ lam * (G.card : ℝ) := mul_le_mul_of_nonneg_left hG'_le hlam₀.le
          _ ≤ lam * (((B.card * D₃ : ℕ) : ℝ) * lam ^ t) :=
              mul_le_mul_of_nonneg_left hGpot hlam₀.le
          _ = ((B.card * D₃ : ℕ) : ℝ) * lam ^ (t + 1) := by rw [pow_succ]; ring
      · set T_lost := T' \ T_next
        have hlost_le : T_lost.card ≤ P₃.card * C_line := by
          have hsub' : T_lost ⊆ P₃.biUnion fun p₃ ↦
              (((P₁ ×ˢ P₂).filter fun pq ↦
                  ∃ u ∈ B.filter (onLine (ℓ p₃)), (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).image
                fun pq ↦ (pq.1, (pq.2, p₃))) := fun x hx ↦ by
            rcases Finset.mem_sdiff.mp hx with ⟨hxT', hnot⟩
            have hxT := (Finset.mem_filter.mp hxT').1
            rcases Finset.mem_product.mp (hTsub hxT) with ⟨hp1, hp23⟩
            rcases Finset.mem_product.mp hp23 with ⟨hp2, hp3⟩
            have hwx := hwit x hxT
            have huN : wit x ∈ N x.2.2 := Finset.mem_filter.mpr
              ⟨hT'_wit x hxT', Finset.mem_filter.mpr ⟨hwx.2.2.2, hT'_wit x hxT'⟩⟩
            have hu_onLine : onLine (ℓ x.2.2) (wit x) := by
              by_contra hno
              exact hnot (Finset.mem_filter.mpr ⟨hxT',
                Finset.mem_sdiff.mpr ⟨huN, fun h ↦ hno (Finset.mem_filter.mp h).2⟩⟩)
            exact Finset.mem_biUnion.mpr ⟨x.2.2, hp3, Finset.mem_image.mpr
              ⟨(x.1, x.2.1), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, wit x,
                  Finset.mem_filter.mpr ⟨hUB hwx.1, hu_onLine⟩, hwx.2.1, hwx.2.2.1⟩, rfl⟩⟩
          calc T_lost.card
              ≤ (P₃.biUnion fun p₃ ↦ (((P₁ ×ˢ P₂).filter fun pq ↦
                  ∃ u ∈ B.filter (onLine (ℓ p₃)), (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).image
                fun pq ↦ (pq.1, (pq.2, p₃)))).card := Finset.card_le_card hsub'
            _ ≤ ∑ p₃ ∈ P₃, (((P₁ ×ˢ P₂).filter fun pq ↦
                  ∃ u ∈ B.filter (onLine (ℓ p₃)), (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).image
                fun pq ↦ (pq.1, (pq.2, p₃))).card := Finset.card_biUnion_le
            _ ≤ ∑ _p₃ ∈ P₃, C_line := Finset.sum_le_sum fun p₃ _ ↦
                  Finset.card_image_le.trans (hline (ℓ p₃) (hℓ_spec p₃).1)
            _ = P₃.card * C_line := by rw [Finset.sum_const, smul_eq_mul]
        have hT'_split : T'.card ≤ T_next.card + P₃.card * C_line := by
          have hcard_eq : (T' \ T_next).card + T_next.card = T'.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T')
          change T_lost.card + T_next.card = T'.card at hcard_eq; omega
        have hK_mono : K_b ^ t ≤ K_b ^ (t + 1) := Nat.pow_le_pow_right hKb_pos (Nat.le_succ t)
        calc P₁.card * P₂.card * P₃.card
            ≤ K_b ^ t * T.card + P₃.card * C_line * t * K_b ^ t := hTlb
          _ ≤ K_b ^ t * (K_b * T'.card) + P₃.card * C_line * t * K_b ^ (t + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hT'_ge) (Nat.mul_le_mul_left _ hK_mono)
          _ = K_b ^ (t + 1) * T'.card + P₃.card * C_line * t * K_b ^ (t + 1) := by
              rw [pow_succ]; ring
          _ ≤ K_b ^ (t + 1) * (T_next.card + P₃.card * C_line) +
                P₃.card * C_line * t * K_b ^ (t + 1) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hT'_split) _
          _ = K_b ^ (t + 1) * T_next.card + P₃.card * C_line * (t + 1) * K_b ^ (t + 1) := by ring
  have hInd : ∀ t ≤ T_max, Halted ∨ State t := by
    intro t ht
    induction t with
    | zero => exact Or.inr hState0
    | succ m ih =>
      rcases ih (by omega) with hH | hSm
      · exact Or.inl hH
      · exact hStep m (by omega) hSm
  rcases hInd T_max le_rfl with hH | ⟨U, G, T, _, _, _, _, hTwit, hGpot, hTlb⟩
  · exact hH
  · exfalso
    have hT_pos : 0 < T.card := Nat.pos_of_mul_pos_left (by omega : 0 < K_b ^ T_max * T.card)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hT_pos
    obtain ⟨u, _, _, _, huG⟩ := hTwit x hx
    have hG_ge1 : (1 : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨(u, x.2.2), huG⟩
    linarith

end Papers.rank2_umans_wang_refutation

end
