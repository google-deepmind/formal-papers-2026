module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic

import Papers.rank2_umans_wang_refutation.SharpFiniteLatticePacking
import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightened Line Capacity, Composite Primitive-Direction Packing, and 3-Band Reverse KST

This internal helper module provides the incidence-geometry and Kovari-Sos-Turan machinery used
across Branches B2, B4, and B6 of the 4-band nested rank-3 super-Chebyshev refutation:

* `Papers.rank2_umans_wang_refutation.line_pair_capacity_bound_nonzero`: tightened 1D line
  pair-capacity bound for nonzero signed affine forms `f(u) = c + a₁ * u.1 + a₂ * u.2`, replacing
  the naive `D₁ * |P₂| + |P₁| * D₂` constant-prime term with the sharp `2 * max L₁ L₂ * D₁ * D₂`.
* `Papers.rank2_umans_wang_refutation.primDir_composite_card_le` and
  `primDirsInBox_composite_card_le`: composite-modulus primitive-direction packing bounds
  `≤ 2 + 8 * (A * B_y) / m` and `≤ 4 + 8 * (A * B_y) / m` for every `m ≥ 1` coprime to `a₁`.
* `Papers.rank2_umans_wang_refutation.reverse_kst_pow_bound`: exact polynomial reverse KST bound
  `|D| * W ^ (s + 1) ≤ (s + 1) ^ (s + 1) * |P| ^ (s + 1)` whenever `s + 1 ≤ W`.
* `Papers.rank2_umans_wang_refutation.dyadic_direction_bucket_3`: 3-weight dyadic bucketing over
  finite direction sets `D' ⊆ ℤ × ℤ`.
* `Papers.rank2_umans_wang_refutation.twoBand_reverseKST_bound`,
  `dual_2d_projection_incidence_bound`, and `dual_2d_projection_box_bound`: 2-band and 3-band
  reverse-KST incidence bounds closing Branches B4 and B6.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 1. Tightened 1D Line Pair-Capacity Bound for Nonzero Signed Affine Forms -/

private theorem line_var_bucket_bound_nz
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
                have := (Finset.mem_filter.mp hu).2.2; rw [pow_succ'] at this; exact this.le
              exact Nat.mul_le_mul h1 (hd₂_le u (Finset.mem_filter.mp hu).1)
        _ = Wk.card * ((2 * δ₁) * D₂) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * (Wk.card * δ₁) * D₂ := by ring
        _ ≤ 2 * (2 * P₁_v.card) * D₂ :=
              Nat.mul_le_mul_right D₂ (Nat.mul_le_mul_left 2 hsmall)
        _ = 4 * P₁_v.card * D₂ := by ring
        _ ≤ 4 * P₁c * D₂ := Nat.mul_le_mul_right D₂ (Nat.mul_le_mul_left 4 hP₁v)
    have hreal : ((∑ u ∈ Wk, d₁ u * d₂ u : ℕ) : ℝ) ≤ 4 * (P₁c : ℝ) * (D₂ : ℝ) := by
      exact_mod_cast hnat
    linarith
  · by_cases hW0 : Wk.card = 0
    · rw [Finset.card_eq_zero.mp hW0, Finset.sum_empty, Nat.cast_zero]; linarith
    · have hWpos : 0 < Wk.card ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hW0)
      have hδ_sq : δ₁ ^ 2 ≤ 2 * r₁ * P₁c := by
        have h1 : Wk.card ^ 2 * δ₁ ^ 2 ≤ Wk.card ^ 2 * (2 * r₁ * P₁_v.card) := by
          rw [← mul_pow]; exact hbig.trans_eq (by ring)
        exact (Nat.le_of_mul_le_mul_left h1 hWpos).trans (Nat.mul_le_mul_left _ hP₁v)
      have hδ_real : (δ₁ : ℝ) ≤ Real.sqrt (2 * (r₁ : ℝ) * (P₁c : ℝ)) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg δ₁)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hδ_sq)
      have hsum_nat : ∑ u ∈ Wk, d₁ u * d₂ u ≤ (2 * δ₁) * ∑ u ∈ I, d₂ u := by
        calc ∑ u ∈ Wk, d₁ u * d₂ u
            ≤ ∑ u ∈ Wk, (2 * δ₁) * d₂ u := Finset.sum_le_sum fun u hu ↦ by
                have h1 : d₁ u ≤ 2 * δ₁ := by
                  have := (Finset.mem_filter.mp hu).2.2; rw [pow_succ'] at this; exact this.le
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

/-- Tightened 1D line pair-capacity bound for nonzero signed affine forms
`f(u) = c + a₁ * u.1 + a₂ * u.2` on `[0, L₁) × [0, L₂)`. By restricting constant-prime pairs to
primes actually hitting `I = B ∩ ℓ`, the constant-prime contribution sharpens from
`D₁ * |P₂| + |P₁| * D₂` to `2 * max L₁ L₂ * D₁ * D₂`. -/
theorem line_pair_capacity_bound_nonzero
    {L₁ L₂ H D₁ D₂ p₂_min r₁ : ℕ} {c a₁ a₂ : ℤ} {P₁ P₂ : Finset ℕ}
    {ℓ : (ℤ × ℤ) × ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hp₂_min : 1 ≤ p₂_min)
    (hprim : IsPrimDir ℓ.1)
    (hP₁_prime : ∀ p ∈ P₁, Nat.Prime p) (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p)
    (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hB_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ∧
        (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hr₁ : ∀ t : ℕ, 0 < t → t < max L₁ L₂ → (P₁.filter fun p ↦ p ∣ t).card ≤ r₁) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
    (((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B.filter (onLine ℓ), (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).card : ℝ) ≤
      (D₁ : ℝ) * (D₂ : ℝ) +
        2 * ((max L₁ L₂ : ℕ) : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) +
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
    rw [heq]; exact hcap₁ (f u).natAbs hv.1 (hv.2.trans (by omega))
  have hcap₂_u : ∀ u ∈ B, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₂ := fun u hu ↦ by
    have hv := hB_val u hu
    have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = P₂.filter fun p ↦ p ∣ (f u).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₂ (f u).natAbs hv.1 (hv.2.trans (by omega))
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
  have htail_nn : (0 : ℝ) ≤ 2 * (M_max : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) +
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
  have hb'_le2H : b'.natAbs ≤ 2 * H := by
    have h1 := (hB_val u_step hu_step_B).2; have h2 := (hB_val u_min hu_min_B).2
    have htri := Int.natAbs_sub_le (f u_step) (f u_min)
    rw [← hb'_eq] at htri; dsimp only [f] at htri; omega
  have hkmax_lt : k_max < M_max := by
    rcases hprim.2 with h1 | ⟨_, h2⟩
    · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]) (le_max_left _ _)
    · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]) (le_max_right _ _)
  have hI_le_M : I.card ≤ M_max := by omega
  set P₁_c := P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b'
  set P₂_c := P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ b'
  set P₁_v := P₁ \ P₁_c; set P₂_v := P₂ \ P₂_c
  have hP₁c_le : P₁_c.card ≤ D₁ := by
    have heq : P₁_c = P₁.filter fun p ↦ p ∣ b'.natAbs := by
      ext p; simp only [P₁_c, Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₁ b'.natAbs (Int.natAbs_pos.mpr hb0) hb'_le2H
  have hP₂c_le : P₂_c.card ≤ D₂ := by
    have heq : P₂_c = P₂.filter fun p ↦ p ∣ b'.natAbs := by
      ext p; simp only [P₂_c, Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₂ b'.natAbs (Int.natAbs_pos.mpr hb0) hb'_le2H
  set P₁_hit := I.biUnion fun u ↦ P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u
  set P₂_hit := I.biUnion fun u ↦ P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u
  have hP₁hit_le : P₁_hit.card ≤ M_max * D₁ := by
    calc P₁_hit.card ≤ ∑ u ∈ I, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ I, D₁ := Finset.sum_le_sum fun u hu ↦ hcap₁_u u (Finset.mem_filter.mp hu).1
      _ = I.card * D₁ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M_max * D₁ := Nat.mul_le_mul_right D₁ hI_le_M
  have hP₂hit_le : P₂_hit.card ≤ M_max * D₂ := by
    calc P₂_hit.card ≤ ∑ u ∈ I, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ I, D₂ := Finset.sum_le_sum fun u hu ↦ hcap₂_u u (Finset.mem_filter.mp hu).1
      _ = I.card * D₂ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M_max * D₂ := Nat.mul_le_mul_right D₂ hI_le_M
  set Cov_v := (P₁_v ×ˢ P₂_v).filter fun pq ↦ ∃ u ∈ I, (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u
  have hCov_split : Cov.card ≤ 2 * M_max * D₁ * D₂ + Cov_v.card := by
    have hsub : Cov ⊆ (P₁_c ×ˢ P₂_hit) ∪ (P₁_hit ×ˢ P₂_c) ∪ Cov_v := fun pq hpq ↦ by
      rcases Finset.mem_filter.mp hpq with ⟨hmem, u, huI, hu1, hu2⟩
      rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
      by_cases h1 : (pq.1 : ℤ) ∣ b'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩,
           Finset.mem_biUnion.mpr ⟨u, huI, Finset.mem_filter.mpr ⟨hp2, hu2⟩⟩⟩))
      · by_cases h2 : (pq.2 : ℤ) ∣ b'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_biUnion.mpr ⟨u, huI, Finset.mem_filter.mpr ⟨hp1, hu1⟩⟩,
             Finset.mem_filter.mpr ⟨hp2, h2⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hp1, fun hc ↦ h1 (Finset.mem_filter.mp hc).2⟩,
               Finset.mem_sdiff.mpr ⟨hp2, fun hc ↦ h2 (Finset.mem_filter.mp hc).2⟩⟩,
             u, huI, hu1, hu2⟩)
    calc Cov.card ≤ ((P₁_c ×ˢ P₂_hit) ∪ (P₁_hit ×ˢ P₂_c) ∪ Cov_v).card := Finset.card_le_card hsub
      _ ≤ (P₁_c ×ˢ P₂_hit).card + (P₁_hit ×ˢ P₂_c).card + Cov_v.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ = P₁_c.card * P₂_hit.card + P₁_hit.card * P₂_c.card + Cov_v.card := by
          simp only [Finset.card_product]
      _ ≤ D₁ * (M_max * D₂) + (M_max * D₁) * D₂ + Cov_v.card := by
          gcongr
      _ = 2 * M_max * D₁ * D₂ + Cov_v.card := by ring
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
          exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
            (Int.emod_eq_zero_of_dvd ((hp_primeZ.dvd_or_dvd hdiff).resolve_right hp_ndvd))
        have hk_eq : kOf u₁ = kOf u₂ := by
          have d1 := Nat.div_add_mod (kOf u₁) p; have d2 := Nat.div_add_mod (kOf u₂) p
          have hdiv : kOf u₁ / p = kOf u₂ / p := heq; rw [hdiv, hmod] at d1; omega
        exact hkOf_inj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hk_eq
      calc (I.filter fun u ↦ (p : ℤ) ∣ f u).card
          = ((I.filter fun u ↦ (p : ℤ) ∣ f u).image qMap).card :=
              (Finset.card_image_of_injOn hq_inj).symm
        _ ≤ (Finset.range (k_max / p + 1)).card := Finset.card_le_card hq_sub
        _ = k_max / p + 1 := Finset.card_range _
        _ ≤ M_max / p₂_min + 1 :=
              Nat.add_le_add_right ((Nat.div_le_div_right hkmax_lt.le).trans
                (Nat.div_le_div_left (hP₂_ge p hpP₂) hp₂_min)) 1
    have hsum_nat : ∑ u ∈ I, d₂ u ≤ P₂.card * (M_max / p₂_min + 1) := by
      calc ∑ u ∈ I, d₂ u = ∑ p ∈ P₂_v, (I.filter fun u ↦ (p : ℤ) ∣ f u).card := by
              simp only [d₂, Finset.card_filter]; exact Finset.sum_comm
        _ ≤ ∑ _p ∈ P₂_v, (M_max / p₂_min + 1) := Finset.sum_le_sum hdeg₂
        _ = P₂_v.card * (M_max / p₂_min + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ P₂.card * (M_max / p₂_min + 1) :=
              Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    have hdiv_le : ((M_max / p₂_min : ℕ) : ℝ) ≤ (M_max : ℝ) / (p₂_min : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self M_max p₂_min
    have h1 : ((∑ u ∈ I, d₂ u : ℕ) : ℝ) ≤ (P₂.card : ℝ) * (((M_max / p₂_min : ℕ) : ℝ) + 1) := by
      exact_mod_cast hsum_nat
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hpair_v : ∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ ≠ u₂ →
      (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₁ ∧ (p : ℤ) ∣ f u₂).card ≤ r₁ := by
    intro u₁ hu₁ u₂ hu₂ hne
    have hs1 := hkOf u₁ hu₁; have hs2 := hkOf u₂ hu₂
    have hk_ne : kOf u₁ ≠ kOf u₂ := fun h ↦ hne (hkOf_inj hu₁ hu₂ h)
    set t : ℕ := ((kOf u₁ : ℤ) - kOf u₂).natAbs
    have ht_pos : 0 < t := Int.natAbs_pos.mpr (by omega)
    have ht_lt : t < M_max := by dsimp only [t]; omega
    have hsub : (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₁ ∧ (p : ℤ) ∣ f u₂) ⊆
        P₁.filter fun p ↦ p ∣ t := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpv, h1, h2⟩
      have hpP₁ := (Finset.mem_sdiff.mp hpv).1
      have hnd : ¬ (p : ℤ) ∣ b' := fun h ↦
        (Finset.mem_sdiff.mp hpv).2 (Finset.mem_filter.mpr ⟨hpP₁, h⟩)
      have hdiff : (p : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂) * b' := by
        rw [show ((kOf u₁ : ℤ) - kOf u₂) * b' = f u₁ - f u₂ by
          dsimp only [f, b']; rw [hs1.2.1, hs1.2.2, hs2.2.1, hs2.2.2]; ring]
        exact dvd_sub h1 h2
      have hdvd_k :=
        ((Nat.prime_iff_prime_int.mp (hP₁_prime p hpP₁)).dvd_or_dvd hdiff).resolve_right hnd
      exact Finset.mem_filter.mpr ⟨hpP₁, Int.ofNat_dvd_left.mp hdvd_k⟩
    exact (Finset.card_le_card hsub).trans (hr₁ t ht_pos ht_lt)
  have hCov_v_le : Cov_v.card ≤ ∑ u ∈ I, d₁ u * d₂ u := by
    have hsub : Cov_v ⊆ I.biUnion fun u ↦
        (P₁_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ×ˢ
          (P₂_v.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) := by
      intro pq hpq
      rcases Finset.mem_filter.mp hpq with ⟨hmem, u, huI, h1, h2⟩
      rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
      exact Finset.mem_biUnion.mpr ⟨u, huI, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _))
  set K := Nat.log 2 D₁ + 1
  let W : ℕ → Finset (ℕ × ℕ) := fun k ↦ I.filter fun u ↦ 2 ^ k ≤ d₁ u ∧ d₁ u < 2 ^ (k + 1)
  have hsum_buck : ∑ u ∈ I, d₁ u * d₂ u ≤ ∑ k ∈ Finset.range K, ∑ u ∈ W k, d₁ u * d₂ u := by
    set I_pos := I.filter fun u ↦ 0 < d₁ u
    have hEq : ∑ u ∈ I, d₁ u * d₂ u = ∑ u ∈ I_pos, d₁ u * d₂ u := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun u ↦ 0 < d₁ u)]
      have hz : ∑ u ∈ I.filter (fun u ↦ ¬ 0 < d₁ u), d₁ u * d₂ u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have : d₁ u = 0 := by have := (Finset.mem_filter.mp hu).2; omega
          simp [this]
      rw [hz, add_zero]
    have hcov : I_pos ⊆ (Finset.range K).biUnion W := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huI, hd_pos⟩
      exact Finset.mem_biUnion.mpr ⟨Nat.log 2 (d₁ u),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (hd₁_le u huI))),
        Finset.mem_filter.mpr ⟨huI, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d₁ u)⟩⟩
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint W := fun a _ b _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u ha hb
      rcases (Finset.mem_filter.mp ha).2 with ⟨ha1, ha2⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨hb1, hb2⟩
      have hlog1 : Nat.log 2 (d₁ u) = a :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ha2))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ha1)
      have hlog2 : Nat.log 2 (d₁ u) = b :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hb2))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hb1)
      exact hne (hlog1.symm.trans hlog2)
    calc ∑ u ∈ I, d₁ u * d₂ u = ∑ u ∈ I_pos, d₁ u * d₂ u := hEq
      _ ≤ ∑ u ∈ (Finset.range K).biUnion W, d₁ u * d₂ u := Finset.sum_le_sum_of_subset hcov
      _ = ∑ k ∈ Finset.range K, ∑ u ∈ W k, d₁ u * d₂ u := Finset.sum_biUnion hdisj
  have hCov_v_real : (Cov_v.card : ℝ) ≤
      (K : ℝ) * (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
        2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
          ((P₂.card : ℝ) * (1 + (M_max : ℝ) / (p₂_min : ℝ)))) := by
    have h1 : (Cov_v.card : ℝ) ≤ ∑ k ∈ Finset.range K, ((∑ u ∈ W k, d₁ u * d₂ u : ℕ) : ℝ) := by
      exact_mod_cast hCov_v_le.trans hsum_buck
    refine h1.trans ((Finset.sum_le_sum fun k _ ↦
      line_var_bucket_bound_nz (Finset.card_le_card Finset.sdiff_subset) hp₂_min hd₂_le
        hpair_v hsum_d₂).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsplit_real : (Cov.card : ℝ) ≤
      2 * (M_max : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) + (Cov_v.card : ℝ) := by
    exact_mod_cast hCov_split
  linarith [show (0 : ℝ) ≤ (D₁ : ℝ) * (D₂ : ℝ) by positivity]

/-! ### 2. Composite-Modulus Primitive-Direction Packing Bounds -/

/-- Composite-modulus primitive-direction packing bound on `nonAxisPrimDirs A B_y`:
for any `m ≥ 1` coprime to `a₁.natAbs`, the number of non-axis canonical primitive direction
vectors `d ∈ nonAxisPrimDirs A B_y` satisfying `m ∣ a₁ * d.1 + a₂ * d.2` is at most
`2 + 8 * (A * B_y) / m`. -/
theorem primDir_composite_card_le {A B_y m : ℕ} {a₁ a₂ : ℤ}
    (hm : 1 ≤ m) (hcop : Nat.Coprime m a₁.natAbs) :
    ((nonAxisPrimDirs A B_y).filter fun d ↦ (m : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤
      2 + 8 * (A * B_y) / m := by
  classical
  set D := (nonAxisPrimDirs A B_y).filter fun d ↦ (m : ℤ) ∣ a₁ * d.1 + a₂ * d.2
  set Dpos := D.filter fun d ↦ 0 < d.2
  set Dneg := D.filter fun d ↦ d.2 < 0
  have hD_sub : D ⊆ Dpos ∪ Dneg := fun d hd ↦ by
    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    rcases Finset.mem_union.mp (Finset.mem_product.mp hmem).2 with hlo | hhi
    · have := (Finset.mem_Icc.mp hlo).2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, by omega⟩)
    · have := (Finset.mem_Icc.mp hhi).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, by omega⟩)
  have hpos_le : Dpos.card ≤ 1 + 4 * (A * B_y) / m := by
    by_cases h1 : Dpos.card ≤ 1
    · exact h1.trans (Nat.le_add_right 1 _)
    · set S := (Finset.range (A + 1) ×ˢ Finset.range (B_y + 1)).filter fun u ↦
        (m : ℤ) ∣ (0 : ℤ) + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
      let emb : ℤ × ℤ → ℕ × ℕ := fun d ↦ (d.1.toNat, d.2.toNat)
      have h0_S : (0, 0) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
         by simp⟩
      have hemb_S : ∀ d ∈ Dpos, emb d ∈ S ∧ 1 ≤ (emb d).1 ∧ (emb d).1 ≤ A ∧
          1 ≤ (emb d).2 ∧ (emb d).2 ≤ B_y ∧ ((emb d).1 : ℤ) = d.1 ∧ ((emb d).2 : ℤ) = d.2 := by
        intro d hd
        have hdD := (Finset.mem_filter.mp hd).1
        have hd2p : 0 < d.2 := (Finset.mem_filter.mp hd).2
        have hdvd : (m : ℤ) ∣ a₁ * d.1 + a₂ * d.2 := (Finset.mem_filter.mp hdD).2
        have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hdD).1).1
        rcases Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1 with ⟨h1l, h1u⟩
        have h2u : d.2 ≤ (B_y : ℤ) := by
          rcases Finset.mem_union.mp (Finset.mem_product.mp hmem).2 with hlo | hhi
          · have := (Finset.mem_Icc.mp hlo).2; omega
          · exact (Finset.mem_Icc.mp hhi).2
        have he1 : ((emb d).1 : ℤ) = d.1 := by dsimp only [emb]; omega
        have he2 : ((emb d).2 : ℤ) = d.2 := by dsimp only [emb]; omega
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by dsimp only [emb]; omega),
           Finset.mem_range.mpr (by dsimp only [emb]; omega)⟩, ?_⟩,
          by dsimp only [emb]; omega, by dsimp only [emb]; omega,
          by dsimp only [emb]; omega, by dsimp only [emb]; omega, he1, he2⟩
        rw [zero_add, he1, he2]; exact hdvd
      have hinj : Set.InjOn emb (Dpos : Set (ℤ × ℤ)) := fun d₁ hd₁ d₂ hd₂ h ↦ by
        have s1 := hemb_S d₁ hd₁; have s2 := hemb_S d₂ hd₂
        have c1 : (emb d₁).1 = (emb d₂).1 := congrArg Prod.fst h
        have c2 : (emb d₁).2 = (emb d₂).2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      have hcard_le : Dpos.card ≤ S.card :=
        (Finset.card_image_of_injOn hinj).symm.trans_le
          (Finset.card_le_card fun _ hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩; exact (hemb_S d hd).1)
      have hnc : IsNonCollinear S := by
        obtain ⟨d₁, hd₁, d₂, hd₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Dpos.card)
        have s1 := hemb_S d₁ hd₁; have s2 := hemb_S d₂ hd₂
        have hp1 : IsPrimDir d₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hd₁).1).1).2
        have hp2 : IsPrimDir d₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hd₂).1).1).2
        refine ⟨(0, 0), h0_S, emb d₁, s1.1, emb d₂, s2.1, ?_⟩
        have hdet : det2 (0, 0) (emb d₁) (emb d₂) = d₁.1 * d₂.2 - d₁.2 * d₂.1 := by
          unfold det2; simp only [Nat.cast_zero, sub_zero, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2,
            s2.2.2.2.2.2.1, s2.2.2.2.2.2.2]
        rw [hdet]; exact primDir_det_ne_zero hp1 hp2 hne
      have hpack := sharp_noncollinear_card_mul_coprime_le hcop hnc
      have hmul : Dpos.card * m ≤ 4 * (A * B_y) := by
        have h1' : ((A + 1) - 1) * ((B_y + 1) - 1) = A * B_y := by simp
        calc Dpos.card * m ≤ S.card * m := Nat.mul_le_mul_right m hcard_le
          _ ≤ 4 * ((A + 1) - 1) * ((B_y + 1) - 1) := hpack
          _ = 4 * (A * B_y) := by rw [mul_assoc, h1']
      exact ((Nat.le_div_iff_mul_le hm).mpr hmul).trans (Nat.le_add_left _ 1)
  have hneg_le : Dneg.card ≤ 1 + 4 * (A * B_y) / m := by
    by_cases h1 : Dneg.card ≤ 1
    · exact h1.trans (Nat.le_add_right 1 _)
    · set S := (Finset.range (A + 1) ×ˢ Finset.range (B_y + 1)).filter fun u ↦
        (m : ℤ) ∣ (0 : ℤ) + a₁ * (u.1 : ℤ) + (-a₂) * (u.2 : ℤ)
      let emb : ℤ × ℤ → ℕ × ℕ := fun d ↦ (d.1.toNat, (-d.2).toNat)
      have h0_S : (0, 0) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
         by simp⟩
      have hemb_S : ∀ d ∈ Dneg, emb d ∈ S ∧ 1 ≤ (emb d).1 ∧ (emb d).1 ≤ A ∧
          1 ≤ (emb d).2 ∧ (emb d).2 ≤ B_y ∧ ((emb d).1 : ℤ) = d.1 ∧ ((emb d).2 : ℤ) = -d.2 := by
        intro d hd
        have hdD := (Finset.mem_filter.mp hd).1
        have hd2n : d.2 < 0 := (Finset.mem_filter.mp hd).2
        have hdvd : (m : ℤ) ∣ a₁ * d.1 + a₂ * d.2 := (Finset.mem_filter.mp hdD).2
        have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hdD).1).1
        rcases Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1 with ⟨h1l, h1u⟩
        have h2l : -(B_y : ℤ) ≤ d.2 := by
          rcases Finset.mem_union.mp (Finset.mem_product.mp hmem).2 with hlo | hhi
          · exact (Finset.mem_Icc.mp hlo).1
          · have := (Finset.mem_Icc.mp hhi).1; omega
        have he1 : ((emb d).1 : ℤ) = d.1 := by dsimp only [emb]; omega
        have he2 : ((emb d).2 : ℤ) = -d.2 := by dsimp only [emb]; omega
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by dsimp only [emb]; omega),
           Finset.mem_range.mpr (by dsimp only [emb]; omega)⟩, ?_⟩,
          by dsimp only [emb]; omega, by dsimp only [emb]; omega,
          by dsimp only [emb]; omega, by dsimp only [emb]; omega, he1, he2⟩
        rw [zero_add, he1, he2, show a₁ * d.1 + -a₂ * -d.2 = a₁ * d.1 + a₂ * d.2 by ring]
        exact hdvd
      have hinj : Set.InjOn emb (Dneg : Set (ℤ × ℤ)) := fun d₁ hd₁ d₂ hd₂ h ↦ by
        have s1 := hemb_S d₁ hd₁; have s2 := hemb_S d₂ hd₂
        have c1 : (emb d₁).1 = (emb d₂).1 := congrArg Prod.fst h
        have c2 : (emb d₁).2 = (emb d₂).2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      have hcard_le : Dneg.card ≤ S.card :=
        (Finset.card_image_of_injOn hinj).symm.trans_le
          (Finset.card_le_card fun _ hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩; exact (hemb_S d hd).1)
      have hnc : IsNonCollinear S := by
        obtain ⟨d₁, hd₁, d₂, hd₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Dneg.card)
        have s1 := hemb_S d₁ hd₁; have s2 := hemb_S d₂ hd₂
        have hp1 : IsPrimDir d₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hd₁).1).1).2
        have hp2 : IsPrimDir d₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hd₂).1).1).2
        refine ⟨(0, 0), h0_S, emb d₁, s1.1, emb d₂, s2.1, ?_⟩
        have hdet : det2 (0, 0) (emb d₁) (emb d₂) = -(d₁.1 * d₂.2 - d₁.2 * d₂.1) := by
          unfold det2; simp only [Nat.cast_zero, sub_zero, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2,
            s2.2.2.2.2.2.1, s2.2.2.2.2.2.2]; ring
        rw [hdet]; exact neg_ne_zero.mpr (primDir_det_ne_zero hp1 hp2 hne)
      have hpack := sharp_noncollinear_card_mul_coprime_le hcop hnc
      have hmul : Dneg.card * m ≤ 4 * (A * B_y) := by
        have h1' : ((A + 1) - 1) * ((B_y + 1) - 1) = A * B_y := by simp
        calc Dneg.card * m ≤ S.card * m := Nat.mul_le_mul_right m hcard_le
          _ ≤ 4 * ((A + 1) - 1) * ((B_y + 1) - 1) := hpack
          _ = 4 * (A * B_y) := by rw [mul_assoc, h1']
      exact ((Nat.le_div_iff_mul_le hm).mpr hmul).trans (Nat.le_add_left _ 1)
  have hdiv2 : 4 * (A * B_y) / m + 4 * (A * B_y) / m ≤ 8 * (A * B_y) / m := by
    rw [Nat.le_div_iff_mul_le hm, add_mul]
    have hq := Nat.div_mul_le_self (4 * (A * B_y)) m
    omega
  calc D.card ≤ (Dpos ∪ Dneg).card := Finset.card_le_card hD_sub
    _ ≤ Dpos.card + Dneg.card := Finset.card_union_le _ _
    _ ≤ (1 + 4 * (A * B_y) / m) + (1 + 4 * (A * B_y) / m) := Nat.add_le_add hpos_le hneg_le
    _ ≤ 2 + 8 * (A * B_y) / m := by omega

/-- Composite-modulus primitive-direction packing bound on `primDirsInBox A B_y` (including the two
axis directions `(0, 1)` and `(1, 0)`): `≤ 4 + 8 * (A * B_y) / m`. -/
theorem primDirsInBox_composite_card_le {A B_y m : ℕ} {a₁ a₂ : ℤ}
    (hm : 1 ≤ m) (hcop : Nat.Coprime m a₁.natAbs) :
    ((primDirsInBox A B_y).filter fun d ↦ (m : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤
      4 + 8 * (A * B_y) / m := by
  classical
  have hsub : (primDirsInBox A B_y).filter (fun d ↦ (m : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ⊆
      ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) ∪
        ((nonAxisPrimDirs A B_y).filter fun d ↦ (m : ℤ) ∣ a₁ * d.1 + a₂ * d.2) := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hpb, hdvd⟩
    rcases Finset.mem_filter.mp hpb with ⟨hu, hp⟩
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2, hp⟩, hdvd⟩)
  have hax : ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)).card ≤ 2 := by decide
  calc ((primDirsInBox A B_y).filter fun d ↦ (m : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 + (2 + 8 * (A * B_y) / m) := Nat.add_le_add hax (primDir_composite_card_le hm hcop)
    _ = 4 + 8 * (A * B_y) / m := by omega

/-! ### 3. Exact Polynomial Reverse KST and 3-Weight Dyadic Bucketing -/

private theorem succ_descFactorial_succ' (n k : ℕ) :
    (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k := by
  induction k with
  | zero => simp [Nat.descFactorial_succ]
  | succ k ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ,
      show n + 1 - (k + 1) = n - k by omega]
    ring

private theorem succ_mul_choose_eq' (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hc1 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have hc2 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      change (n + 2) * (n + 1).choose (k + 1) = (k + 2) * (n + 2).choose (k + 2)
      nlinarith

private theorem factorial_mul_choose_eq_descFactorial (n k : ℕ) :
    k.factorial * Nat.choose n k = n.descFactorial k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [succ_descFactorial_succ', ← ih n, Nat.factorial_succ]
      calc (k + 1) * k.factorial * (n + 1).choose (k + 1)
          = k.factorial * ((k + 1) * (n + 1).choose (k + 1)) := by ring
        _ = k.factorial * ((n + 1) * n.choose k) := by rw [← succ_mul_choose_eq']
        _ = (n + 1) * (k.factorial * n.choose k) := by ring

private theorem pow_le_mul_descFactorial {s W : ℕ} (hW : s + 1 ≤ W) :
    ∀ r ≤ s + 1, W ^ r ≤ (s + 1) ^ r * W.descFactorial r := by
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hr_le : r ≤ s := by omega
    have hstep : W ≤ (s + 1) * (W - r) := by
      have hmul_le : (s + 1) * r ≤ W * s := Nat.mul_le_mul hW hr_le
      have hadd : W + (s + 1) * r ≤ (s + 1) * W := by
        calc W + (s + 1) * r ≤ W + W * s := Nat.add_le_add_left hmul_le W
          _ = (s + 1) * W := by ring
      rw [Nat.mul_sub_left_distrib]; omega
    rw [pow_succ', pow_succ', Nat.descFactorial_succ]
    calc W * W ^ r ≤ ((s + 1) * (W - r)) * ((s + 1) ^ r * W.descFactorial r) :=
            Nat.mul_le_mul hstep (ih (by omega))
      _ = (s + 1) * (s + 1) ^ r * ((W - r) * W.descFactorial r) := by ring

private theorem descFactorial_le_pow (n r : ℕ) : n.descFactorial r ≤ n ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n r) ih

/-- Exact polynomial reverse Kovari-Sos-Turan bound for arbitrary codegree cap `s : ℕ`:
if `s + 1 ≤ W`, every `d ∈ D` has at least `W` neighbors in `P`, and every distinct pair in `D`
shares at most `s` neighbors in `P`, then
`D.card * W ^ (s + 1) ≤ (s + 1) ^ (s + 1) * P.card ^ (s + 1)`. -/
theorem reverse_kst_pow_bound {α β : Type*}
    (D : Finset α) (P : Finset β) (inc : α → β → Prop) [DecidableRel inc]
    {W s : ℕ} (hW : s + 1 ≤ W)
    (hdeg : ∀ d ∈ D, W ≤ (P.filter (inc d)).card)
    (hpair : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      (P.filter fun p ↦ inc d₁ p ∧ inc d₂ p).card ≤ s) :
    D.card * W ^ (s + 1) ≤ (s + 1) ^ (s + 1) * P.card ^ (s + 1) := by
  have hkst := reverse_kst_general_bound D P inc hdeg hpair
  have hdesc : D.card * W.descFactorial (s + 1) ≤ P.card.descFactorial (s + 1) := by
    have hm := Nat.mul_le_mul_left (s + 1).factorial hkst
    rw [← mul_assoc, mul_comm (s + 1).factorial D.card, mul_assoc,
      factorial_mul_choose_eq_descFactorial W (s + 1),
      factorial_mul_choose_eq_descFactorial P.card (s + 1)] at hm
    exact hm
  calc D.card * W ^ (s + 1)
      ≤ D.card * ((s + 1) ^ (s + 1) * W.descFactorial (s + 1)) :=
          Nat.mul_le_mul_left D.card (pow_le_mul_descFactorial hW (s + 1) le_rfl)
    _ = (s + 1) ^ (s + 1) * (D.card * W.descFactorial (s + 1)) := by ring
    _ ≤ (s + 1) ^ (s + 1) * P.card.descFactorial (s + 1) := Nat.mul_le_mul_left _ hdesc
    _ ≤ (s + 1) ^ (s + 1) * P.card ^ (s + 1) :=
          Nat.mul_le_mul_left _ (descFactorial_le_pow P.card (s + 1))

/-- Three-weight dyadic bucketing over a finite direction set `D' ⊆ ℤ × ℤ` with product weights
`g₁ d * g₂ d * g₃ d`. -/
theorem dyadic_direction_bucket_3
    {D' : Finset (ℤ × ℤ)} {g₁ g₂ g₃ : ℤ × ℤ → ℕ} {D₁ D₂ D₃ : ℕ}
    (h1 : ∀ d ∈ D', g₁ d ≤ D₁) (h2 : ∀ d ∈ D', g₂ d ≤ D₂) (h3 : ∀ d ∈ D', g₃ d ≤ D₃)
    (hpos : 0 < ∑ d ∈ D', g₁ d * g₂ d * g₃ d) :
    ∃ Dstar : Finset (ℤ × ℤ), ∃ W₁ W₂ W₃ : ℕ,
      Dstar ⊆ D' ∧ 1 ≤ Dstar.card ∧
      1 ≤ W₁ ∧ W₁ ≤ D₁ ∧ 1 ≤ W₂ ∧ W₂ ≤ D₂ ∧ 1 ≤ W₃ ∧ W₃ ≤ D₃ ∧
      (∀ d ∈ Dstar, W₁ ≤ g₁ d ∧ W₂ ≤ g₂ d ∧ W₃ ≤ g₃ d) ∧
      ∑ d ∈ D', g₁ d * g₂ d * g₃ d ≤
        8 * (Nat.log 2 D₁ + 1) * (Nat.log 2 D₂ + 1) * (Nat.log 2 D₃ + 1) *
          (Dstar.card * W₁ * W₂ * W₃) := by
  classical
  set K₁ := Nat.log 2 D₁ + 1; set K₂ := Nat.log 2 D₂ + 1; set K₃ := Nat.log 2 D₃ + 1
  set Buckets := Finset.range K₁ ×ˢ (Finset.range K₂ ×ˢ Finset.range K₃)
  let sub : ℕ × ℕ × ℕ → Finset (ℤ × ℤ) := fun k ↦
    D'.filter fun d ↦ 2 ^ k.1 ≤ g₁ d ∧ g₁ d < 2 ^ (k.1 + 1) ∧
      2 ^ k.2.1 ≤ g₂ d ∧ g₂ d < 2 ^ (k.2.1 + 1) ∧
      2 ^ k.2.2 ≤ g₃ d ∧ g₃ d < 2 ^ (k.2.2 + 1)
  have hNE : Buckets.Nonempty := ⟨(0, (0, 0)),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
        Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩⟩⟩
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Buckets
    (fun j ↦ ∑ d ∈ sub j, g₁ d * g₂ d * g₃ d) hNE
  set Dstar := sub k; set W₁ := 2 ^ k.1; set W₂ := 2 ^ k.2.1; set W₃ := 2 ^ k.2.2
  have hdisj : (Buckets : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint sub := fun a _ b _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro d ha hb
    rcases (Finset.mem_filter.mp ha).2 with ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩
    rcases (Finset.mem_filter.mp hb).2 with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
    have hlog1 : a.1 = b.1 := by
      have h1a : Nat.log 2 (g₁ d) = a.1 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ha2))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ha1)
      have h1b : Nat.log 2 (g₁ d) = b.1 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hb2))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hb1)
      omega
    have hlog2 : a.2.1 = b.2.1 := by
      have h2a : Nat.log 2 (g₂ d) = a.2.1 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ha4))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ha3)
      have h2b : Nat.log 2 (g₂ d) = b.2.1 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hb4))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hb3)
      omega
    have hlog3 : a.2.2 = b.2.2 := by
      have h3a : Nat.log 2 (g₃ d) = a.2.2 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ha6))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ha5)
      have h3b : Nat.log 2 (g₃ d) = b.2.2 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hb6))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hb5)
      omega
    exact hne (Prod.ext hlog1 (Prod.ext hlog2 hlog3))
  have hsum_le : ∑ d ∈ D', g₁ d * g₂ d * g₃ d ≤
      K₁ * K₂ * K₃ * ∑ d ∈ Dstar, g₁ d * g₂ d * g₃ d := by
    set D_pos := D'.filter fun d ↦ 0 < g₁ d ∧ 0 < g₂ d ∧ 0 < g₃ d
    have hEq : ∑ d ∈ D', g₁ d * g₂ d * g₃ d = ∑ d ∈ D_pos, g₁ d * g₂ d * g₃ d := by
      rw [← Finset.sum_filter_add_sum_filter_not D' (fun d ↦ 0 < g₁ d ∧ 0 < g₂ d ∧ 0 < g₃ d)]
      have hz : ∑ d ∈ D'.filter (fun d ↦ ¬ (0 < g₁ d ∧ 0 < g₂ d ∧ 0 < g₃ d)),
          g₁ d * g₂ d * g₃ d = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by
          have hnot := (Finset.mem_filter.mp hd).2
          have hor : g₁ d = 0 ∨ g₂ d = 0 ∨ g₃ d = 0 := by omega
          rcases hor with h | h | h <;> simp [h]
      rw [hz, add_zero]
    have hcov : D_pos ⊆ Buckets.biUnion sub := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdD, hg1, hg2, hg3⟩
      exact Finset.mem_biUnion.mpr ⟨(Nat.log 2 (g₁ d), (Nat.log 2 (g₂ d), Nat.log 2 (g₃ d))),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (h1 d hdD))),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (h2 d hdD))),
            Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (h3 d hdD)))⟩⟩,
        Finset.mem_filter.mpr ⟨hdD,
          Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g₁ d),
          Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g₂ d),
          Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g₃ d)⟩⟩
    calc ∑ d ∈ D', g₁ d * g₂ d * g₃ d = ∑ d ∈ D_pos, g₁ d * g₂ d * g₃ d := hEq
      _ ≤ ∑ d ∈ Buckets.biUnion sub, g₁ d * g₂ d * g₃ d := Finset.sum_le_sum_of_subset hcov
      _ = ∑ j ∈ Buckets, ∑ d ∈ sub j, g₁ d * g₂ d * g₃ d := Finset.sum_biUnion hdisj
      _ ≤ ∑ _j ∈ Buckets, ∑ d ∈ Dstar, g₁ d * g₂ d * g₃ d := Finset.sum_le_sum hk_max
      _ = K₁ * K₂ * K₃ * ∑ d ∈ Dstar, g₁ d * g₂ d * g₃ d := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_product, Finset.card_range,
              Finset.card_range, Finset.card_range, smul_eq_mul]; ring
  have hDstar_pos : 0 < Dstar.card := by
    by_contra h0
    have hE : Dstar = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hE, Finset.sum_empty, mul_zero] at hsum_le; omega
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hDstar_pos
  have hd₀_m := (Finset.mem_filter.mp hd₀).2
  have hW₁_le : W₁ ≤ D₁ := hd₀_m.1.trans (h1 d₀ (Finset.mem_filter.mp hd₀).1)
  have hW₂_le : W₂ ≤ D₂ := hd₀_m.2.2.1.trans (h2 d₀ (Finset.mem_filter.mp hd₀).1)
  have hW₃_le : W₃ ≤ D₃ := hd₀_m.2.2.2.2.1.trans (h3 d₀ (Finset.mem_filter.mp hd₀).1)
  have hbuck : ∑ d ∈ Dstar, g₁ d * g₂ d * g₃ d ≤ 8 * (Dstar.card * W₁ * W₂ * W₃) := by
    calc ∑ d ∈ Dstar, g₁ d * g₂ d * g₃ d
        ≤ ∑ _d ∈ Dstar, (2 * W₁) * (2 * W₂) * (2 * W₃) := Finset.sum_le_sum fun d hd ↦ by
            rcases (Finset.mem_filter.mp hd).2 with ⟨_, h1u, _, h2u, _, h3u⟩
            rw [pow_succ'] at h1u h2u h3u
            exact Nat.mul_le_mul (Nat.mul_le_mul h1u.le h2u.le) h3u.le
      _ = Dstar.card * ((2 * W₁) * (2 * W₂) * (2 * W₃)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 8 * (Dstar.card * W₁ * W₂ * W₃) := by ring
  refine ⟨Dstar, W₁, W₂, W₃, Finset.filter_subset _ D', hDstar_pos,
    Nat.one_le_pow _ 2 (by decide), hW₁_le, Nat.one_le_pow _ 2 (by decide), hW₂_le,
    Nat.one_le_pow _ 2 (by decide), hW₃_le,
    fun d hd ↦ ⟨(Finset.mem_filter.mp hd).2.1, (Finset.mem_filter.mp hd).2.2.2.1,
      (Finset.mem_filter.mp hd).2.2.2.2.2.1⟩, ?_⟩
  calc ∑ d ∈ D', g₁ d * g₂ d * g₃ d
      ≤ K₁ * K₂ * K₃ * ∑ d ∈ Dstar, g₁ d * g₂ d * g₃ d := hsum_le
    _ ≤ K₁ * K₂ * K₃ * (8 * (Dstar.card * W₁ * W₂ * W₃)) := Nat.mul_le_mul_left _ hbuck
    _ = 8 * K₁ * K₂ * K₃ * (Dstar.card * W₁ * W₂ * W₃) := by ring

/-! ### 4. Two-Band and Three-Band Dual-Projection Reverse-KST Bounds -/

/-- Two-band polynomial Reverse-KST bound (used to close Branch B4 3D on the doubly-shrunken
direction box): given `|D*| * W₂ ≤ Y`, `W₂ ≤ D₂`, minimum `P₁`-degree `W₁`, and `P₁`-codegree cap
`s ≥ 1`, either `W₁ ≤ s` (so `|D*| * W₁ * W₂ ≤ s * Y`) or
`(|D*| * W₁ * W₂) ^ (s + 1) ≤ (s + 1) ^ (s + 1) * |P₁| ^ (s + 1) * Y ^ s * D₂`. -/
theorem twoBand_reverseKST_bound {α β : Type*}
    (Dstar : Finset α) (P₁ : Finset β) (inc₁ : α → β → Prop) [DecidableRel inc₁]
    {W₁ W₂ D₂ s : ℕ} {Y : ℝ}
    (hY_nn : 0 ≤ Y) (hW₂_le : W₂ ≤ D₂)
    (hDW₂ : ((Dstar.card * W₂ : ℕ) : ℝ) ≤ Y)
    (hdeg₁ : ∀ d ∈ Dstar, W₁ ≤ (P₁.filter (inc₁ d)).card)
    (hpair₁ : ∀ d₁ ∈ Dstar, ∀ d₂ ∈ Dstar, d₁ ≠ d₂ →
      (P₁.filter fun p ↦ inc₁ d₁ p ∧ inc₁ d₂ p).card ≤ s) :
    ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤ (s : ℝ) * Y ∨
      ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ (s + 1) ≤
        ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₁.card : ℝ) ^ (s + 1) * Y ^ s * (D₂ : ℝ) := by
  by_cases h1 : W₁ ≤ s
  · left
    have hW1 : (W₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
    have hmul : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) = (W₁ : ℝ) * ((Dstar.card * W₂ : ℕ) : ℝ) := by
      push_cast; ring
    rw [hmul]
    exact mul_le_mul hW1 hDW₂ (by positivity) (by positivity)
  · right
    have hk1_nat := reverse_kst_pow_bound Dstar P₁ inc₁ (by omega : s + 1 ≤ W₁) hdeg₁ hpair₁
    have hk1 : (Dstar.card : ℝ) * (W₁ : ℝ) ^ (s + 1) ≤
        ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₁.card : ℝ) ^ (s + 1) := by exact_mod_cast hk1_nat
    have hDW2_pow : ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s ≤ Y ^ s :=
      pow_le_pow_left₀ (by positivity) (by push_cast at hDW₂; exact hDW₂) s
    have hW2_real : (W₂ : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast hW₂_le
    have hid : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ (s + 1) =
        ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (s + 1)) *
          ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s * (W₂ : ℝ) := by
      push_cast
      rw [mul_pow, mul_pow, mul_pow, pow_succ' (Dstar.card : ℝ) s, pow_succ (W₂ : ℝ) s]
      ring
    rw [hid]
    exact mul_le_mul (mul_le_mul hk1 hDW2_pow (by positivity) (by positivity)) hW2_real
      (by positivity) (by positivity)

/-- **Three-Band Dual-Projection Incidence Bound (`dual_2d_projection_incidence_bound`):**
Given a finite direction set `D*`, band `P₂` with packing bound `|D*| * W₂ ≤ Y` and divisor cap
`W₂ ≤ D₂`, and two bands `P₁, P₃` with minimum degrees `W₁, W₃` and pairwise codegree cap `s ≥ 1`,
the 3-band incidence weight `|D*| * W₁ * W₂ * W₃` satisfies one of four explicit polynomial bounds
(corresponding to the 4 regimes of `W₁ ≤ s` vs `W₁ ≥ s + 1` and `W₃ ≤ s` vs `W₃ ≥ s + 1`). -/
theorem dual_2d_projection_incidence_bound {α β₁ β₃ : Type*}
    (Dstar : Finset α) (P₁ : Finset β₁) (P₃ : Finset β₃)
    (inc₁ : α → β₁ → Prop) [DecidableRel inc₁]
    (inc₃ : α → β₃ → Prop) [DecidableRel inc₃]
    {W₁ W₂ W₃ D₂ s : ℕ} {Y : ℝ}
    (hs : 1 ≤ s) (hY_nn : 0 ≤ Y) (hW₂_le : W₂ ≤ D₂)
    (hDW₂ : ((Dstar.card * W₂ : ℕ) : ℝ) ≤ Y)
    (hdeg₁ : ∀ d ∈ Dstar, W₁ ≤ (P₁.filter (inc₁ d)).card)
    (hpair₁ : ∀ d₁ ∈ Dstar, ∀ d₂ ∈ Dstar, d₁ ≠ d₂ →
      (P₁.filter fun p ↦ inc₁ d₁ p ∧ inc₁ d₂ p).card ≤ s)
    (hdeg₃ : ∀ d ∈ Dstar, W₃ ≤ (P₃.filter (inc₃ d)).card)
    (hpair₃ : ∀ d₁ ∈ Dstar, ∀ d₂ ∈ Dstar, d₁ ≠ d₂ →
      (P₃.filter fun p ↦ inc₃ d₁ p ∧ inc₃ d₂ p).card ≤ s) :
    ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 * Y ∨
    ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s + 1) ≤
      (s : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₃.card : ℝ) ^ (s + 1) * Y ^ s * (D₂ : ℝ) ∨
    ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s + 1) ≤
      (s : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₁.card : ℝ) ^ (s + 1) * Y ^ s * (D₂ : ℝ) ∨
    ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s + 1) ≤
      ((s + 1 : ℕ) : ℝ) ^ (2 * (s + 1)) * (P₁.card : ℝ) ^ (s + 1) * (P₃.card : ℝ) ^ (s + 1) *
        Y ^ (s - 1) * (D₂ : ℝ) ^ 2 := by
  have hDW2' : (Dstar.card : ℝ) * (W₂ : ℝ) ≤ Y := by push_cast at hDW₂; exact hDW₂
  have hW2_real : (W₂ : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast hW₂_le
  by_cases h1 : W₁ ≤ s
  · have hW1 : (W₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
    by_cases h3 : W₃ ≤ s
    · left
      have hW3 : (W₃ : ℝ) ≤ (s : ℝ) := by exact_mod_cast h3
      have heq : ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) =
          ((W₁ : ℝ) * (W₃ : ℝ)) * ((Dstar.card : ℝ) * (W₂ : ℝ)) := by push_cast; ring
      rw [heq, sq]
      exact mul_le_mul (mul_le_mul hW1 hW3 (by positivity) (by positivity)) hDW2'
        (by positivity) (by positivity)
    · right; left
      have hk3_nat := reverse_kst_pow_bound Dstar P₃ inc₃ (by omega : s + 1 ≤ W₃) hdeg₃ hpair₃
      have hk3 : (Dstar.card : ℝ) * (W₃ : ℝ) ^ (s + 1) ≤
          ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₃.card : ℝ) ^ (s + 1) := by exact_mod_cast hk3_nat
      have hW1_pow : (W₁ : ℝ) ^ (s + 1) ≤ (s : ℝ) ^ (s + 1) :=
        pow_le_pow_left₀ (by positivity) hW1 (s + 1)
      have hDW2_pow : ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s ≤ Y ^ s :=
        pow_le_pow_left₀ (by positivity) hDW2' s
      have hid : ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s + 1) =
          (W₁ : ℝ) ^ (s + 1) * ((Dstar.card : ℝ) * (W₃ : ℝ) ^ (s + 1)) *
            ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s * (W₂ : ℝ) := by
        push_cast
        rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_succ' (Dstar.card : ℝ) s, pow_succ (W₂ : ℝ) s]
        ring
      rw [hid]
      calc (W₁ : ℝ) ^ (s + 1) * ((Dstar.card : ℝ) * (W₃ : ℝ) ^ (s + 1)) *
              ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s * (W₂ : ℝ)
          ≤ (s : ℝ) ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₃.card : ℝ) ^ (s + 1)) *
              Y ^ s * (D₂ : ℝ) :=
            mul_le_mul (mul_le_mul (mul_le_mul hW1_pow hk3 (by positivity) (by positivity))
              hDW2_pow (by positivity) (by positivity)) hW2_real (by positivity) (by positivity)
        _ = (s : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ) ^ (s + 1) *
              (P₃.card : ℝ) ^ (s + 1) * Y ^ s * (D₂ : ℝ) := by ring
  · by_cases h3 : W₃ ≤ s
    · right; right; left
      have hW3 : (W₃ : ℝ) ≤ (s : ℝ) := by exact_mod_cast h3
      have hk1_nat := reverse_kst_pow_bound Dstar P₁ inc₁ (by omega : s + 1 ≤ W₁) hdeg₁ hpair₁
      have hk1 : (Dstar.card : ℝ) * (W₁ : ℝ) ^ (s + 1) ≤
          ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₁.card : ℝ) ^ (s + 1) := by exact_mod_cast hk1_nat
      have hW3_pow : (W₃ : ℝ) ^ (s + 1) ≤ (s : ℝ) ^ (s + 1) :=
        pow_le_pow_left₀ (by positivity) hW3 (s + 1)
      have hDW2_pow : ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s ≤ Y ^ s :=
        pow_le_pow_left₀ (by positivity) hDW2' s
      have hid : ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s + 1) =
          (W₃ : ℝ) ^ (s + 1) * ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (s + 1)) *
            ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s * (W₂ : ℝ) := by
        push_cast
        rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_succ' (Dstar.card : ℝ) s, pow_succ (W₂ : ℝ) s]
        ring
      rw [hid]
      calc (W₃ : ℝ) ^ (s + 1) * ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (s + 1)) *
              ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s * (W₂ : ℝ)
          ≤ (s : ℝ) ^ (s + 1) * (((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₁.card : ℝ) ^ (s + 1)) *
              Y ^ s * (D₂ : ℝ) :=
            mul_le_mul (mul_le_mul (mul_le_mul hW3_pow hk1 (by positivity) (by positivity))
              hDW2_pow (by positivity) (by positivity)) hW2_real (by positivity) (by positivity)
        _ = (s : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ) ^ (s + 1) *
              (P₁.card : ℝ) ^ (s + 1) * Y ^ s * (D₂ : ℝ) := by ring
    · right; right; right
      have hk1_nat := reverse_kst_pow_bound Dstar P₁ inc₁ (by omega : s + 1 ≤ W₁) hdeg₁ hpair₁
      have hk3_nat := reverse_kst_pow_bound Dstar P₃ inc₃ (by omega : s + 1 ≤ W₃) hdeg₃ hpair₃
      have hk1 : (Dstar.card : ℝ) * (W₁ : ℝ) ^ (s + 1) ≤
          ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₁.card : ℝ) ^ (s + 1) := by exact_mod_cast hk1_nat
      have hk3 : (Dstar.card : ℝ) * (W₃ : ℝ) ^ (s + 1) ≤
          ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₃.card : ℝ) ^ (s + 1) := by exact_mod_cast hk3_nat
      have hDW2_pow : ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ (s - 1) ≤ Y ^ (s - 1) :=
        pow_le_pow_left₀ (by positivity) hDW2' (s - 1)
      have hW2_sq : (W₂ : ℝ) ^ 2 ≤ (D₂ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hW2_real 2
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      have hsub : m + 1 - 1 = m := by omega
      have hid : ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (m + 1 + 1) =
          ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (m + 1 + 1)) *
            ((Dstar.card : ℝ) * (W₃ : ℝ) ^ (m + 1 + 1)) *
            ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ m * (W₂ : ℝ) ^ 2 := by
        push_cast
        rw [mul_pow, mul_pow, mul_pow, mul_pow,
          pow_succ' (Dstar.card : ℝ) (m + 1), pow_succ' (Dstar.card : ℝ) m,
          pow_succ (W₂ : ℝ) (m + 1), pow_succ (W₂ : ℝ) m]
        ring
      rw [hsub] at hDW2_pow ⊢
      rw [hid]
      calc ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (m + 1 + 1)) *
              ((Dstar.card : ℝ) * (W₃ : ℝ) ^ (m + 1 + 1)) *
              ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ m * (W₂ : ℝ) ^ 2
          ≤ (((m + 1 + 1 : ℕ) : ℝ) ^ (m + 1 + 1) * (P₁.card : ℝ) ^ (m + 1 + 1)) *
              (((m + 1 + 1 : ℕ) : ℝ) ^ (m + 1 + 1) * (P₃.card : ℝ) ^ (m + 1 + 1)) *
              Y ^ m * (D₂ : ℝ) ^ 2 :=
            mul_le_mul (mul_le_mul (mul_le_mul hk1 hk3 (by positivity) (by positivity))
              hDW2_pow (by positivity) (by positivity)) hW2_sq (by positivity) (by positivity)
        _ = ((m + 1 + 1 : ℕ) : ℝ) ^ (2 * (m + 1 + 1)) *
              (P₁.card : ℝ) ^ (m + 1 + 1) * (P₃.card : ℝ) ^ (m + 1 + 1) *
              Y ^ m * (D₂ : ℝ) ^ 2 := by
            rw [two_mul, pow_add]; ring

/-- Ready-to-apply 3-band dual-box incidence wrapper combining `shrunken_box_sum_deg_le`,
`shrunken_box_codeg_le`, and `dual_2d_projection_incidence_bound` for primitive directions in a 2D
box `[1, A] × [-B_y, B_y] \ {0}` with linear form `a₁ * d.1 + a₂ * d.2`. -/
theorem dual_2d_projection_box_bound
    {n A B_y W₁ W₂ W₃ D₂ s : ℕ} {θ₁ θ₂ θ₃ X : ℝ} {a₁ a₂ : ℤ}
    {P₁ P₂ P₃ : Finset ℕ} {Dstar : Finset (ℤ × ℤ)}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B_y) (hs : 1 ≤ s) (hW₂_le : W₂ ≤ D₂)
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₃_sub : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₁_ndvd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁)
    (hP₂_ndvd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₃_ndvd : ∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁)
    (hAB_le : ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ X)
    (hDstar : ∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y)
    (hdeg₁ : ∀ d ∈ Dstar, W₁ ≤ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdeg₂ : ∀ d ∈ Dstar, W₂ ≤ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdeg₃ : ∀ d ∈ Dstar, W₃ ≤ (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdiv₁ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ s)
    (hdiv₃ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter fun p ↦ p ∣ m).card ≤ s) :
    let Y : ℝ := (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X
    ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 * Y ∨
    ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s + 1) ≤
      (s : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₃.card : ℝ) ^ (s + 1) * Y ^ s * (D₂ : ℝ) ∨
    ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s + 1) ≤
      (s : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (P₁.card : ℝ) ^ (s + 1) * Y ^ s * (D₂ : ℝ) ∨
    ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s + 1) ≤
      ((s + 1 : ℕ) : ℝ) ^ (2 * (s + 1)) * (P₁.card : ℝ) ^ (s + 1) * (P₃.card : ℝ) ^ (s + 1) *
        Y ^ (s - 1) * (D₂ : ℝ) ^ 2 := by
  have hY_nn : 0 ≤ (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X := by positivity
  have hDW₂ := shrunken_box_sum_deg_le hn hA hB hP₂_sub hP₂_ndvd hP₂_le hAB_le hDstar hdeg₂
  have hpair₁ := shrunken_box_codeg_le (a₂ := a₂) hP₁_sub hP₁_ndvd hAB_le hDstar hdiv₁
  have hpair₃ := shrunken_box_codeg_le (a₂ := a₂) hP₃_sub hP₃_ndvd hAB_le hDstar hdiv₃
  exact dual_2d_projection_incidence_bound Dstar P₁ P₃
    (fun d p ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    (fun d p ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    hs hY_nn hW₂_le hDW₂ hdeg₁ hpair₁ hdeg₃ hpair₃

/-- **Two-`k` Three-Band Dual-Projection Incidence Bound:**
Generalizes `dual_2d_projection_incidence_bound` to independent codegree caps `s₁, s₃ ≥ 1`
(with `k₁ = s₁ + 1` on `P₁` and `k₃ = s₃ + 1` on `P₃`), requiring no ordering between the bands
`P₁` and `P₃`. -/
theorem dual_2d_projection_incidence_bound_twoK {α β₁ β₃ : Type*}
    (Dstar : Finset α) (P₁ : Finset β₁) (P₃ : Finset β₃)
    (inc₁ : α → β₁ → Prop) [DecidableRel inc₁]
    (inc₃ : α → β₃ → Prop) [DecidableRel inc₃]
    {W₁ W₂ W₃ D₂ s₁ s₃ : ℕ} {Y : ℝ}
    (hs₁ : 1 ≤ s₁) (hs₃ : 1 ≤ s₃) (hY_nn : 0 ≤ Y) (hW₂_le : W₂ ≤ D₂)
    (hDW₂ : ((Dstar.card * W₂ : ℕ) : ℝ) ≤ Y)
    (hdeg₁ : ∀ d ∈ Dstar, W₁ ≤ (P₁.filter (inc₁ d)).card)
    (hpair₁ : ∀ d₁ ∈ Dstar, ∀ d₂ ∈ Dstar, d₁ ≠ d₂ →
      (P₁.filter fun p ↦ inc₁ d₁ p ∧ inc₁ d₂ p).card ≤ s₁)
    (hdeg₃ : ∀ d ∈ Dstar, W₃ ≤ (P₃.filter (inc₃ d)).card)
    (hpair₃ : ∀ d₁ ∈ Dstar, ∀ d₂ ∈ Dstar, d₁ ≠ d₂ →
      (P₃.filter fun p ↦ inc₃ d₁ p ∧ inc₃ d₂ p).card ≤ s₃) :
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
        Y ^ (s₁ * s₃ - 1) * (D₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1)) := by
  have hDW2' : (Dstar.card : ℝ) * (W₂ : ℝ) ≤ Y := by push_cast at hDW₂; exact hDW₂
  have hW2_real : (W₂ : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast hW₂_le
  by_cases h1 : W₁ ≤ s₁
  · have hW1 : (W₁ : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast h1
    by_cases h3 : W₃ ≤ s₃
    · left
      have hW3 : (W₃ : ℝ) ≤ (s₃ : ℝ) := by exact_mod_cast h3
      have heq : ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) =
          ((W₁ : ℝ) * (W₃ : ℝ)) * ((Dstar.card : ℝ) * (W₂ : ℝ)) := by push_cast; ring
      rw [heq]
      exact mul_le_mul (mul_le_mul hW1 hW3 (by positivity) (by positivity)) hDW2'
        (by positivity) (by positivity)
    · right; left
      have hk3_nat := reverse_kst_pow_bound Dstar P₃ inc₃ (by omega : s₃ + 1 ≤ W₃) hdeg₃ hpair₃
      have hk3 : (Dstar.card : ℝ) * (W₃ : ℝ) ^ (s₃ + 1) ≤
          ((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) * (P₃.card : ℝ) ^ (s₃ + 1) := by exact_mod_cast hk3_nat
      have hW1_pow : (W₁ : ℝ) ^ (s₃ + 1) ≤ (s₁ : ℝ) ^ (s₃ + 1) :=
        pow_le_pow_left₀ (by positivity) hW1 (s₃ + 1)
      have hDW2_pow : ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s₃ ≤ Y ^ s₃ :=
        pow_le_pow_left₀ (by positivity) hDW2' s₃
      have hid : ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s₃ + 1) =
          (W₁ : ℝ) ^ (s₃ + 1) * ((Dstar.card : ℝ) * (W₃ : ℝ) ^ (s₃ + 1)) *
            ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s₃ * (W₂ : ℝ) := by
        push_cast
        rw [mul_pow, mul_pow, mul_pow, mul_pow,
          pow_succ' (Dstar.card : ℝ) s₃, pow_succ (W₂ : ℝ) s₃]
        ring
      rw [hid]
      calc (W₁ : ℝ) ^ (s₃ + 1) * ((Dstar.card : ℝ) * (W₃ : ℝ) ^ (s₃ + 1)) *
              ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s₃ * (W₂ : ℝ)
          ≤ (s₁ : ℝ) ^ (s₃ + 1) * (((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) * (P₃.card : ℝ) ^ (s₃ + 1)) *
              Y ^ s₃ * (D₂ : ℝ) :=
            mul_le_mul (mul_le_mul (mul_le_mul hW1_pow hk3 (by positivity) (by positivity))
              hDW2_pow (by positivity) (by positivity)) hW2_real (by positivity) (by positivity)
        _ = (s₁ : ℝ) ^ (s₃ + 1) * ((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) *
              (P₃.card : ℝ) ^ (s₃ + 1) * Y ^ s₃ * (D₂ : ℝ) := by ring
  · by_cases h3 : W₃ ≤ s₃
    · right; right; left
      have hW3 : (W₃ : ℝ) ≤ (s₃ : ℝ) := by exact_mod_cast h3
      have hk1_nat := reverse_kst_pow_bound Dstar P₁ inc₁ (by omega : s₁ + 1 ≤ W₁) hdeg₁ hpair₁
      have hk1 : (Dstar.card : ℝ) * (W₁ : ℝ) ^ (s₁ + 1) ≤
          ((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) * (P₁.card : ℝ) ^ (s₁ + 1) := by exact_mod_cast hk1_nat
      have hW3_pow : (W₃ : ℝ) ^ (s₁ + 1) ≤ (s₃ : ℝ) ^ (s₁ + 1) :=
        pow_le_pow_left₀ (by positivity) hW3 (s₁ + 1)
      have hDW2_pow : ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s₁ ≤ Y ^ s₁ :=
        pow_le_pow_left₀ (by positivity) hDW2' s₁
      have hid : ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ (s₁ + 1) =
          (W₃ : ℝ) ^ (s₁ + 1) * ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (s₁ + 1)) *
            ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s₁ * (W₂ : ℝ) := by
        push_cast
        rw [mul_pow, mul_pow, mul_pow, mul_pow,
          pow_succ' (Dstar.card : ℝ) s₁, pow_succ (W₂ : ℝ) s₁]
        ring
      rw [hid]
      calc (W₃ : ℝ) ^ (s₁ + 1) * ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (s₁ + 1)) *
              ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ s₁ * (W₂ : ℝ)
          ≤ (s₃ : ℝ) ^ (s₁ + 1) * (((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) * (P₁.card : ℝ) ^ (s₁ + 1)) *
              Y ^ s₁ * (D₂ : ℝ) :=
            mul_le_mul (mul_le_mul (mul_le_mul hW3_pow hk1 (by positivity) (by positivity))
              hDW2_pow (by positivity) (by positivity)) hW2_real (by positivity) (by positivity)
        _ = (s₃ : ℝ) ^ (s₁ + 1) * ((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) *
              (P₁.card : ℝ) ^ (s₁ + 1) * Y ^ s₁ * (D₂ : ℝ) := by ring
    · right; right; right
      have hk1_nat := reverse_kst_pow_bound Dstar P₁ inc₁ (by omega : s₁ + 1 ≤ W₁) hdeg₁ hpair₁
      have hk3_nat := reverse_kst_pow_bound Dstar P₃ inc₃ (by omega : s₃ + 1 ≤ W₃) hdeg₃ hpair₃
      have hk1 : (Dstar.card : ℝ) * (W₁ : ℝ) ^ (s₁ + 1) ≤
          ((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) * (P₁.card : ℝ) ^ (s₁ + 1) := by exact_mod_cast hk1_nat
      have hk3 : (Dstar.card : ℝ) * (W₃ : ℝ) ^ (s₃ + 1) ≤
          ((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) * (P₃.card : ℝ) ^ (s₃ + 1) := by exact_mod_cast hk3_nat
      have hk1p : ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (s₁ + 1)) ^ (s₃ + 1) ≤
          (((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) * (P₁.card : ℝ) ^ (s₁ + 1)) ^ (s₃ + 1) :=
        pow_le_pow_left₀ (by positivity) hk1 (s₃ + 1)
      have hk3p : ((Dstar.card : ℝ) * (W₃ : ℝ) ^ (s₃ + 1)) ^ (s₁ + 1) ≤
          (((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) * (P₃.card : ℝ) ^ (s₃ + 1)) ^ (s₁ + 1) :=
        pow_le_pow_left₀ (by positivity) hk3 (s₁ + 1)
      set m := s₁ * s₃ - 1
      have hm_add : m + ((s₁ + 1) + (s₃ + 1)) = (s₁ + 1) * (s₃ + 1) := by
        have h1 : 1 ≤ s₁ * s₃ := Nat.mul_pos hs₁ hs₃
        have hmul : (s₁ + 1) * (s₃ + 1) = s₁ * s₃ + s₁ + s₃ + 1 := by ring
        dsimp only [m]; omega
      have hDW2_pow : ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ m ≤ Y ^ m :=
        pow_le_pow_left₀ (by positivity) hDW2' m
      have hW2_pow : (W₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1)) ≤ (D₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1)) :=
        pow_le_pow_left₀ (by positivity) hW2_real _
      have hid : ((Dstar.card * W₁ * W₂ * W₃ : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) =
          ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (s₁ + 1)) ^ (s₃ + 1) *
            ((Dstar.card : ℝ) * (W₃ : ℝ) ^ (s₃ + 1)) ^ (s₁ + 1) *
            ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ m * (W₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1)) := by
        push_cast
        have hD : (Dstar.card : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) =
            (Dstar.card : ℝ) ^ (s₃ + 1) * (Dstar.card : ℝ) ^ (s₁ + 1) * (Dstar.card : ℝ) ^ m := by
          rw [← pow_add, ← pow_add, show (s₃ + 1) + (s₁ + 1) + m = (s₁ + 1) * (s₃ + 1) by omega]
        have hW2 : (W₂ : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) =
            (W₂ : ℝ) ^ m * (W₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1)) := by
          rw [← pow_add, hm_add]
        simp only [mul_pow, ← pow_mul]
        rw [hD, hW2, mul_comm (s₃ + 1) (s₁ + 1)]; ring
      rw [hid]
      calc ((Dstar.card : ℝ) * (W₁ : ℝ) ^ (s₁ + 1)) ^ (s₃ + 1) *
              ((Dstar.card : ℝ) * (W₃ : ℝ) ^ (s₃ + 1)) ^ (s₁ + 1) *
              ((Dstar.card : ℝ) * (W₂ : ℝ)) ^ m * (W₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1))
          ≤ (((s₁ + 1 : ℕ) : ℝ) ^ (s₁ + 1) * (P₁.card : ℝ) ^ (s₁ + 1)) ^ (s₃ + 1) *
              (((s₃ + 1 : ℕ) : ℝ) ^ (s₃ + 1) * (P₃.card : ℝ) ^ (s₃ + 1)) ^ (s₁ + 1) *
              Y ^ m * (D₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1)) :=
            mul_le_mul (mul_le_mul (mul_le_mul hk1p hk3p (by positivity) (by positivity))
              hDW2_pow (by positivity) (by positivity)) hW2_pow (by positivity) (by positivity)
        _ = ((s₁ + 1 : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
              ((s₃ + 1 : ℕ) : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
              (P₁.card : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
              (P₃.card : ℝ) ^ ((s₁ + 1) * (s₃ + 1)) *
              Y ^ m * (D₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1)) := by
            simp only [mul_pow, ← pow_mul]
            rw [mul_comm (s₃ + 1) (s₁ + 1)]; ring

/-- Ready-to-apply two-`k` 3-band dual-box incidence wrapper combining `shrunken_box_sum_deg_le`,
`shrunken_box_codeg_le`, and `dual_2d_projection_incidence_bound_twoK`. -/
theorem dual_2d_projection_box_bound_twoK
    {n A B_y W₁ W₂ W₃ D₂ s₁ s₃ : ℕ} {θ₁ θ₂ θ₃ X : ℝ} {a₁ a₂ : ℤ}
    {P₁ P₂ P₃ : Finset ℕ} {Dstar : Finset (ℤ × ℤ)}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B_y) (hs₁ : 1 ≤ s₁) (hs₃ : 1 ≤ s₃) (hW₂_le : W₂ ≤ D₂)
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₃_sub : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₁_ndvd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁)
    (hP₂_ndvd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₃_ndvd : ∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁)
    (hAB_le : ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ X)
    (hDstar : ∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y)
    (hdeg₁ : ∀ d ∈ Dstar, W₁ ≤ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdeg₂ : ∀ d ∈ Dstar, W₂ ≤ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdeg₃ : ∀ d ∈ Dstar, W₃ ≤ (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdiv₁ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ s₁)
    (hdiv₃ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter fun p ↦ p ∣ m).card ≤ s₃) :
    let Y : ℝ := (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X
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
        Y ^ (s₁ * s₃ - 1) * (D₂ : ℝ) ^ ((s₁ + 1) + (s₃ + 1)) := by
  have hY_nn : 0 ≤ (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X := by positivity
  have hDW₂ := shrunken_box_sum_deg_le hn hA hB hP₂_sub hP₂_ndvd hP₂_le hAB_le hDstar hdeg₂
  have hpair₁ := shrunken_box_codeg_le (a₂ := a₂) hP₁_sub hP₁_ndvd hAB_le hDstar hdiv₁
  have hpair₃ := shrunken_box_codeg_le (a₂ := a₂) hP₃_sub hP₃_ndvd hAB_le hDstar hdiv₃
  exact dual_2d_projection_incidence_bound_twoK Dstar P₁ P₃
    (fun d p ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    (fun d p ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    hs₁ hs₃ hY_nn hW₂_le hDW₂ hdeg₁ hpair₁ hdeg₃ hpair₃

end Papers.rank2_umans_wang_refutation

end
