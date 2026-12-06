module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import PaperLib.Geometry.Incidence.PointLine.SzemerediTrotter
public import Papers.rank2_umans_wang_refutation.HeavyLineRigidityAndBalancedBarrier
public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Papers.rank2_umans_wang_refutation.Rank2UmansWangRefutation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supercritical `PaperLib` Szemeredi-Trotter `K_{2,3}` Super-Chebyshev Refutation

This module builds on `HeavyLineRigidityAndBalancedBarrier` and PaperLib's unconditional
Szemeredi-Trotter theorem (`AffineSubspace.card_richLinesFinset_le_szemerediTrotter`) to prove
the supercritical `K_{2,3}` super-Chebyshev refutation for non-heavy rank-2 divisor pairs under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero
megatheorems:

* `Papers.rank2_umans_wang_refutation.nonHeavy_choose_three_sum_le`: finite triple-counting
  inequality decomposing collinear triples over `richDeterminedLines` with multiplicity cap
  `3 * R + 1` and richness cap `min R |U|`.
* `Papers.rank2_umans_wang_refutation.nonHeavy_k23_szemerediTrotter_bound`: complete finite
  `K_{2,3}` + Szemeredi-Trotter bound on any box subset `U ⊆ B`.
* `Papers.rank2_umans_wang_refutation.NonHeavyRank2StrongDivisorConjecture` and
  `Papers.rank2_umans_wang_refutation.nonHeavyRank2StrongDivisorConjecture_of_no_heavy_lines`:
  non-heavy rank-2 strong divisor conjecture predicate and non-vacuity witness.
* `Papers.rank2_umans_wang_refutation.not_nonHeavy_rank2_of_lt_half` and
  `Papers.rank2_umans_wang_refutation.not_nonHeavy_rank2_above_third`: unconditional refutation
  beating the Chebyshev barrier `2 * β < 1 - α` all the way to `2 * β < 2 / 3` across the
  supercritical regime `1 / 3 < α < 1 / 2`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped Affine BigOperators

/-! ### 1. Lattice Embedding, Line-Slice Rigidity, and `K_{2,3}` Triple-Counting -/

private noncomputable def latPt (u : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  AffineSubspace.gridPt u.1 u.2

private theorem latPt_injective : Function.Injective latPt := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h0 : (a₁ : ℝ) = (a₂ : ℝ) := by
    simpa [latPt] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have h1 : (b₁ : ℝ) = (b₂ : ℝ) := by
    simpa [latPt] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)

private theorem mem_line_latPt_iff_det2_eq_zero {u₁ u₂ u : ℕ × ℕ} (hne : u₁ ≠ u₂) :
    latPt u ∈ line[ℝ, latPt u₁, latPt u₂] ↔ det2 u₁ u₂ u = 0 := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair ℝ (latPt u₁) (latPt u₂)) (latPt u),
    direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
  have h0 : ∀ v : ℕ × ℕ, latPt v 0 = (v.1 : ℝ) := fun v ↦ AffineSubspace.gridPt_apply_zero v.1 v.2
  have h1 : ∀ v : ℕ × ℕ, latPt v 1 = (v.2 : ℝ) := fun v ↦ AffineSubspace.gridPt_apply_one v.1 v.2
  constructor
  · rintro ⟨t, ht⟩
    have hc0 : t * ((u₁.1 : ℝ) - u₂.1) = (u.1 : ℝ) - u₁.1 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ht
      simpa only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h0] using this
    have hc1 : t * ((u₁.2 : ℝ) - u₂.2) = (u.2 : ℝ) - u₁.2 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ht
      simpa only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h1] using this
    have hR : (det2 u₁ u₂ u : ℝ) = 0 := by
      unfold det2; push_cast; rw [← hc0, ← hc1]; ring
    exact Int.cast_eq_zero.mp hR
  · intro hdet
    have hR : ((u₂.1 : ℝ) - u₁.1) * ((u.2 : ℝ) - u₁.2) =
        ((u₂.2 : ℝ) - u₁.2) * ((u.1 : ℝ) - u₁.1) := by
      have hz : (det2 u₁ u₂ u : ℝ) = 0 := by exact_mod_cast hdet
      unfold det2 at hz; push_cast at hz; linarith
    by_cases hx : (u₁.1 : ℝ) - u₂.1 ≠ 0
    · refine ⟨((u.1 : ℝ) - u₁.1) / ((u₁.1 : ℝ) - u₂.1), ?_⟩
      ext k; fin_cases k
      · change (((u.1 : ℝ) - u₁.1) / ((u₁.1 : ℝ) - u₂.1)) * (latPt u₁ 0 - latPt u₂ 0) =
          latPt u 0 - latPt u₁ 0
        rw [h0, h0, h0, div_mul_cancel₀ _ hx]
      · change (((u.1 : ℝ) - u₁.1) / ((u₁.1 : ℝ) - u₂.1)) * (latPt u₁ 1 - latPt u₂ 1) =
          latPt u 1 - latPt u₁ 1
        rw [h1, h1, h1, div_mul_eq_mul_div, div_eq_iff hx]; linarith
    · push Not at hx
      have hy : (u₁.2 : ℝ) - u₂.2 ≠ 0 := by
        intro h; apply hne
        exact Prod.ext (Nat.cast_injective (by linarith : (u₁.1 : ℝ) = u₂.1))
          (Nat.cast_injective (by linarith : (u₁.2 : ℝ) = u₂.2))
      refine ⟨((u.2 : ℝ) - u₁.2) / ((u₁.2 : ℝ) - u₂.2), ?_⟩
      ext k; fin_cases k
      · change (((u.2 : ℝ) - u₁.2) / ((u₁.2 : ℝ) - u₂.2)) * (latPt u₁ 0 - latPt u₂ 0) =
          latPt u 0 - latPt u₁ 0
        rw [h0, h0, h0, div_mul_eq_mul_div, div_eq_iff hy]; linarith
      · change (((u.2 : ℝ) - u₁.2) / ((u₁.2 : ℝ) - u₂.2)) * (latPt u₁ 1 - latPt u₂ 1) =
          latPt u 1 - latPt u₁ 1
        rw [h1, h1, h1, div_mul_cancel₀ _ hy]

private theorem onLine_iff_det2_eq_zero {ℓ : (ℤ × ℤ) × ℤ} {u₁ u₂ u : ℕ × ℕ}
    (hprim : IsPrimDir ℓ.1) (hne : u₁ ≠ u₂) (hu₁ : onLine ℓ u₁) (hu₂ : onLine ℓ u₂) :
    onLine ℓ u ↔ det2 u₁ u₂ u = 0 := by
  constructor
  · intro hu
    have hd1 : ℓ.1.2 * ((u₂.1 : ℤ) - u₁.1) = ℓ.1.1 * ((u₂.2 : ℤ) - u₁.2) := by
      unfold onLine at hu₁ hu₂; linarith
    have hd2 : ℓ.1.2 * ((u.1 : ℤ) - u₁.1) = ℓ.1.1 * ((u.2 : ℤ) - u₁.2) := by
      unfold onLine at hu₁ hu; linarith
    rcases hprim.2 with h1 | ⟨_, h2⟩
    · have hmul : ℓ.1.1 * det2 u₁ u₂ u = 0 := by
        rw [show ℓ.1.1 * det2 u₁ u₂ u =
          ((u₂.1 : ℤ) - u₁.1) * (ℓ.1.1 * ((u.2 : ℤ) - u₁.2)) -
          (ℓ.1.1 * ((u₂.2 : ℤ) - u₁.2)) * ((u.1 : ℤ) - u₁.1) by unfold det2; ring,
          ← hd1, ← hd2]; ring
      exact (mul_eq_zero.mp hmul).resolve_left (by omega)
    · have hmul : ℓ.1.2 * det2 u₁ u₂ u = 0 := by
        rw [show ℓ.1.2 * det2 u₁ u₂ u =
          (ℓ.1.2 * ((u₂.1 : ℤ) - u₁.1)) * ((u.2 : ℤ) - u₁.2) -
          ((u₂.2 : ℤ) - u₁.2) * (ℓ.1.2 * ((u.1 : ℤ) - u₁.1)) by unfold det2; ring,
          hd1, hd2]; ring
      exact (mul_eq_zero.mp hmul).resolve_left (by omega)
  · intro hdet; by_contra hoff; exact det2_ne_zero_of_not_onLine hne hu₁ hu₂ hoff hdet

private theorem mem_onLinePrimes_of_two_dvd {L₁ L₂ p_min p : ℕ} {c a₁ a₂ : ℤ} {P_nc : Finset ℕ}
    {ℓ : (ℤ × ℤ) × ℤ} {u₁ u₂ : ℕ × ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hprim : IsPrimDir ℓ.1)
    (hpP : p ∈ P_nc) (hp_prime : Nat.Prime p) (hp_ge : p_min ≤ p)
    (hmaxL : max L₁ L₂ ≤ p_min)
    (hu₁ : u₁ ∈ Finset.range L₁ ×ˢ Finset.range L₂)
    (hu₂ : u₂ ∈ Finset.range L₁ ×ˢ Finset.range L₂)
    (hne : u₁ ≠ u₂) (hℓ₁ : onLine ℓ u₁) (hℓ₂ : onLine ℓ u₂)
    (hd1 : (p : ℤ) ∣ c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ))
    (hd2 : (p : ℤ) ∣ c + a₁ * (u₂.1 : ℤ) + a₂ * (u₂.2 : ℤ)) :
    p ∈ onLinePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc ℓ := by
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  set Pts := B.filter (onLine ℓ)
  have hu₁P : u₁ ∈ Pts := Finset.mem_filter.mpr ⟨hu₁, hℓ₁⟩
  have hu₂P : u₂ ∈ Pts := Finset.mem_filter.mpr ⟨hu₂, hℓ₂⟩
  obtain ⟨u_min, _, k_max, _, hbd1, hbd2, _, hparam, _⟩ :=
    line_box_geometry hL₁ hL₂ hprim (Finset.card_pos.mpr ⟨u₁, hu₁P⟩)
  have hkmax_lt : k_max < max L₁ L₂ := by
    rcases hprim.2 with h1 | ⟨_, h2⟩
    · have : k_max < L₁ := by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]
      exact lt_of_lt_of_le this (le_max_left _ _)
    · have : k_max < L₂ := by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]
      exact lt_of_lt_of_le this (le_max_right _ _)
  obtain ⟨k₁, hk₁_le, hu₁1, hu₁2⟩ := hparam u₁ hu₁P
  obtain ⟨k₂, hk₂_le, hu₂1, hu₂2⟩ := hparam u₂ hu₂P
  have hk_ne : k₁ ≠ k₂ := fun h ↦
    hne (Prod.ext (by rw [h] at hu₁1; omega) (by rw [h] at hu₁2; omega))
  set d₁ : ℤ := a₁ * ℓ.1.1 + a₂ * ℓ.1.2
  have hdiff : (p : ℤ) ∣ ((k₂ : ℤ) - k₁) * d₁ := by
    rw [show ((k₂ : ℤ) - k₁) * d₁ =
      (c + a₁ * (u₂.1 : ℤ) + a₂ * (u₂.2 : ℤ)) - (c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ)) by
      dsimp only [d₁]; rw [hu₁1, hu₁2, hu₂1, hu₂2]; ring]
    exact dvd_sub hd2 hd1
  have hp_ndvd_dk : ¬ (p : ℤ) ∣ ((k₂ : ℤ) - k₁) := by
    intro hdvd
    have hnat : p ∣ ((k₂ : ℤ) - k₁).natAbs := Int.ofNat_dvd_left.mp hdvd
    have hpos : 0 < ((k₂ : ℤ) - k₁).natAbs := Int.natAbs_pos.mpr (by omega)
    have hle : p ≤ ((k₂ : ℤ) - k₁).natAbs := Nat.le_of_dvd hpos hnat
    have hdk_le : ((k₂ : ℤ) - k₁).natAbs ≤ k_max := by omega
    omega
  have hp_dvd_d₁ : (p : ℤ) ∣ d₁ :=
    ((Nat.prime_iff_prime_int.mp hp_prime).dvd_or_dvd hdiff).resolve_left hp_ndvd_dk
  refine Finset.mem_filter.mpr ⟨hpP, fun u hu ↦ ?_⟩
  obtain ⟨k, _, hu1, hu2⟩ := hparam u hu
  dsimp only
  rw [show c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) =
    (c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ)) + ((k : ℤ) - k₁) * d₁ by
    dsimp only [d₁]; rw [hu1, hu2, hu₁1, hu₁2]; ring]
  exact dvd_add hd1 (dvd_mul_of_dvd_right hp_dvd_d₁ _)

private def orderedTriples {α : Type*} [DecidableEq α] (A : Finset α) : Finset ((α × α) × α) :=
  ((A ×ˢ A) ×ˢ A).filter fun t ↦ t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2

private theorem card_orderedTriples {α : Type*} [DecidableEq α] (A : Finset α) :
    (orderedTriples A).card = A.card * (A.card - 1) * (A.card - 2) := by
  have hfib : (orderedTriples A).card =
      ∑ u₁ ∈ A, ((orderedTriples A).filter fun t ↦ t.1.1 = u₁).card :=
    Finset.card_eq_sum_card_fiberwise fun t ht ↦
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1).1
  rw [hfib]
  have hterm : ∀ u₁ ∈ A,
      ((orderedTriples A).filter fun t ↦ t.1.1 = u₁).card = (A.card - 1) * (A.card - 2) := by
    intro u₁ hu₁
    have hbij : ((orderedTriples A).filter fun t ↦ t.1.1 = u₁).card =
        ((A.erase u₁).offDiag).card := by
      refine Finset.card_bij (fun t _ ↦ (t.1.2, t.2)) ?_ ?_ ?_
      · intro t ht
        simp only [orderedTriples, Finset.mem_filter, Finset.mem_product] at ht
        rcases ht with ⟨⟨⟨⟨_, hu₂⟩, hu₃⟩, h12, h13, h23⟩, rfl⟩
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_erase.mpr ⟨h12.symm, hu₂⟩,
          Finset.mem_erase.mpr ⟨h13.symm, hu₃⟩, h23⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁.1.1 = u₁ := (Finset.mem_filter.mp ht₁).2
        have h2 : t₂.1.1 = u₁ := (Finset.mem_filter.mp ht₂).2
        exact Prod.ext (Prod.ext (h1.trans h2.symm) (Prod.ext_iff.mp heq).1)
          (Prod.ext_iff.mp heq).2
      · rintro ⟨u₂, u₃⟩ h
        rcases Finset.mem_offDiag.mp h with ⟨hu₂, hu₃, h23⟩
        rcases Finset.mem_erase.mp hu₂ with ⟨h21, hu₂A⟩
        rcases Finset.mem_erase.mp hu₃ with ⟨h31, hu₃A⟩
        exact ⟨((u₁, u₂), u₃), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂A⟩, hu₃A⟩,
            h21.symm, h31.symm, h23⟩, rfl⟩, rfl⟩
    rw [hbij, Finset.offDiag_card, Finset.card_erase_of_mem hu₁]
    cases hc : A.card with
    | zero => simp [Finset.card_eq_zero.mp hc] at hu₁
    | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [show m + 1 - 2 = m - 1 by omega, Nat.mul_sub_left_distrib, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_assoc]

private theorem six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero,
    mul_one] at h
  have hf : Nat.succ 2 * (Nat.succ 1 * Nat.succ 0) = 6 := by decide
  rw [hf] at h
  linarith

/-- **Finite `K_{2,3}` triple-counting inequality for non-heavy primes**: for any subset `U ⊆ B`
of `[0, L₁) × [0, L₂)` with `max L₁ L₂ ≤ p_min` and `2 * L₁ * L₂ < p_min ^ 2`, writing
`E = latPts U` and `P_free = nonHeavyFreePrimes B f P_nc R`,
`∑ p ∈ P_free, |S_p ∩ U|.choose 3 ≤ |U|.choose 3 + (3 * R + 1) * ∑ L, (L.pointCount E).choose 3`
where `L` ranges over `richDeterminedLines E 3 (min R U.card)`. -/
theorem nonHeavy_choose_three_sum_le {L₁ L₂ p_min R : ℕ} {c a₁ a₂ : ℤ}
    {P_nc : Finset ℕ} {U : Finset (ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hmaxL : max L₁ L₂ ≤ p_min) (hpmin_sq : 2 * (L₁ * L₂) < p_min ^ 2)
    (hdeg : ∀ p ∈ P_nc,
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))).card ≤ R)
    (hU : U ⊆ Finset.range L₁ ×ˢ Finset.range L₂) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
    let P_free := nonHeavyFreePrimes B f P_nc R
    let E := latPts U
    ∑ p ∈ P_free, (U.filter fun u ↦ (p : ℤ) ∣ f u).card.choose 3 ≤
      U.card.choose 3 +
        (3 * R + 1) * ∑ L ∈ richDeterminedLines E 3 (min R U.card), (L.pointCount E).choose 3 := by
  classical
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
  set P_free := nonHeavyFreePrimes B f P_nc R
  set E := latPts U
  set Lines := richDeterminedLines E 3 (min R U.card)
  have hE_eq : E = U.image latPt := by
    ext x; simp [E, latPts, latPt]
  have hE_card : E.card = U.card := by
    rw [hE_eq]; exact Finset.card_image_of_injective U latPt_injective
  have hPfree_sub : P_free ⊆ P_nc := Finset.filter_subset _ P_nc
  let cnt : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → ℕ := fun t ↦
    (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2).card
  have hswap : ∑ p ∈ P_free, (orderedTriples (U.filter fun u ↦ (p : ℤ) ∣ f u)).card =
      ∑ t ∈ orderedTriples U, cnt t := by
    have h1 : ∀ p ∈ P_free,
        (orderedTriples (U.filter fun u ↦ (p : ℤ) ∣ f u)).card =
          ((orderedTriples U).filter fun t ↦
            (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2).card := by
      intro p _
      congr 1; ext ⟨⟨u₁, u₂⟩, u₃⟩
      simp only [orderedTriples, Finset.mem_filter, Finset.mem_product]; tauto
    rw [Finset.sum_congr rfl h1]
    simp only [cnt, Finset.card_filter]
    exact Finset.sum_comm
  set T_nc := (orderedTriples U).filter fun t ↦ det2 t.1.1 t.1.2 t.2 ≠ 0
  set T_col := (orderedTriples U).filter fun t ↦ det2 t.1.1 t.1.2 t.2 = 0
  have hsplit : ∑ t ∈ orderedTriples U, cnt t =
      (∑ t ∈ T_nc, cnt t) + ∑ t ∈ T_col, cnt t := by
    have := Finset.sum_filter_add_sum_filter_not (orderedTriples U)
      (fun t ↦ det2 t.1.1 t.1.2 t.2 ≠ 0) cnt
    rw [← this]
    congr 1; congr 1; ext t; simp [T_col]
  have hnc_bound : ∑ t ∈ T_nc, cnt t ≤ (orderedTriples U).card := by
    calc ∑ t ∈ T_nc, cnt t
        ≤ ∑ _t ∈ T_nc, 1 := Finset.sum_le_sum fun t ht ↦ by
          have htU := (Finset.mem_filter.mp ht).1
          have hdet := (Finset.mem_filter.mp ht).2
          have hu1 := hU (Finset.mem_product.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp htU).1).1).1
          have hu2 := hU (Finset.mem_product.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp htU).1).1).2
          have hu3 := hU (Finset.mem_product.mp (Finset.mem_filter.mp htU).1).2
          exact (Finset.card_le_card (Finset.filter_subset_filter _ hPfree_sub)).trans
            (common_divisors_noncollinear_triple_le_one (c := c) (a₁ := a₁) (a₂ := a₂)
              hP_prime hP_ge hP_not hpmin_sq hu1 hu2 hu3 hdet)
      _ = T_nc.card := by simp
      _ ≤ (orderedTriples U).card := Finset.card_filter_le _ _
  set T_pos := T_col.filter fun t ↦ 0 < cnt t
  have hcol_eq : ∑ t ∈ T_col, cnt t = ∑ t ∈ T_pos, cnt t := by
    rw [← Finset.sum_filter_add_sum_filter_not T_col (fun t ↦ 0 < cnt t) cnt]
    have h0 : ∑ t ∈ T_col.filter (fun t ↦ ¬ 0 < cnt t), cnt t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by have := (Finset.mem_filter.mp ht).2; omega
    rw [h0, add_zero]
  have hcol_step : ∀ t ∈ T_pos,
      cnt t ≤ 3 * R + 1 ∧ line[ℝ, latPt t.1.1, latPt t.1.2] ∈ Lines := by
    intro t ht
    have ht_col := (Finset.mem_filter.mp ht).1
    have hcnt_pos : 0 < cnt t := (Finset.mem_filter.mp ht).2
    have ht_ord := (Finset.mem_filter.mp ht_col).1
    have hdet0 : det2 t.1.1 t.1.2 t.2 = 0 := (Finset.mem_filter.mp ht_col).2
    rcases Finset.mem_filter.mp ht_ord with ⟨hmem, h12, h13, h23⟩
    have hu1U : t.1.1 ∈ U := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
    have hu2U : t.1.2 ∈ U := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
    have hu3U : t.2 ∈ U := (Finset.mem_product.mp hmem).2
    have hex_ell : ∃ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 ∧ onLine ℓ t.1.1 ∧ onLine ℓ t.1.2 := by
      set pairSet : Finset (ℕ × ℕ) := {t.1.1, t.1.2}
      have hcard2 : 2 ≤ pairSet.card := by rw [Finset.card_pair h12]
      have hcol2 : ¬ IsNonCollinear pairSet := by
        rintro ⟨a, ha, b, hb, d, hd, hnz⟩
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at ha hb hd
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
          exact hnz (by unfold det2; ring)
      obtain ⟨ℓ, hprim, hall⟩ := exists_collinear_line hcard2 hcol2
      exact ⟨ℓ, hprim, hall t.1.1 (by simp [pairSet]), hall t.1.2 (by simp [pairSet])⟩
    obtain ⟨ℓ, hprim, hℓ1, hℓ2⟩ := hex_ell
    have hℓ_ge2 : 2 ≤ (B.filter (onLine ℓ)).card :=
      Finset.one_lt_card.mpr ⟨t.1.1, Finset.mem_filter.mpr ⟨hU hu1U, hℓ1⟩,
        t.1.2, Finset.mem_filter.mpr ⟨hU hu2U, hℓ2⟩, h12⟩
    have hsub_onLine : P_free.filter
        (fun (p : ℕ) ↦ (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2) ⊆
        onLinePrimes B f P_nc ℓ := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpF, hd1, hd2, _⟩
      have hpP := hPfree_sub hpF
      exact mem_onLinePrimes_of_two_dvd hL₁ hL₂ hprim hpP (hP_prime p hpP) (hP_ge p hpP)
        hmaxL (hU hu1U) (hU hu2U) h12 hℓ1 hℓ2 hd1 hd2
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hcnt_pos
    have hp₀_free : p₀ ∈ P_free := (Finset.mem_filter.mp hp₀).1
    have hp₀_on : p₀ ∈ onLinePrimes B f P_nc ℓ := hsub_onLine hp₀
    have hnot_heavy : (onLinePrimes B f P_nc ℓ).card ≤ 3 * R + 1 := by
      by_contra hgt
      exact (Finset.mem_filter.mp hp₀_free).2 ⟨ℓ, hprim, hℓ_ge2, hp₀_on, by omega⟩
    have hcnt_le : cnt t ≤ 3 * R + 1 := (Finset.card_le_card hsub_onLine).trans hnot_heavy
    set L := line[ℝ, latPt t.1.1, latPt t.1.2]
    have hL_det : L ∈ AffineSubspace.determinedLines ℝ E := by
      rw [AffineSubspace.determinedLines_def, Finset.mem_image, hE_eq]
      exact ⟨(latPt t.1.1, latPt t.1.2), Finset.mem_offDiag.mpr
        ⟨Finset.mem_image_of_mem latPt hu1U, Finset.mem_image_of_mem latPt hu2U,
          fun h ↦ h12 (latPt_injective h)⟩, rfl⟩
    have hpt_count : L.pointCount E = (U.filter (onLine ℓ)).card := by
      rw [AffineSubspace.pointCount_def, hE_eq]
      refine Finset.card_bij (fun x hx ↦ Classical.choose (Finset.mem_image.mp
        (Finset.mem_filter.mp hx).1)) ?_ ?_ ?_
      · intro x hx
        have hxE := (Finset.mem_filter.mp hx).1
        have hxL := (Finset.mem_filter.mp hx).2
        have hspec := Classical.choose_spec (Finset.mem_image.mp hxE)
        refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
        rw [onLine_iff_det2_eq_zero hprim h12 hℓ1 hℓ2, ← mem_line_latPt_iff_det2_eq_zero h12,
          hspec.2]
        exact hxL
      · intro x₁ hx₁ x₂ hx₂ heq
        have hs1 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx₁).1)
        have hs2 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx₂).1)
        rw [← hs1.2, ← hs2.2, heq]
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huU, huℓ⟩
        have hmem : latPt u ∈ (U.image latPt).filter (· ∈ L) := Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem latPt huU,
            (mem_line_latPt_iff_det2_eq_zero h12).mpr
              ((onLine_iff_det2_eq_zero hprim h12 hℓ1 hℓ2).mp huℓ)⟩
        refine ⟨latPt u, hmem, ?_⟩
        exact latPt_injective (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_filter.mp hmem).1)).2
    have hL_ge3 : 3 ≤ L.pointCount E := by
      rw [hpt_count]
      have hℓ3 : onLine ℓ t.2 := (onLine_iff_det2_eq_zero hprim h12 hℓ1 hℓ2).mpr hdet0
      have hsub3 : ({t.1.1, t.1.2, t.2} : Finset (ℕ × ℕ)) ⊆ U.filter (onLine ℓ) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hu1U, hℓ1⟩
        · exact Finset.mem_filter.mpr ⟨hu2U, hℓ2⟩
        · exact Finset.mem_filter.mpr ⟨hu3U, hℓ3⟩
      have hc3 : ({t.1.1, t.1.2, t.2} : Finset (ℕ × ℕ)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      exact hc3 ▸ Finset.card_le_card hsub3
    have hL_le_R : L.pointCount E ≤ R := by
      rw [hpt_count]
      have hsubS : U.filter (onLine ℓ) ⊆ B.filter fun u ↦ (p₀ : ℤ) ∣ f u := fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨huU, huℓ⟩
        exact Finset.mem_filter.mpr
          ⟨hU huU, (Finset.mem_filter.mp hp₀_on).2 u (Finset.mem_filter.mpr ⟨hU huU, huℓ⟩)⟩
      exact (Finset.card_le_card hsubS).trans (hdeg p₀ (hPfree_sub hp₀_free))
    have hL_le_U : L.pointCount E ≤ U.card := by
      rw [← hE_card]; exact AffineSubspace.pointCount_le_card E L
    exact ⟨hcnt_le, Finset.mem_filter.mpr ⟨hL_det, hL_ge3, le_min hL_le_R hL_le_U⟩⟩
  have hcol_bound : ∑ t ∈ T_pos, cnt t ≤
      (3 * R + 1) * ∑ L ∈ Lines, L.pointCount E * (L.pointCount E - 1) * (L.pointCount E - 2) := by
    have h1 : ∑ t ∈ T_pos, cnt t ≤ (3 * R + 1) * T_pos.card := by
      calc ∑ t ∈ T_pos, cnt t ≤ ∑ _t ∈ T_pos, (3 * R + 1) :=
            Finset.sum_le_sum fun t ht ↦ (hcol_step t ht).1
        _ = (3 * R + 1) * T_pos.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : T_pos.card ≤ ∑ L ∈ Lines,
        L.pointCount E * (L.pointCount E - 1) * (L.pointCount E - 2) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun t ↦ line[ℝ, latPt t.1.1, latPt t.1.2])
        (t := Lines) fun t ht ↦ (hcol_step t ht).2]
      refine Finset.sum_le_sum fun L _ ↦ ?_
      rw [AffineSubspace.pointCount_def, ← card_orderedTriples (E.filter (· ∈ L))]
      refine Finset.card_le_card_of_injOn (fun t ↦ ((latPt t.1.1, latPt t.1.2), latPt t.2)) ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htP, hLeq⟩
        have ht_col := (Finset.mem_filter.mp htP).1
        have ht_ord := (Finset.mem_filter.mp ht_col).1
        have hdet0 := (Finset.mem_filter.mp ht_col).2
        rcases Finset.mem_filter.mp ht_ord with ⟨hmem, h12, h13, h23⟩
        have hu1 : latPt t.1.1 ∈ E := hE_eq ▸ Finset.mem_image_of_mem latPt
          (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
        have hu2 : latPt t.1.2 ∈ E := hE_eq ▸ Finset.mem_image_of_mem latPt
          (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
        have hu3 : latPt t.2 ∈ E := hE_eq ▸ Finset.mem_image_of_mem latPt
          (Finset.mem_product.mp hmem).2
        have h1L : latPt t.1.1 ∈ L := hLeq ▸ left_mem_affineSpan_pair ℝ _ _
        have h2L : latPt t.1.2 ∈ L := hLeq ▸ right_mem_affineSpan_pair ℝ _ _
        have h3L : latPt t.2 ∈ L := hLeq ▸ (mem_line_latPt_iff_det2_eq_zero h12).mpr hdet0
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hu1, h1L⟩, Finset.mem_filter.mpr ⟨hu2, h2L⟩⟩,
            Finset.mem_filter.mpr ⟨hu3, h3L⟩⟩,
          fun h ↦ h12 (latPt_injective h), fun h ↦ h13 (latPt_injective h),
          fun h ↦ h23 (latPt_injective h)⟩
      · intro t₁ _ t₂ _ heq
        exact Prod.ext (Prod.ext (latPt_injective (congrArg (Prod.fst ∘ Prod.fst) heq))
          (latPt_injective (congrArg (Prod.snd ∘ Prod.fst) heq)))
          (latPt_injective (congrArg Prod.snd heq))
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  have hord_bound : ∑ p ∈ P_free,
      (U.filter fun u ↦ (p : ℤ) ∣ f u).card *
        ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
        ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) ≤
      U.card * (U.card - 1) * (U.card - 2) +
        (3 * R + 1) * ∑ L ∈ Lines,
          L.pointCount E * (L.pointCount E - 1) * (L.pointCount E - 2) := by
    have hleft : ∑ p ∈ P_free, (orderedTriples (U.filter fun u ↦ (p : ℤ) ∣ f u)).card =
        ∑ p ∈ P_free, (U.filter fun u ↦ (p : ℤ) ∣ f u).card *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) :=
      Finset.sum_congr rfl fun _ _ ↦ card_orderedTriples _
    rw [← hleft, hswap, hsplit, hcol_eq, ← card_orderedTriples U]
    exact Nat.add_le_add hnc_bound hcol_bound
  have h6 : 6 * ∑ p ∈ P_free, (U.filter fun u ↦ (p : ℤ) ∣ f u).card.choose 3 ≤
      6 * (U.card.choose 3 + (3 * R + 1) * ∑ L ∈ Lines, (L.pointCount E).choose 3) := by
    rw [Finset.mul_sum, mul_add, ← mul_assoc, mul_comm 6 (3 * R + 1), mul_assoc, Finset.mul_sum]
    simpa only [six_mul_choose_three] using hord_bound
  exact Nat.le_of_mul_le_mul_left h6 (by decide)

private theorem cube_sum_le_card_sq_mul_sum_cube {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, x i) ^ 3 ≤ (S.card : ℝ) ^ 2 * ∑ i ∈ S, x i ^ 3 := by
  set S₁ := ∑ i ∈ S, x i
  set S₂ := ∑ i ∈ S, x i ^ 2
  set S₃ := ∑ i ∈ S, x i ^ 3
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg hx
  have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hx i hi) 3
  rcases eq_or_lt_of_le hS₁_nn with h0 | hpos
  · rw [← h0, zero_pow (by decide : 3 ≠ 0)]; positivity
  · have hcs1 : S₁ ^ 2 ≤ (S.card : ℝ) * S₂ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) x
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
    have hcs2 : S₂ ^ 2 ≤ S₁ * S₃ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ Real.sqrt (x i))
        (fun i ↦ x i * Real.sqrt (x i))
      have hL : ∑ i ∈ S, Real.sqrt (x i) * (x i * Real.sqrt (x i)) = S₂ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [show Real.sqrt (x i) * (x i * Real.sqrt (x i)) =
          x i * (Real.sqrt (x i) * Real.sqrt (x i)) by ring, Real.mul_self_sqrt (hx i hi), sq]
      have hR1 : ∑ i ∈ S, Real.sqrt (x i) ^ 2 = S₁ :=
        Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hx i hi)
      have hR2 : ∑ i ∈ S, (x i * Real.sqrt (x i)) ^ 2 = S₃ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hx i hi)]; ring
      rwa [hL, hR1, hR2] at h
    have h4 : S₁ ^ 4 ≤ (S.card : ℝ) ^ 2 * S₁ * S₃ := by
      have hsq := pow_le_pow_left₀ (sq_nonneg S₁) hcs1 2
      rw [show (S₁ ^ 2) ^ 2 = S₁ ^ 4 by ring, mul_pow] at hsq
      exact hsq.trans (by
        have := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (S.card : ℝ))
        linarith)
    have hmul : S₁ ^ 3 * S₁ ≤ ((S.card : ℝ) ^ 2 * S₃) * S₁ := by linarith
    exact le_of_mul_le_mul_right hmul hpos

/-- **Complete finite `K_{2,3}` + Szemeredi-Trotter bound on a box subset `U ⊆ B`**: combining
`nonHeavy_choose_three_sum_le`, `sum_cube_pointCount_le_szemerediTrotter`, and cubic power-mean
convexity yields the closed-form inequality relating `∑_{u ∈ U} deg(u)`, `|P_free|`, `|U|`, and
`R`. -/
theorem nonHeavy_k23_szemerediTrotter_bound {L₁ L₂ p_min R : ℕ} {c a₁ a₂ : ℤ}
    {P_nc : Finset ℕ} {U : Finset (ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hR : 1 ≤ R)
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hmaxL : max L₁ L₂ ≤ p_min) (hpmin_sq : 2 * (L₁ * L₂) < p_min ^ 2)
    (hdeg : ∀ p ∈ P_nc,
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))).card ≤ R)
    (hU : U ⊆ Finset.range L₁ ×ˢ Finset.range L₂)
    (havg : 4 * ((nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R).card : ℝ) ≤
      ∑ p ∈ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R,
        ((U.filter fun u ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))).card : ℝ)) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
    let P_free := nonHeavyFreePrimes B f P_nc R
    let S₁ : ℝ := ∑ p ∈ P_free, ((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ)
    S₁ ^ 3 ≤ 8 * (P_free.card : ℝ) ^ 2 *
      ((U.card : ℝ) ^ 3 +
        65536 * (R : ℝ) *
          ((U.card : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) +
            (U.card : ℝ) * ((min R U.card : ℕ) : ℝ) ^ 2)) := by
  classical
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
  set P_free := nonHeavyFreePrimes B f P_nc R
  set E := latPts U
  set Lines := richDeterminedLines E 3 (min R U.card)
  set S₁ : ℝ := ∑ p ∈ P_free, ((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ)
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hE_card : E.card = U.card := by
    have hE_eq : E = U.image latPt := by ext x; simp [E, latPts, latPt]
    rw [hE_eq]; exact Finset.card_image_of_injective U latPt_injective
  have hchoose := nonHeavy_choose_three_sum_le hL₁ hL₂ hP_prime hP_ge hP_not hmaxL hpmin_sq hdeg hU
  dsimp only at hchoose
  have hmul6 : ∑ p ∈ P_free,
        (((U.filter fun u ↦ (p : ℤ) ∣ f u).card *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) : ℕ) : ℝ) ≤
      (U.card : ℝ) ^ 3 + (4 * (R : ℝ)) * ∑ L ∈ Lines, (L.pointCount E : ℝ) ^ 3 := by
    have hnat6 : ∑ p ∈ P_free,
          (U.filter fun u ↦ (p : ℤ) ∣ f u).card *
            ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
            ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) ≤
        U.card ^ 3 + (3 * R + 1) * ∑ L ∈ Lines, L.pointCount E ^ 3 := by
      have hstep : 6 * ∑ p ∈ P_free, (U.filter fun u ↦ (p : ℤ) ∣ f u).card.choose 3 ≤
          6 * (U.card.choose 3 + (3 * R + 1) * ∑ L ∈ Lines, (L.pointCount E).choose 3) :=
        Nat.mul_le_mul_left 6 hchoose
      rw [Finset.mul_sum, mul_add, ← mul_assoc, mul_comm 6 (3 * R + 1), mul_assoc,
        Finset.mul_sum] at hstep
      simp only [six_mul_choose_three] at hstep
      have hU3 : U.card * (U.card - 1) * (U.card - 2) ≤ U.card ^ 3 := by
        rw [show U.card ^ 3 = U.card * U.card * U.card by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
      have hL3 : ∑ L ∈ Lines, L.pointCount E * (L.pointCount E - 1) * (L.pointCount E - 2) ≤
          ∑ L ∈ Lines, L.pointCount E ^ 3 :=
        Finset.sum_le_sum fun L _ ↦ by
          rw [show L.pointCount E ^ 3 = L.pointCount E * L.pointCount E * L.pointCount E by ring]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
      exact hstep.trans (Nat.add_le_add hU3 (Nat.mul_le_mul_left _ hL3))
    have hreal6 : ∑ p ∈ P_free,
          (((U.filter fun u ↦ (p : ℤ) ∣ f u).card *
            ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
            ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) : ℕ) : ℝ) ≤
        (U.card : ℝ) ^ 3 + ((3 * R + 1 : ℕ) : ℝ) * ∑ L ∈ Lines, (L.pointCount E : ℝ) ^ 3 := by
      exact_mod_cast hnat6
    have h3R : ((3 * R + 1 : ℕ) : ℝ) ≤ 4 * (R : ℝ) := by
      have : 3 * R + 1 ≤ 4 * R := by omega
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ L ∈ Lines, (L.pointCount E : ℝ) ^ 3 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith
  have hST : ∑ L ∈ Lines, (L.pointCount E : ℝ) ^ 3 ≤
      16384 * ((U.card : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) +
        (U.card : ℝ) * ((min R U.card : ℕ) : ℝ) ^ 2) := by
    by_cases h2 : 2 ≤ min R U.card
    · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      have hsub : Lines ⊆ richDeterminedLines E 2 (min R U.card) := fun L hL ↦ by
        rcases Finset.mem_filter.mp hL with ⟨hdet, h3, hle⟩
        exact Finset.mem_filter.mpr ⟨hdet, by omega, hle⟩
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (sum_cube_pointCount_le_szemerediTrotter hdim E h2)
      rw [hE_card] at h1
      have hlog_le : Real.log ((min R U.card : ℕ) : ℝ) ≤ Real.log (R : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < min R U.card))
          (by exact_mod_cast Nat.min_le_left R U.card)
      have hU2 : 0 ≤ (U.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    · have hemp : Lines = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun L hL ↦ by
        rcases Finset.mem_filter.mp hL with ⟨_, h3, hle⟩; omega
      rw [hemp, Finset.sum_empty]
      have hlogR : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
      positivity
  let x : ℕ → ℝ := fun p ↦ max (((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ) - 2) 0
  have hx_nn : ∀ p ∈ P_free, 0 ≤ x p := fun _ _ ↦ le_max_right _ _
  have hx_sum : S₁ / 2 ≤ ∑ p ∈ P_free, x p := by
    have h1 : S₁ - 2 * (P_free.card : ℝ) ≤ ∑ p ∈ P_free, x p := by
      have : S₁ - 2 * (P_free.card : ℝ) =
          ∑ p ∈ P_free, (((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ) - 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [this]
      exact Finset.sum_le_sum fun p _ ↦ le_max_left _ _
    linarith
  have hx_cube : ∀ p ∈ P_free, x p ^ 3 ≤
      (((U.filter fun u ↦ (p : ℤ) ∣ f u).card *
        ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
        ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) : ℕ) : ℝ) := by
    intro p _
    dsimp only [x]
    set a := (U.filter fun u ↦ (p : ℤ) ∣ f u).card
    by_cases ha : 2 ≤ a
    · rw [max_eq_left (by have : (2 : ℝ) ≤ (a : ℝ) := (by exact_mod_cast ha); linarith)]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a),
        Nat.cast_sub ha, Nat.cast_one, Nat.cast_ofNat]
      have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      nlinarith
    · rw [max_eq_right
          (by have : (a : ℝ) ≤ 1 := (by exact_mod_cast (show a ≤ 1 by omega)); linarith),
        zero_pow (by decide : 3 ≠ 0)]
      positivity
  have hLHS : S₁ ^ 3 ≤ 8 * (P_free.card : ℝ) ^ 2 * ∑ p ∈ P_free,
      (((U.filter fun u ↦ (p : ℤ) ∣ f u).card *
        ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
        ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) : ℕ) : ℝ) := by
    have h1 := pow_le_pow_left₀ (div_nonneg hS₁_nn (by norm_num)) hx_sum 3
    have h2 := cube_sum_le_card_sq_mul_sum_cube P_free x hx_nn
    have h3 : ∑ p ∈ P_free, x p ^ 3 ≤ ∑ p ∈ P_free,
        (((U.filter fun u ↦ (p : ℤ) ∣ f u).card *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) : ℕ) : ℝ) :=
      Finset.sum_le_sum hx_cube
    have h4 : (S₁ / 2) ^ 3 ≤ (P_free.card : ℝ) ^ 2 * ∑ p ∈ P_free,
        (((U.filter fun u ↦ (p : ℤ) ∣ f u).card *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) : ℕ) : ℝ) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)))
    linarith [show (S₁ / 2) ^ 3 = S₁ ^ 3 / 8 by ring]
  have hRHS : ∑ p ∈ P_free,
        (((U.filter fun u ↦ (p : ℤ) ∣ f u).card *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 1) *
          ((U.filter fun u ↦ (p : ℤ) ∣ f u).card - 2) : ℕ) : ℝ) ≤
      (U.card : ℝ) ^ 3 +
        65536 * (R : ℝ) *
          ((U.card : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) +
            (U.card : ℝ) * ((min R U.card : ℕ) : ℝ) ^ 2) := by
    have hmulR := mul_le_mul_of_nonneg_left hST (by positivity : (0 : ℝ) ≤ 4 * (R : ℝ))
    linarith
  exact hLHS.trans (mul_le_mul_of_nonneg_left hRHS (by positivity))

/-! ### 2. Supercritical Super-Chebyshev Refutation (`1 / 3 < α < 1 / 2`, `2 * β < 2 / 3`) -/

/-- Non-heavy rank-2 specialization of Umans and Wang's strong divisor conjecture: infinitely many
`n` admit a rank-2 `(n, α, β, o(1))`-strong divisor pair `(S, T)` for which at least an `η`-fraction
of the prime band `scaledPrimeBand (1 / 2) √n` lies in the non-collinear non-heavy prime set
`nonHeavyFreePrimes B f P_nc R` (with `R = 25 * L₁ * L₂ / (⌊√n / 2⌋₊ + 1)`). -/
@[expose] def NonHeavyRank2StrongDivisorConjecture (η α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ p₁ p₂ : ArithProg,
      let S := GeneralizedAP.mk [p₁]
      let T := GeneralizedAP.mk [p₂]
      IsStrongDivisorPair n α β (o n) S T ∧
      let L₁ := p₁.bound + 1
      let L₂ := p₂.bound + 1
      let B := Finset.range L₁ ×ˢ Finset.range L₂
      let f : ℕ × ℕ → ℤ := fun u ↦
        ((p₁.start : ℤ) - (p₂.start : ℤ)) + (p₁.step : ℤ) * (u.1 : ℤ) +
          (-(p₂.step : ℤ)) * (u.2 : ℤ)
      let P := scaledPrimeBand (1 / 2) (Real.sqrt (n : ℝ))
      let P_nc := (P.filter fun (p : ℕ) ↦
          ¬ ((p : ℤ) ∣ (p₁.step : ℤ) ∧ (p : ℤ) ∣ -(p₂.step : ℤ))).filter
        fun (p : ℕ) ↦ IsNonCollinear (B.filter fun u ↦ (p : ℤ) ∣ f u)
      let R := 25 * (L₁ * L₂) / (⌊Real.sqrt (n : ℝ) / 2⌋₊ + 1)
      η * (P.card : ℝ) ≤ ((nonHeavyFreePrimes B f P_nc R).card : ℝ)

/-- Non-vacuity criterion: any rank-2 strong divisor family whose non-collinear primes have
density `≥ η` in `scaledPrimeBand (1 / 2) √n` and carry at most `3 * R + 1` primes on every
primitive line satisfies `NonHeavyRank2StrongDivisorConjecture η α β`. -/
theorem nonHeavyRank2StrongDivisorConjecture_of_no_heavy_lines {η α β : ℝ}
    (h : ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ p₁ p₂ : ArithProg,
        let S := GeneralizedAP.mk [p₁]
        let T := GeneralizedAP.mk [p₂]
        IsStrongDivisorPair n α β (o n) S T ∧
        let L₁ := p₁.bound + 1
        let L₂ := p₂.bound + 1
        let B := Finset.range L₁ ×ˢ Finset.range L₂
        let f : ℕ × ℕ → ℤ := fun u ↦
          ((p₁.start : ℤ) - (p₂.start : ℤ)) + (p₁.step : ℤ) * (u.1 : ℤ) +
            (-(p₂.step : ℤ)) * (u.2 : ℤ)
        let P := scaledPrimeBand (1 / 2) (Real.sqrt (n : ℝ))
        let P_nc := (P.filter fun (p : ℕ) ↦
            ¬ ((p : ℤ) ∣ (p₁.step : ℤ) ∧ (p : ℤ) ∣ -(p₂.step : ℤ))).filter
          fun (p : ℕ) ↦ IsNonCollinear (B.filter fun u ↦ (p : ℤ) ∣ f u)
        let R := 25 * (L₁ * L₂) / (⌊Real.sqrt (n : ℝ) / 2⌋₊ + 1)
        (∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 → 2 ≤ (B.filter (onLine ℓ)).card →
          (onLinePrimes B f P_nc ℓ).card ≤ 3 * R + 1) ∧
        η * (P.card : ℝ) ≤ (P_nc.card : ℝ)) :
    NonHeavyRank2StrongDivisorConjecture η α β := by
  rcases h with ⟨o, ho0, ho_lim, hinf⟩
  refine ⟨o, ho0, ho_lim, fun N ↦ ?_⟩
  rcases hinf N with ⟨n, hn, p₁, p₂, hpair, hno, hdens⟩
  refine ⟨n, hn, p₁, p₂, hpair, ?_⟩
  simpa only [nonHeavyFreePrimes_eq_self _ _ _ _ hno] using hdens

private theorem eventually_log_pow_lt_const_mul_rpow {k : ℕ} {γ c : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ k < c * (n : ℝ) ^ γ := by
  by_cases hk : k = 0
  · subst hk
    filter_upwards [eventually_rpow_lt_const_mul_rpow (γ₁ := 0) (γ₂ := γ) hc hγ,
      Filter.eventually_ge_atTop (1 : ℕ)] with n hlt hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    simpa [Real.rpow_zero] using hlt
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
    have hr_pos : 0 < γ / (2 * (k : ℝ)) := by positivity
    have hlog := (isLittleO_log_rpow_atTop hr_pos).bound zero_lt_one
    have hpow := eventually_rpow_lt_const_mul_rpow (γ₁ := γ / 2) (γ₂ := γ) hc (by linarith)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), tendsto_natCast_atTop_atTop.eventually hlog,
      hpow] with n hn hln hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [one_mul, Real.norm_of_nonneg hlog_nn,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hln
    have hpowk : (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ (γ / 2) := by
      calc (Real.log (n : ℝ)) ^ k
          ≤ ((n : ℝ) ^ (γ / (2 * (k : ℝ)))) ^ k := pow_le_pow_left₀ hlog_nn hln k
        _ = (n : ℝ) ^ (γ / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            congr 1; field_simp
    exact hpowk.trans_lt hlt

private theorem exists_dyadic_pair_shell {B : Finset (ℕ × ℕ)} {P_free : Finset ℕ}
    (inc : ℕ → ℕ × ℕ → Prop) [DecidableRel inc] {K : ℕ}
    (hV2 : 2 ≤ P_free.card)
    (hcov : ∀ p ∈ P_free, ∀ q ∈ P_free, p ≠ q → ∃ u ∈ B, inc p u ∧ inc q u)
    (hcap : ∀ u ∈ B, (P_free.filter fun p ↦ inc p u).card ≤ K) :
    let J := Nat.log 2 K + 1
    ∃ j ∈ Finset.Ico 1 J,
      let U := B.filter fun u ↦ 2 ^ j ≤ (P_free.filter fun p ↦ inc p u).card ∧
        (P_free.filter fun p ↦ inc p u).card < 2 ^ (j + 1)
      1 ≤ U.card ∧ 2 ^ j ≤ K ∧
        P_free.card * (P_free.card - 1) ≤ 4 * J * U.card * (2 ^ j) ^ 2 := by
  dsimp only
  let deg : ℕ × ℕ → ℕ := fun u ↦ (P_free.filter fun p ↦ inc p u).card
  set J := Nat.log 2 K + 1
  have hsub_pairs : P_free.offDiag ⊆ B.biUnion fun u ↦ (P_free.filter fun p ↦ inc p u).offDiag :=
    fun pq hpq ↦ by
      rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
      obtain ⟨u, hu, hpu, hqu⟩ := hcov pq.1 hp pq.2 hq hne
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨hp, hpu⟩, Finset.mem_filter.mpr ⟨hq, hqu⟩, hne⟩⟩
  have hpairs : P_free.card * (P_free.card - 1) ≤ ∑ u ∈ B, deg u * (deg u - 1) := by
    rw [show P_free.card * (P_free.card - 1) = P_free.offDiag.card by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]]
    refine (Finset.card_le_card hsub_pairs).trans (Finset.card_biUnion_le.trans_eq ?_)
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hK2 : 2 ≤ K := by
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P_free.card)
    obtain ⟨u, hu, hpu, hqu⟩ := hcov p hp q hq hne
    have h2 : 2 ≤ deg u := Finset.one_lt_card.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp, hpu⟩, q, Finset.mem_filter.mpr ⟨hq, hqu⟩, hne⟩
    exact h2.trans (hcap u hu)
  have hJ_ge2 : 2 ≤ J := by
    have : 1 ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ K)
    omega
  set B2 := B.filter fun u ↦ 2 ≤ deg u
  have hB2_sum : ∑ u ∈ B, deg u * (deg u - 1) = ∑ u ∈ B2, deg u * (deg u - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not B (fun u ↦ 2 ≤ deg u)]
    have h0 : ∑ u ∈ B.filter (fun u ↦ ¬ 2 ≤ deg u), deg u * (deg u - 1) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hlt : deg u ≤ 1 := by have := (Finset.mem_filter.mp hu).2; omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h | h <;> simp [h]
    rw [h0, add_zero]
  let shell : ℕ → Finset (ℕ × ℕ) := fun j ↦ B.filter fun u ↦ 2 ^ j ≤ deg u ∧ deg u < 2 ^ (j + 1)
  have hfib : ∑ u ∈ B2, deg u * (deg u - 1) =
      ∑ j ∈ Finset.Ico 1 J, ∑ u ∈ shell j, deg u * (deg u - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := B2) (t := Finset.Ico 1 J)
      (g := fun u ↦ Nat.log 2 (deg u))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      congr 1; ext u
      simp only [B2, shell, Finset.mem_filter]
      rcases Finset.mem_Ico.mp hj with ⟨hj1, _⟩
      constructor
      · rintro ⟨⟨huB, h2⟩, rfl⟩
        exact ⟨huB, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩
      · rintro ⟨huB, hlo, hhi⟩
        have h2j : 2 ≤ 2 ^ j := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
        refine ⟨⟨huB, h2j.trans hlo⟩, ?_⟩
        have hge : j ≤ Nat.log 2 (deg u) := Nat.le_log_of_pow_le (by decide) hlo
        have hlt : Nat.log 2 (deg u) < j + 1 := Nat.log_lt_of_lt_pow (by omega) hhi
        omega
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huB, h2⟩
      exact Finset.mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ deg u),
        Nat.lt_succ_of_le (Nat.log_mono_right (hcap u huB))⟩
  have hne : (Finset.Ico 1 J).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Ico 1 J)
    (fun j ↦ ∑ u ∈ shell j, deg u * (deg u - 1)) hne
  have hsum_le : ∑ j' ∈ Finset.Ico 1 J, ∑ u ∈ shell j', deg u * (deg u - 1) ≤
      J * ∑ u ∈ shell j, deg u * (deg u - 1) := by
    calc ∑ j' ∈ Finset.Ico 1 J, ∑ u ∈ shell j', deg u * (deg u - 1)
        ≤ ∑ _j' ∈ Finset.Ico 1 J, ∑ u ∈ shell j, deg u * (deg u - 1) :=
          Finset.sum_le_sum hmax
      _ = (Finset.Ico 1 J).card * ∑ u ∈ shell j, deg u * (deg u - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ J * ∑ u ∈ shell j, deg u * (deg u - 1) :=
          Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; omega)
  have hshell_le : ∑ u ∈ shell j, deg u * (deg u - 1) ≤ (shell j).card * (4 * (2 ^ j) ^ 2) := by
    calc ∑ u ∈ shell j, deg u * (deg u - 1)
        ≤ ∑ _u ∈ shell j, 4 * (2 ^ j) ^ 2 := Finset.sum_le_sum fun u hu ↦ by
          have hhi : deg u ≤ 2 * 2 ^ j := by
            have := (Finset.mem_filter.mp hu).2.2; rw [pow_succ'] at this; omega
          have h1 : deg u * (deg u - 1) ≤ (2 * 2 ^ j) * (2 * 2 ^ j) :=
            Nat.mul_le_mul hhi ((Nat.sub_le _ _).trans hhi)
          linarith [show (2 * 2 ^ j) * (2 * 2 ^ j) = 4 * (2 ^ j) ^ 2 by ring]
      _ = (shell j).card * (4 * (2 ^ j) ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hpairs_j : P_free.card * (P_free.card - 1) ≤ 4 * J * (shell j).card * (2 ^ j) ^ 2 := by
    have htot := hpairs.trans (hB2_sum ▸ hfib ▸ hsum_le)
    have hmul := Nat.mul_le_mul_left J hshell_le
    linarith [show J * ((shell j).card * (4 * (2 ^ j) ^ 2)) =
      4 * J * (shell j).card * (2 ^ j) ^ 2 by ring]
  have hshell_pos : 1 ≤ (shell j).card := by
    by_contra h0
    have h0' : (shell j).card = 0 := by omega
    rw [h0'] at hpairs_j
    have : 2 ≤ P_free.card * (P_free.card - 1) := by
      have : 1 ≤ P_free.card - 1 := by omega
      nlinarith
    omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hshell_pos
  have hD_le : 2 ^ j ≤ K := (Finset.mem_filter.mp hu₀).2.1.trans
    (hcap u₀ (Finset.mem_filter.mp hu₀).1)
  exact ⟨j, hj, hshell_pos, hD_le, hpairs_j⟩

private theorem three_branch_contradiction {n : ℕ} {η ε V' M D R J : ℝ}
    (hη : 0 < η) (hn4 : 4 ≤ n)
    (hM_pos : 0 < M) (hD_pos : 0 < D) (hR_pos : 0 < R) (hV_pos : 0 < V')
    (hV_lo : (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) ≤ V')
    (hV_hi : V' ≤ (n : ℝ) ^ ((1 : ℝ) / 2))
    (hR_hi : R ≤ 50 * (n : ℝ) ^ ((1 : ℝ) / 6 - ε))
    (hR_le_n : R ≤ (n : ℝ))
    (hJ_hi : J ≤ 3 * Real.log (n : ℝ))
    (hpair : V' ^ 2 ≤ 8 * J * M * D ^ 2)
    (hinc : M * D ≤ V' * R)
    (hk23 : M ^ 3 * D ^ 3 ≤ 8 * V' ^ 2 *
      (M ^ 3 + 65536 * R * (M ^ 2 * (1 + Real.log R) + M * (min R M) ^ 2)))
    (hc1 : (Real.log (n : ℝ)) ^ 9 < ((η ^ 2 / 4800) ^ 3 / 24) * (n : ℝ) ^ (3 * ε))
    (hc2 : (Real.log (n : ℝ)) ^ 5 <
      ((η ^ 2 / 4800) / (28800 * 131072)) * (n : ℝ) ^ ((1 : ℝ) / 6 + 2 * ε))
    (hc3 : (Real.log (n : ℝ)) ^ 4 <
      ((η ^ 2 / 4800) / (1440000 * 131072)) * (n : ℝ) ^ (3 * ε)) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    exact (Real.log_le_log (Real.exp_pos 1) he).trans' (by rw [Real.log_exp])
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hMD2_nn : 0 ≤ M * D ^ 2 := by positivity
  have hJ_pos : 0 < J := by
    by_contra hle; push Not at hle
    have hmul : 8 * J * (M * D ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hMD2_nn
    have hV2 : 0 < V' ^ 2 := sq_pos_of_pos hV_pos
    linarith [show 8 * J * M * D ^ 2 = 8 * J * (M * D ^ 2) by ring]
  have hMD_hi : M * D ≤ 50 * (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := by
    calc M * D ≤ V' * R := hinc
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (50 * (n : ℝ) ^ ((1 : ℝ) / 6 - ε)) :=
          mul_le_mul hV_hi hR_hi hR_pos.le (by positivity)
      _ = 50 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 6 - ε)) := by ring
      _ = 50 * (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hMD2_lo : (η ^ 2 / 96) * (n : ℝ) / Real.log (n : ℝ) ^ 3 ≤ M * D ^ 2 := by
    have hsqn : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hV2 : (η ^ 2 / 4) * (n : ℝ) / Real.log (n : ℝ) ^ 2 ≤ V' ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hV_lo 2
      rw [div_pow, mul_pow, hsqn] at hsq
      linarith [show (η / 2) ^ 2 * (n : ℝ) / Real.log (n : ℝ) ^ 2 =
        (η ^ 2 / 4) * (n : ℝ) / Real.log (n : ℝ) ^ 2 by ring]
    have h1 : (η ^ 2 / 4) * (n : ℝ) / Real.log (n : ℝ) ^ 2 ≤
        24 * Real.log (n : ℝ) * (M * D ^ 2) := by
      have hJmul := mul_le_mul_of_nonneg_right (show 8 * J ≤ 24 * Real.log (n : ℝ) by linarith)
        hMD2_nn
      linarith [show 8 * J * M * D ^ 2 = 8 * J * (M * D ^ 2) by ring]
    rw [div_le_iff₀ (pow_pos hlog_pos 3)]
    have h2 := (div_le_iff₀ (sq_pos_of_pos hlog_pos)).mp h1
    have h3 : 24 * Real.log (n : ℝ) * (M * D ^ 2) * Real.log (n : ℝ) ^ 2 =
        24 * (M * D ^ 2 * Real.log (n : ℝ) ^ 3) := by ring
    linarith
  have hD_lo : (η ^ 2 / 4800) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) / Real.log (n : ℝ) ^ 3 ≤ D := by
    have h1 : (η ^ 2 / 96) * (n : ℝ) / Real.log (n : ℝ) ^ 3 ≤
        50 * (n : ℝ) ^ ((2 : ℝ) / 3 - ε) * D := by
      have hmul := mul_le_mul_of_nonneg_right hMD_hi hD_pos.le
      linarith [show M * D ^ 2 = (M * D) * D by ring]
    have hpos50 : 0 < 50 * (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := by positivity
    rw [← div_le_iff₀' hpos50] at h1
    refine (le_of_eq ?_).trans h1
    have hpow : (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3 - ε) = (n : ℝ) ^ ((1 : ℝ) / 3 + ε) := by
      calc (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3 - ε)
          = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) - ((2 : ℝ) / 3 - ε)) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ ((1 : ℝ) / 3 + ε) := by congr 1; ring
    rw [← hpow]
    have hne : (n : ℝ) ^ ((2 : ℝ) / 3 - ε) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hne, hlog_pos.ne']; ring
  set C₀ : ℝ := 131072
  have hlogR : 1 + Real.log R ≤ 2 * Real.log (n : ℝ) := by
    have := Real.log_le_log hR_pos hR_le_n
    linarith
  have hk23_clean : M ^ 3 * D ^ 3 ≤ 8 * V' ^ 2 * M ^ 3 +
      8 * C₀ * V' ^ 2 * R * M ^ 2 * Real.log (n : ℝ) +
      8 * C₀ * V' ^ 2 * R * M * (min R M) ^ 2 := by
    have h1 : 65536 * R * (M ^ 2 * (1 + Real.log R)) ≤ C₀ * R * M ^ 2 * Real.log (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlogR (show 0 ≤ 65536 * R * M ^ 2 by positivity)
      dsimp only [C₀]; linarith
    have h2 : 65536 * R * (M * (min R M) ^ 2) ≤ C₀ * R * M * (min R M) ^ 2 := by
      have hnn : 0 ≤ R * M * (min R M) ^ 2 := by positivity
      dsimp only [C₀]; linarith
    have hinner : M ^ 3 + 65536 * R * (M ^ 2 * (1 + Real.log R) + M * (min R M) ^ 2) ≤
        M ^ 3 + C₀ * R * M ^ 2 * Real.log (n : ℝ) + C₀ * R * M * (min R M) ^ 2 := by linarith
    have hstep := hk23.trans (mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 8 * V' ^ 2))
    linarith
  have h3way : M ^ 3 * D ^ 3 ≤ 24 * V' ^ 2 * M ^ 3 ∨
      M ^ 3 * D ^ 3 ≤ 24 * C₀ * V' ^ 2 * R * M ^ 2 * Real.log (n : ℝ) ∨
      M ^ 3 * D ^ 3 ≤ 24 * C₀ * V' ^ 2 * R * M * (min R M) ^ 2 := by
    by_contra hall; push Not at hall; linarith
  rcases h3way with hcase1 | hcase2 | hcase3
  · have hD3 : D ^ 3 ≤ 24 * V' ^ 2 :=
      le_of_mul_le_mul_left (by linarith : M ^ 3 * D ^ 3 ≤ M ^ 3 * (24 * V' ^ 2)) (pow_pos hM_pos 3)
    have hV2_le : V' ^ 2 ≤ (n : ℝ) := by
      have hsq := pow_le_pow_left₀ hV_pos.le hV_hi 2
      have hsqn : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rwa [hsqn] at hsq
    have hD3_lo : (η ^ 2 / 4800) ^ 3 * (n : ℝ) ^ (1 + 3 * ε) / Real.log (n : ℝ) ^ 9 ≤ D ^ 3 := by
      have hcube := pow_le_pow_left₀ (by positivity) hD_lo 3
      have hpn : ((n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ^ (3 : ℕ) = (n : ℝ) ^ (1 + 3 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1; push_cast; ring
      rw [div_pow, mul_pow, ← pow_mul, hpn] at hcube
      exact hcube
    have hcmp : (η ^ 2 / 4800) ^ 3 * (n : ℝ) ^ (1 + 3 * ε) / Real.log (n : ℝ) ^ 9 ≤ 24 * (n : ℝ) :=
      hD3_lo.trans (hD3.trans (by linarith))
    rw [div_le_iff₀ (pow_pos hlog_pos 9)] at hcmp
    rw [Real.rpow_add hn_pos, Real.rpow_one] at hcmp
    have hmul := mul_lt_mul_of_pos_left hc1 (show (0 : ℝ) < 24 * (n : ℝ) by positivity)
    have hsimp : 24 * (n : ℝ) * ((η ^ 2 / 4800) ^ 3 / 24 * (n : ℝ) ^ (3 * ε)) =
        (η ^ 2 / 4800) ^ 3 * ((n : ℝ) * (n : ℝ) ^ (3 * ε)) := by ring
    linarith
  · have hsub : M ^ 3 * D ^ 3 ≤ (192 * C₀ * J * R * Real.log (n : ℝ)) * (M ^ 3 * D ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hpair
        (show 0 ≤ 24 * C₀ * R * M ^ 2 * Real.log (n : ℝ) by positivity)
      linarith
    have hD_ub : D ≤ 192 * C₀ * J * R * Real.log (n : ℝ) :=
      le_of_mul_le_mul_right (by linarith : D * (M ^ 3 * D ^ 2) ≤
        (192 * C₀ * J * R * Real.log (n : ℝ)) * (M ^ 3 * D ^ 2)) (by positivity)
    have hRHS : 192 * C₀ * J * R * Real.log (n : ℝ) ≤
        28800 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 6 - ε) * Real.log (n : ℝ) ^ 2 := by
      have hJR : J * R ≤ (3 * Real.log (n : ℝ)) * (50 * (n : ℝ) ^ ((1 : ℝ) / 6 - ε)) :=
        mul_le_mul hJ_hi hR_hi hR_pos.le (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hJR (by positivity : (0 : ℝ) ≤ 192 * C₀)
      have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      linarith
    have hcmp := hD_lo.trans (hD_ub.trans hRHS)
    rw [div_le_iff₀ (pow_pos hlog_pos 3)] at hcmp
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 3 + ε) =
        (n : ℝ) ^ ((1 : ℝ) / 6 - ε) * (n : ℝ) ^ ((1 : ℝ) / 6 + 2 * ε) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hmul := mul_lt_mul_of_pos_left hc2
      (show (0 : ℝ) < 28800 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 6 - ε) by positivity)
    have hsimp : 28800 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 6 - ε) *
        (η ^ 2 / 4800 / (28800 * 131072) * (n : ℝ) ^ ((1 : ℝ) / 6 + 2 * ε)) =
        (η ^ 2 / 4800) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) := by
      rw [hpow]; dsimp only [C₀]; ring
    have hlog5 : 28800 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 6 - ε) * Real.log (n : ℝ) ^ 2 *
        Real.log (n : ℝ) ^ 3 =
        28800 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 6 - ε) * Real.log (n : ℝ) ^ 5 := by ring
    linarith
  · have hmin2 : (min R M) ^ 2 ≤ M * R := by
      have h1 : min R M ≤ R := min_le_left _ _
      have h2 : min R M ≤ M := min_le_right _ _
      have h0 : 0 ≤ min R M := le_min hR_pos.le hM_pos.le
      nlinarith
    have hsub : M ^ 3 * D ^ 3 ≤ (192 * C₀ * J * R ^ 2) * (M ^ 3 * D ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hpair
        (show 0 ≤ 24 * C₀ * R * M * (min R M) ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hmin2
        (show 0 ≤ 192 * C₀ * J * R * M ^ 2 * D ^ 2 by positivity)
      linarith
    have hD_ub : D ≤ 192 * C₀ * J * R ^ 2 :=
      le_of_mul_le_mul_right (by linarith : D * (M ^ 3 * D ^ 2) ≤
        (192 * C₀ * J * R ^ 2) * (M ^ 3 * D ^ 2)) (by positivity)
    have hR2 : R ^ 2 ≤ 2500 * (n : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) := by
      have hsq := pow_le_pow_left₀ hR_pos.le hR_hi 2
      have hpn : ((n : ℝ) ^ ((1 : ℝ) / 6 - ε)) ^ (2 : ℕ) = (n : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
      rw [mul_pow, hpn] at hsq; norm_num at hsq; exact hsq
    have hRHS : 192 * C₀ * J * R ^ 2 ≤
        1440000 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) * Real.log (n : ℝ) := by
      have hJR2 : J * R ^ 2 ≤ (3 * Real.log (n : ℝ)) * (2500 * (n : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε)) :=
        mul_le_mul hJ_hi hR2 (sq_nonneg R) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hJR2 (by positivity : (0 : ℝ) ≤ 192 * C₀)
      linarith
    have hcmp := hD_lo.trans (hD_ub.trans hRHS)
    rw [div_le_iff₀ (pow_pos hlog_pos 3)] at hcmp
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 3 + ε) =
        (n : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) * (n : ℝ) ^ (3 * ε) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hmul := mul_lt_mul_of_pos_left hc3
      (show (0 : ℝ) < 1440000 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) by positivity)
    have hsimp : 1440000 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) *
        (η ^ 2 / 4800 / (1440000 * 131072) * (n : ℝ) ^ (3 * ε)) =
        (η ^ 2 / 4800) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) := by
      rw [hpow]; dsimp only [C₀]; ring
    have hlog4 : 1440000 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) * Real.log (n : ℝ) *
        Real.log (n : ℝ) ^ 3 =
        1440000 * C₀ * (n : ℝ) ^ ((1 : ℝ) / 3 - 2 * ε) * Real.log (n : ℝ) ^ 4 := by ring
    linarith

private theorem nat_log_two_add_one_le_three_log {K n : ℕ}
    (hK : K ≠ 0) (hKn : K ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ)) :
    ((Nat.log 2 K + 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  have h2log : ((2 : ℝ) ^ (Nat.log 2 K)) ≤ (n : ℝ) := by
    have hnat : 2 ^ Nat.log 2 K ≤ n := (Nat.pow_log_le_self 2 hK).trans hKn
    exact_mod_cast hnat
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog_ineq : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 K)) h2log
    rwa [Real.log_pow] at h
  have hmul := mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg (Nat.log 2 K))
  rw [Nat.cast_add, Nat.cast_one]
  linarith

private theorem four_mul_le_mul_of_dyadic {n : ℕ} {η α V' M D J : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_pos : 0 < Real.log (n : ℝ))
    (hV_pos : 0 < V') (hD_pos : 0 < D) (hJ_pos : 0 < J)
    (hV_lo : (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) ≤ V')
    (hJ_hi : J ≤ 3 * Real.log (n : ℝ))
    (hD_hi : D ≤ 4 * (n : ℝ) ^ α / Real.log (n : ℝ))
    (hpair : V' ^ 2 ≤ 8 * J * M * D ^ 2)
    (havg_bd : Real.log (n : ℝ) ^ 1 < (η / 768) * (n : ℝ) ^ ((1 : ℝ) / 2 - α)) :
    4 * V' ≤ M * D := by
  rw [pow_one] at havg_bd
  have h8JD : 8 * J * D ≤ 96 * (n : ℝ) ^ α := by
    have h1 : J * D ≤ (3 * Real.log (n : ℝ)) * (4 * (n : ℝ) ^ α / Real.log (n : ℝ)) :=
      mul_le_mul hJ_hi hD_hi hD_pos.le (by positivity)
    rw [show (3 * Real.log (n : ℝ)) * (4 * (n : ℝ) ^ α / Real.log (n : ℝ)) =
      12 * (n : ℝ) ^ α by field_simp [hlog_pos.ne']; ring] at h1
    linarith
  have h4_le : 4 * (96 * (n : ℝ) ^ α) ≤ V' := by
    have h1 : 384 * (n : ℝ) ^ α * Real.log (n : ℝ) < (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hm := mul_lt_mul_of_pos_left havg_bd (show (0 : ℝ) < 384 * (n : ℝ) ^ α by positivity)
      rw [show 384 * (n : ℝ) ^ α * (η / 768 * (n : ℝ) ^ ((1 : ℝ) / 2 - α)) =
        (η / 2) * ((n : ℝ) ^ α * (n : ℝ) ^ ((1 : ℝ) / 2 - α)) by ring,
        ← Real.rpow_add hn_pos, add_sub_cancel] at hm
      exact hm
    have h2 : 384 * (n : ℝ) ^ α < (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) :=
      (lt_div_iff₀ hlog_pos).mpr h1
    linarith
  have hm1 := mul_le_mul_of_nonneg_left h8JD (show (0 : ℝ) ≤ 4 * V' by positivity)
  have hm2 := mul_le_mul_of_nonneg_left h4_le hV_pos.le
  have h1 : 4 * V' * (8 * J * D) ≤ V' ^ 2 := by
    linarith [show V' * (4 * (96 * (n : ℝ) ^ α)) = 4 * V' * (96 * (n : ℝ) ^ α) by ring,
      show V' * V' = V' ^ 2 by ring]
  have hmul : 4 * V' * (8 * J * D) ≤ (M * D) * (8 * J * D) := by
    linarith [show (M * D) * (8 * J * D) = 8 * J * M * D ^ 2 by ring]
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- **Super-Chebyshev refutation for non-heavy rank-2 divisor pairs across `0 < α < 1 / 2`**:
for every `η > 0`, `0 < α < 1 / 2`, and `2 * β < 2 / 3`, `NonHeavyRank2StrongDivisorConjecture`
is false (breaking strictly past the Chebyshev barrier `1 - α` across all `1 / 3 < α < 1 / 2`). -/
theorem not_nonHeavy_rank2_of_lt_half
    (η α β : ℝ) (hη : 0 < η) (hα₀ : 0 < α) (hα₂ : α < 1 / 2)
    (hβ : 2 * β < 2 / 3) :
    ¬ NonHeavyRank2StrongDivisorConjecture η α β := by
  set ε : ℝ := 2 / 3 - 2 * β
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hβ_lt_half : β < 1 / 2 := by linarith
  have hP_band := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num))
  have hP_cap := eventually_card_scaledPrimeBand_divisors_le
    (lam := 1 / 2) (θ := 1 / 2) (α := α) (C := 4) (by norm_num) (by norm_num) (by norm_num)
  have hV_ge2 := eventually_log_pow_lt_const_mul_rpow (k := 1) (γ := 1 / 2) (c := η / 4)
    (by positivity) (by norm_num)
  have havg_ev := eventually_log_pow_lt_const_mul_rpow (k := 1) (γ := 1 / 2 - α) (c := η / 768)
    (by positivity) (by linarith)
  have hK_le_n := eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := 1) (c := 1 / 4)
    (by norm_num) (by linarith)
  have hR_le_n := eventually_rpow_lt_const_mul_rpow (γ₁ := 1 / 6 - ε) (γ₂ := 1) (c := 1 / 50)
    (by norm_num) (by linarith)
  have hmaxL_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := β) (γ₂ := 1 / 2) (c := 1 / 2)
    (by norm_num) hβ_lt_half
  have hbox_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 / 3 - ε) (γ₂ := 1) (c := 1 / 8)
    (by norm_num) (by linarith)
  have hc1_ev := eventually_log_pow_lt_const_mul_rpow (k := 9) (γ := 3 * ε)
    (c := (η ^ 2 / 4800) ^ 3 / 24) (by positivity) (by positivity)
  have hc2_ev := eventually_log_pow_lt_const_mul_rpow (k := 5) (γ := 1 / 6 + 2 * ε)
    (c := (η ^ 2 / 4800) / (28800 * 131072)) (by positivity) (by positivity)
  have hc3_ev := eventually_log_pow_lt_const_mul_rpow (k := 4) (γ := 3 * ε)
    (c := (η ^ 2 / 4800) / (1440000 * 131072)) (by positivity) (by positivity)
  have hev := ((((((((((Filter.eventually_ge_atTop (4 : ℕ)).and hP_band).and hP_cap).and
    hV_ge2).and havg_ev).and (hK_le_n.and hR_le_n)).and (hmaxL_ev.and hbox_ev)).and
    hc1_ev).and hc2_ev).and hc3_ev)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  rintro ⟨_, _, _, hconj⟩
  obtain ⟨n, hn, p₁, p₂, hpair, hdens⟩ := hconj N₀
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn4, hPb⟩, hPc⟩, hV2ev⟩, havg_bd⟩, ⟨hKn, hRn⟩⟩, ⟨hmaxL_bd, hbox_bd⟩⟩,
    hc1⟩, hc2⟩, hc3⟩ := hN₀ n hn
  rcases hpair with ⟨_, _, _, _, _, _, hvS, _, hpS, hpT, hdiv⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    exact (Real.log_le_log (Real.exp_pos 1) he).trans' (by rw [Real.log_exp])
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set L₁ := p₁.bound + 1
  set L₂ := p₂.bound + 1
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  set c : ℤ := (p₁.start : ℤ) - (p₂.start : ℤ)
  set a₁ : ℤ := (p₁.step : ℤ)
  set a₂ : ℤ := -(p₂.step : ℤ)
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set P := scaledPrimeBand (1 / 2) (Real.sqrt (n : ℝ))
  set P_nc := (P.filter fun (p : ℕ) ↦ ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂)).filter
    fun (p : ℕ) ↦ IsNonCollinear (B.filter fun u ↦ (p : ℤ) ∣ f u)
  set p_min : ℕ := ⌊Real.sqrt (n : ℝ) / 2⌋₊ + 1
  set R : ℕ := 25 * (L₁ * L₂) / p_min
  set P_free := nonHeavyFreePrimes B f P_nc R
  have hPfree_sub_nc : P_free ⊆ P_nc := nonHeavyFreePrimes_subset B f P_nc R
  have hPnc_sub_P : P_nc ⊆ P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hPfree_sub_P : P_free ⊆ P := hPfree_sub_nc.trans hPnc_sub_P
  have hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ β := by
    simpa only [GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil, mul_one] using hpS
  have hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ β := by
    simpa only [GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil, mul_one] using hpT
  have hL_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 / 3 - ε) := by
    rw [Nat.cast_mul, show (2 : ℝ) / 3 - ε = β + β by dsimp only [ε]; ring, Real.rpow_add hn_pos]
    exact mul_le_mul hL₁_le hL₂_le (Nat.cast_nonneg _) (by positivity)
  have hpmin_gt : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) < (p_min : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.sqrt (n : ℝ) / 2)
    have h2 : (p_min : ℝ) = (⌊Real.sqrt (n : ℝ) / 2⌋₊ : ℝ) + 1 := by
      dsimp only [p_min]; rw [Nat.cast_add, Nat.cast_one]
    rw [h2, Real.sqrt_eq_rpow]; rw [Real.sqrt_eq_rpow] at h1; linarith
  have hP_ge : ∀ p ∈ P, p_min ≤ p := fun p hp ↦ by
    have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hhalf : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) / 2 := by ring
    dsimp only [p_min]; rw [← hhalf]; omega
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun _ hp ↦ mem_scaledPrimeBand_prime hp
  have hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂) := fun _ hp ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hP_card_lo : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) ≤ (P.card : ℝ) := by
    dsimp only [Function.comp_apply] at hPb
    have hP_eq : scaledPrimeBand (1 / 2) (Real.sqrt (n : ℝ)) = P := rfl
    rw [hP_eq, Real.log_sqrt hn_pos.le, Real.sqrt_eq_rpow] at hPb
    have heq : 1 / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (n : ℝ) / 2) =
        1 / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) := by field_simp; ring
    linarith
  have hV_lo : (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) ≤ (P_free.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hP_card_lo hη.le
    have h2 : η * (1 / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ)) =
        (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) := by ring
    have hdens' : η * (P.card : ℝ) ≤ (P_free.card : ℝ) := hdens
    linarith
  have hV_hi : (P_free.card : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : P_free.card ≤ ⌊Real.sqrt (n : ℝ)⌋₊ :=
      (Finset.card_le_card hPfree_sub_P).trans
        ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _))
    exact (Nat.cast_le.mpr h1).trans
      ((Nat.floor_le (Real.sqrt_nonneg _)).trans_eq (Real.sqrt_eq_rpow _))
  have hV2 : 2 ≤ P_free.card := by
    rw [pow_one] at hV2ev
    have hgt : (2 : ℝ) < (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) := by
      rw [lt_div_iff₀ hlog_pos]; linarith
    have : (2 : ℝ) < (P_free.card : ℝ) := hgt.trans_le hV_lo
    have hlt : 2 < P_free.card := by exact_mod_cast this
    omega
  have hf_mem : ∀ u ∈ B, f u ∈ { a : ℤ | ∃ s ∈ (GeneralizedAP.mk [p₁]).toFinset,
      ∃ t ∈ (GeneralizedAP.mk [p₂]).toFinset, a = (s : ℤ) - (t : ℤ) } := fun u hu ↦ by
    have hu1 := Finset.mem_range.mp (Finset.mem_product.mp hu).1
    have hu2 := Finset.mem_range.mp (Finset.mem_product.mp hu).2
    refine ⟨p₁.start + u.1 * p₁.step,
      GeneralizedAP.toFinset_singleton p₁ ▸ ArithProg.mem_toFinset.mpr ⟨u.1, by omega, rfl⟩,
      p₂.start + u.2 * p₂.step,
      GeneralizedAP.toFinset_singleton p₂ ▸ ArithProg.mem_toFinset.mpr ⟨u.2, by omega, rfl⟩, ?_⟩
    dsimp only [f, c, a₁, a₂]; push_cast; ring
  have hcov : ∀ p ∈ P_free, ∀ q ∈ P_free, p ≠ q →
      ∃ u ∈ B, (p : ℤ) ∣ f u ∧ (q : ℤ) ∣ f u := fun p hp q hq hne ↦ by
    have hpP := hPfree_sub_P hp; have hqP := hPfree_sub_P hq
    have hmul_le : p * q ≤ n := by
      have h1 : ((p * q : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul (mem_scaledPrimeBand_le (Real.sqrt_nonneg _) hpP)
          (mem_scaledPrimeBand_le (Real.sqrt_nonneg _) hqP)
          (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn_pos.le)
      exact_mod_cast h1
    have hmul_pos : 1 ≤ p * q := Nat.mul_pos (hP_prime p hpP).pos (hP_prime q hqP).pos
    obtain ⟨a, ⟨s, hs, t, ht, rfl⟩, hdvd⟩ := hdiv.2 (p * q) hmul_pos hmul_le
    rw [GeneralizedAP.toFinset_singleton] at hs ht
    obtain ⟨x, hx, rfl⟩ := ArithProg.mem_toFinset.mp hs
    obtain ⟨y, hy, rfl⟩ := ArithProg.mem_toFinset.mp ht
    have hfeq : f (x, y) = ((p₁.start + x * p₁.step : ℕ) : ℤ) - (p₂.start + y * p₂.step : ℕ) := by
      dsimp only [f, c, a₁, a₂]; push_cast; ring
    have huB : (x, y) ∈ B :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    rw [← hfeq, Nat.cast_mul] at hdvd
    exact ⟨(x, y), huB, dvd_trans (dvd_mul_right _ _) hdvd, dvd_trans (dvd_mul_left _ _) hdvd⟩
  set K : ℕ := ⌊4 * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  have hcap : ∀ u ∈ B, (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ K := fun u hu ↦ by
    have hpos : (0 : ℤ) < f u := hdiv.1 (f u) (hf_mem u hu)
    rcases hf_mem u hu with ⟨s, hs, t, _, hst⟩
    have hle_exp : ((f u).natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := by
      have hs_le := (hvS s hs).2
      have hnat : (f u).natAbs ≤ s := by omega
      exact (Nat.cast_le.mpr hnat).trans hs_le
    have hP_eq : P = scaledPrimeBand (1 / 2) ((n : ℝ) ^ ((1 : ℝ) / 2)) := by
      dsimp only [P]; rw [Real.sqrt_eq_rpow]
    have hsub : (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ⊆
        (scaledPrimeBand (1 / 2) ((n : ℝ) ^ ((1 : ℝ) / 2))).filter fun (p : ℕ) ↦
          p ∣ (f u).natAbs :=
      fun p hp ↦ Finset.mem_filter.mpr
        ⟨hP_eq ▸ hPfree_sub_P (Finset.mem_filter.mp hp).1,
          Int.ofNat_dvd_left.mp (Finset.mem_filter.mp hp).2⟩
    exact (Finset.card_le_card hsub).trans
      (hPc (f u).natAbs (Int.natAbs_pos.mpr (by omega)) hle_exp)
  have hdeg_nc : ∀ p ∈ P_nc, (B.filter fun u ↦ (p : ℤ) ∣ f u).card ≤ R := fun p hp ↦ by
    have hpP := hPnc_sub_P hp
    exact ((Nat.le_div_iff_mul_le (hP_prime p hpP).pos).mpr
      (noncollinear_card_mul_prime_le (by omega : 1 ≤ L₁) (by omega : 1 ≤ L₂)
        (hP_prime p hpP) (hP_not p hp) (Finset.mem_filter.mp hp).2)).trans
      (Nat.div_le_div_left (hP_ge p hpP) (by omega : 0 < p_min))
  have hR_pos_nat : 1 ≤ R := by
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P_free.card)
    obtain ⟨u, huB, hpu, _⟩ := hcov p hp q hq hne
    exact (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hpu⟩⟩).trans_le
      (hdeg_nc p (hPfree_sub_nc hp))
  have hR_hi : (R : ℝ) ≤ 50 * (n : ℝ) ^ ((1 : ℝ) / 6 - ε) := by
    have h1 : (R : ℝ) * (p_min : ℝ) ≤ 25 * ((L₁ * L₂ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self (25 * (L₁ * L₂)) p_min)
    have h2 : (R : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤ 25 * (n : ℝ) ^ (2 / 3 - ε) := by
      calc (R : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
          ≤ (R : ℝ) * (p_min : ℝ) :=
            mul_le_mul_of_nonneg_left hpmin_gt.le (Nat.cast_nonneg R)
        _ ≤ 25 * ((L₁ * L₂ : ℕ) : ℝ) := h1
        _ ≤ 25 * (n : ℝ) ^ (2 / 3 - ε) := by linarith
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    rw [← le_div_iff₀ hpos] at h2
    refine h2.trans (le_of_eq ?_)
    have hsub : (n : ℝ) ^ (2 / 3 - ε) / (n : ℝ) ^ ((1 : ℝ) / 2) =
        (n : ℝ) ^ ((1 : ℝ) / 6 - ε) := by
      rw [← Real.rpow_sub hn_pos]; congr 1; ring
    rw [← hsub]
    have hne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hne]; ring
  have hR_le_n : (R : ℝ) ≤ (n : ℝ) := by
    rw [Real.rpow_one] at hRn; linarith
  have hmaxL : max L₁ L₂ ≤ p_min := by
    have h1 : ((max L₁ L₂ : ℕ) : ℝ) < (p_min : ℝ) := by
      rw [Nat.cast_max]
      exact (max_le hL₁_le hL₂_le).trans_lt (hmaxL_bd.trans hpmin_gt)
    have h2 : max L₁ L₂ < p_min := by exact_mod_cast h1
    omega
  have hpmin_sq : 2 * (L₁ * L₂) < p_min ^ 2 := by
    rw [Real.rpow_one] at hbox_bd
    have h1 : (1 / 4 : ℝ) * (n : ℝ) < (p_min : ℝ) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hpmin_gt (by positivity) (by decide : 2 ≠ 0)
      have hsqn : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [mul_pow, hsqn] at hsq; norm_num at hsq; exact hsq
    have h2 : ((2 * (L₁ * L₂) : ℕ) : ℝ) < ((p_min ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; linarith
    exact_mod_cast h2
  obtain ⟨j, _, hU_pos, hD_le_K, hpair_nat⟩ :=
    exists_dyadic_pair_shell (B := B) (P_free := P_free)
      (fun (p : ℕ) (u : ℕ × ℕ) ↦ (p : ℤ) ∣ f u) hV2 hcov hcap
  set J : ℕ := Nat.log 2 K + 1
  set D : ℕ := 2 ^ j
  set U := B.filter fun u ↦ D ≤ (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ∧
    (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card < 2 ^ (j + 1)
  have hU_sub : U ⊆ B := Finset.filter_subset _ B
  have hK_le_R : (K : ℝ) ≤ 4 * (n : ℝ) ^ α / Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hK_le_n : K ≤ n := by
    rw [Real.rpow_one] at hKn
    have h1 : (K : ℝ) ≤ (n : ℝ) := by
      have hdiv : 4 * (n : ℝ) ^ α / Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ α :=
        div_le_self (by positivity) hlog_ge1
      linarith
    exact_mod_cast h1
  have hJ_hi : (J : ℝ) ≤ 3 * Real.log (n : ℝ) :=
    nat_log_two_add_one_le_three_log (by have := Nat.one_le_pow j 2 (by decide); omega)
      hK_le_n hlog_ge1
  have hpair_real : (P_free.card : ℝ) ^ 2 ≤ 8 * (J : ℝ) * (U.card : ℝ) * (D : ℝ) ^ 2 := by
    have h1 : ((P_free.card : ℝ) * ((P_free.card - 1 : ℕ) : ℝ)) ≤
        4 * (J : ℝ) * (U.card : ℝ) * (D : ℝ) ^ 2 := by exact_mod_cast hpair_nat
    have h2 : (P_free.card : ℝ) / 2 ≤ ((P_free.card - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ P_free.card), Nat.cast_one]
      have : (2 : ℝ) ≤ (P_free.card : ℝ) := by exact_mod_cast hV2
      linarith
    have h3 : (P_free.card : ℝ) ^ 2 / 2 ≤ (P_free.card : ℝ) * ((P_free.card - 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg P_free.card)
      linarith
    linarith
  have hS₁_ge : (U.card : ℝ) * (D : ℝ) ≤
      ∑ p ∈ P_free, ((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ) := by
    have hnat : U.card * D ≤ ∑ p ∈ P_free, (U.filter fun u ↦ (p : ℤ) ∣ f u).card := by
      have hswap : ∑ p ∈ P_free, (U.filter fun u ↦ (p : ℤ) ∣ f u).card =
          ∑ u ∈ U, (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      calc U.card * D = ∑ _u ∈ U, D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ U, (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card :=
            Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.1
    exact_mod_cast hnat
  have hS₁_le : ∑ p ∈ P_free, ((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ) ≤
      (P_free.card : ℝ) * (R : ℝ) := by
    have hnat : ∑ p ∈ P_free, (U.filter fun u ↦ (p : ℤ) ∣ f u).card ≤ P_free.card * R := by
      calc ∑ p ∈ P_free, (U.filter fun u ↦ (p : ℤ) ∣ f u).card
          ≤ ∑ _p ∈ P_free, R := Finset.sum_le_sum fun p hp ↦
            (Finset.card_le_card (Finset.filter_subset_filter _ hU_sub)).trans
              (hdeg_nc p (hPfree_sub_nc hp))
        _ = P_free.card * R := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  have hD_pos_nat : 1 ≤ D := Nat.one_le_pow j 2 (by decide)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hM_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU_pos
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos_nat
  have hV_pos : (0 : ℝ) < (P_free.card : ℝ) := by exact_mod_cast (by omega : 0 < P_free.card)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have havg : 4 * (P_free.card : ℝ) ≤
      ∑ p ∈ P_free, ((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ) :=
    (four_mul_le_mul_of_dyadic hn_pos hlog_pos hV_pos hD_pos hJ_pos hV_lo hJ_hi
      ((Nat.cast_le.mpr hD_le_K).trans hK_le_R) hpair_real havg_bd).trans hS₁_ge
  have hk23_raw := nonHeavy_k23_szemerediTrotter_bound (by omega : 1 ≤ L₁) (by omega : 1 ≤ L₂)
    hR_pos_nat (fun p hp ↦ hP_prime p (hPnc_sub_P hp)) (fun p hp ↦ hP_ge p (hPnc_sub_P hp))
    hP_not hmaxL hpmin_sq hdeg_nc hU_sub havg
  dsimp only at hk23_raw
  have hk23_MD : (U.card : ℝ) ^ 3 * (D : ℝ) ^ 3 ≤ 8 * (P_free.card : ℝ) ^ 2 *
      ((U.card : ℝ) ^ 3 +
        65536 * (R : ℝ) *
          ((U.card : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) +
            (U.card : ℝ) * (min (R : ℝ) (U.card : ℝ)) ^ 2)) := by
    have hcube := pow_le_pow_left₀ (mul_nonneg hM_pos.le hD_pos.le) hS₁_ge 3
    rw [mul_pow] at hcube
    have hmin_cast : ((min R U.card : ℕ) : ℝ) = min (R : ℝ) (U.card : ℝ) := Nat.cast_min R U.card
    rw [hmin_cast] at hk23_raw
    exact hcube.trans hk23_raw
  exact three_branch_contradiction hη hn4 hM_pos hD_pos hR_pos hV_pos
    hV_lo hV_hi hR_hi hR_le_n hJ_hi hpair_real (hS₁_ge.trans hS₁_le) hk23_MD hc1 hc2 hc3

/-- **Supercritical `PaperLib` Szemeredi-Trotter super-Chebyshev refutation**: across the entire
supercritical regime `1 / 3 < α < 1 / 2` and `2 * β < 2 / 3` (strictly beating the Chebyshev
barrier `2 * β < 1 - α`), no rank-2 strong divisor family can maintain a positive density `η > 0`
of non-heavy primes in `scaledPrimeBand (1 / 2) √n`. -/
theorem not_nonHeavy_rank2_above_third
    (η α β : ℝ) (hη : 0 < η) (hα₁ : 1 / 3 < α) (hα₂ : α < 1 / 2)
    (hβ : 2 * β < 2 / 3) :
    ¬ NonHeavyRank2StrongDivisorConjecture η α β :=
  not_nonHeavy_rank2_of_lt_half η α β hη (by linarith) hα₂ hβ

end Papers.rank2_umans_wang_refutation

end
