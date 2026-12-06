module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.HeavyLineRigidityAndBalancedBarrier
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic

import PaperLib.Combinatorics.Additive.SchoenBSG
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-Point Additive Energy and Balog-Szemeredi-Gowers Extraction at `(1 / 3, 1 / 3)`

This module formalizes Step 1 of the critical-point `(1 / 3, 1 / 3)` heavy-line rigidity
argument for non-heavy rank-2 divisor systems under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorems:

* `Papers.rank2_umans_wang_refutation.intPt`: canonical embedding `ℕ × ℕ → ℤ × ℤ`.
* `Papers.rank2_umans_wang_refutation.heavy_points_incidence_energy_lower_bound`: given a
  pair-covered non-heavy prime set `P_free` with per-prime cap `R` and per-point cap `K`, the
  heavy-point set `U = {u ∈ B | |P_free| ≤ 4 * R * deg(u)}` satisfies tight size bounds
  `|P_free|^2 / (2 * K^2) ≤ |U| ≤ 4 * R^2` and an explicit lower bound on the additive energy
  `E[U.image intPt]` via doubled-box lattice packing (`noncollinear_card_mul_prime_le`),
  fourth-power Holder, pairwise disjointness of non-collinear additive quadruples, and the
  cubic Szemeredi-Trotter rich-line moment bound (`sum_cube_pointCount_le_szemerediTrotter`).
* `Papers.rank2_umans_wang_refutation.exists_small_doubling_heavy_subset`: direct wrapper around
  Schoen's `K ^ 4` Balog-Szemeredi-Gowers theorem (`Finset.schoen_balog_szemeredi_gowers_add`)
  extracting a dense small-doubling subset `U' ⊆ U.image intPt`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped Affine BigOperators Pointwise Combinatorics.Additive

/-! ### 1. Integer Coordinate Embedding and Elementary Moment Helpers -/

/-- Canonical embedding of box lattice coordinates `ℕ × ℕ` into `ℤ × ℤ`. -/
@[expose] def intPt (u : ℕ × ℕ) : ℤ × ℤ :=
  ((u.1 : ℤ), (u.2 : ℤ))

/-- `intPt` is injective. -/
theorem intPt_injective : Function.Injective intPt := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 : (a₁ : ℤ) = (a₂ : ℤ) := congrArg Prod.fst h
  have h2 : (b₁ : ℤ) = (b₂ : ℤ) := congrArg Prod.snd h
  exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2)

private noncomputable def latPt' (u : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  AffineSubspace.gridPt u.1 u.2

private theorem latPt'_injective : Function.Injective latPt' := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h0 : (a₁ : ℝ) = (a₂ : ℝ) := by
    simpa [latPt'] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have h1 : (b₁ : ℝ) = (b₂ : ℝ) := by
    simpa [latPt'] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)

private theorem mem_line_latPt'_iff_det2_eq_zero {u₁ u₂ u : ℕ × ℕ} (hne : u₁ ≠ u₂) :
    latPt' u ∈ line[ℝ, latPt' u₁, latPt' u₂] ↔ det2 u₁ u₂ u = 0 := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair ℝ (latPt' u₁) (latPt' u₂)) (latPt' u),
    direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
  have h0 : ∀ v : ℕ × ℕ, latPt' v 0 = (v.1 : ℝ) := fun v ↦
    AffineSubspace.gridPt_apply_zero v.1 v.2
  have h1 : ∀ v : ℕ × ℕ, latPt' v 1 = (v.2 : ℝ) := fun v ↦
    AffineSubspace.gridPt_apply_one v.1 v.2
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
      · change (((u.1 : ℝ) - u₁.1) / ((u₁.1 : ℝ) - u₂.1)) * (latPt' u₁ 0 - latPt' u₂ 0) =
          latPt' u 0 - latPt' u₁ 0
        rw [h0, h0, h0, div_mul_cancel₀ _ hx]
      · change (((u.1 : ℝ) - u₁.1) / ((u₁.1 : ℝ) - u₂.1)) * (latPt' u₁ 1 - latPt' u₂ 1) =
          latPt' u 1 - latPt' u₁ 1
        rw [h1, h1, h1, div_mul_eq_mul_div, div_eq_iff hx]; linarith
    · push Not at hx
      have hy : (u₁.2 : ℝ) - u₂.2 ≠ 0 := by
        intro h; apply hne
        exact Prod.ext (Nat.cast_injective (by linarith : (u₁.1 : ℝ) = u₂.1))
          (Nat.cast_injective (by linarith : (u₁.2 : ℝ) = u₂.2))
      refine ⟨((u.2 : ℝ) - u₁.2) / ((u₁.2 : ℝ) - u₂.2), ?_⟩
      ext k; fin_cases k
      · change (((u.2 : ℝ) - u₁.2) / ((u₁.2 : ℝ) - u₂.2)) * (latPt' u₁ 0 - latPt' u₂ 0) =
          latPt' u 0 - latPt' u₁ 0
        rw [h0, h0, h0, div_mul_eq_mul_div, div_eq_iff hy]; linarith
      · change (((u.2 : ℝ) - u₁.2) / ((u₁.2 : ℝ) - u₂.2)) * (latPt' u₁ 1 - latPt' u₂ 1) =
          latPt' u 1 - latPt' u₁ 1
        rw [h1, h1, h1, div_mul_cancel₀ _ hy]

private theorem onLine_iff_det2_eq_zero' {ℓ : (ℤ × ℤ) × ℤ} {u₁ u₂ u : ℕ × ℕ}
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

private theorem mem_onLinePrimes_of_two_dvd' {L₁ L₂ p_min p : ℕ} {c a₁ a₂ : ℤ} {P_nc : Finset ℕ}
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
    · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]) (le_max_left _ _)
    · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]) (le_max_right _ _)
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

private theorem pow_four_sum_le_card_cube_mul_sum_pow_four {α : Type*} (S : Finset α)
    (x : α → ℝ) :
    (∑ i ∈ S, x i) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ i ∈ S, x i ^ 4 := by
  have h1 : (∑ i ∈ S, x i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, x i ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) x
  have h2 : (∑ i ∈ S, x i ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, x i ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ x i ^ 2)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      show ∀ i, (x i ^ 2) ^ 2 = x i ^ 4 by intro i; ring] using h
  calc (∑ i ∈ S, x i) ^ 4
      = ((∑ i ∈ S, x i) ^ 2) ^ 2 := by ring
    _ ≤ ((S.card : ℝ) * ∑ i ∈ S, x i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (S.card : ℝ) ^ 2 * (∑ i ∈ S, x i ^ 2) ^ 2 := by ring
    _ ≤ (S.card : ℝ) ^ 2 * ((S.card : ℝ) * ∑ i ∈ S, x i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (S.card : ℝ) ^ 3 * ∑ i ∈ S, x i ^ 4 := by ring

/-! ### 2. Doubled-Box Sumset Bound for Each Non-Collinear Prime -/

private theorem card_add_self_intPt_slice_le {L₁ L₂ p_min R p : ℕ} {c a₁ a₂ : ℤ}
    {U : Finset (ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hR : 1 ≤ R)
    (hp_prime : Nat.Prime p) (hp_ge : p_min ≤ p)
    (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hR_diff : 25 * (L₁ * L₂) < (R + 1) * p_min)
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)))
    (hU : U ⊆ Finset.range L₁ ×ˢ Finset.range L₂) :
    let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
    let A := (U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt
    (A + A).card ≤ 8 * R := by
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  set B₂ := Finset.range (2 * L₁) ×ˢ Finset.range (2 * L₂)
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  let g : ℕ × ℕ → ℤ := fun w ↦ 2 * c + a₁ * (w.1 : ℤ) + a₂ * (w.2 : ℤ)
  set S_p := B.filter fun u ↦ (p : ℤ) ∣ f u
  set A_nat := U.filter fun u ↦ (p : ℤ) ∣ f u
  set A := A_nat.image intPt
  set G_p := B₂.filter fun w ↦ (p : ℤ) ∣ g w
  have hG_nc : IsNonCollinear G_p := by
    rcases hnc with ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hdet⟩
    have hmem : ∀ u ∈ S_p, (u.1 + u₁.1, u.2 + u₁.2) ∈ G_p := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huB, hdu⟩
      rcases Finset.mem_filter.mp hu₁ with ⟨hu₁B, hdu₁⟩
      have huB' := Finset.mem_product.mp huB
      have hu₁B' := Finset.mem_product.mp hu₁B
      have h1 := Finset.mem_range.mp huB'.1
      have h2 := Finset.mem_range.mp huB'.2
      have h1' := Finset.mem_range.mp hu₁B'.1
      have h2' := Finset.mem_range.mp hu₁B'.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
      have hgeq : g (u.1 + u₁.1, u.2 + u₁.2) = f u + f u₁ := by
        dsimp only [g, f]; push_cast; ring
      rw [hgeq]
      exact dvd_add hdu hdu₁
    refine ⟨(u₁.1 + u₁.1, u₁.2 + u₁.2), hmem u₁ hu₁,
      (u₂.1 + u₁.1, u₂.2 + u₁.2), hmem u₂ hu₂,
      (u₃.1 + u₁.1, u₃.2 + u₁.2), hmem u₃ hu₃, ?_⟩
    have hdeq : det2 (u₁.1 + u₁.1, u₁.2 + u₁.2) (u₂.1 + u₁.1, u₂.2 + u₁.2)
        (u₃.1 + u₁.1, u₃.2 + u₁.2) = det2 u₁ u₂ u₃ := by
      unfold det2; push_cast; ring
    rwa [hdeq]
  have hG_mul : G_p.card * p ≤ 25 * ((2 * L₁) * (2 * L₂)) :=
    noncollinear_card_mul_prime_le (by omega : 1 ≤ 2 * L₁) (by omega : 1 ≤ 2 * L₂)
      hp_prime hnot hG_nc
  have hA_sub : A + A ⊆ G_p.image intPt := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huU, hdu⟩
    rcases Finset.mem_filter.mp hv with ⟨hvU, hdv⟩
    have huB := Finset.mem_product.mp (hU huU)
    have hvB := Finset.mem_product.mp (hU hvU)
    have h1 := Finset.mem_range.mp huB.1
    have h2 := Finset.mem_range.mp huB.2
    have h3 := Finset.mem_range.mp hvB.1
    have h4 := Finset.mem_range.mp hvB.2
    refine Finset.mem_image.mpr ⟨(u.1 + v.1, u.2 + v.2), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      ?_⟩, ?_⟩
    · have hgeq : g (u.1 + v.1, u.2 + v.2) = f u + f v := by
        dsimp only [g, f]; push_cast; ring
      rw [hgeq]
      exact dvd_add hdu hdv
    · exact Prod.ext (by simp [intPt]) (by simp [intPt])
  have hcard_le : (A + A).card ≤ G_p.card :=
    (Finset.card_le_card hA_sub).trans Finset.card_image_le
  have hpmin_pos : 0 < p_min := by
    have : 0 < 25 * (L₁ * L₂) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    rcases Nat.eq_zero_or_pos p_min with h0 | hpos
    · rw [h0, mul_zero] at hR_diff; omega
    · exact hpos
  have hmul_pmin : (A + A).card * p_min < 4 * (R + 1) * p_min := by
    have h1 : (A + A).card * p_min ≤ G_p.card * p := Nat.mul_le_mul hcard_le hp_ge
    have h2 : 25 * ((2 * L₁) * (2 * L₂)) = 4 * (25 * (L₁ * L₂)) := by ring
    have h3 : 4 * (25 * (L₁ * L₂)) < 4 * ((R + 1) * p_min) :=
      Nat.mul_lt_mul_of_pos_left hR_diff (by decide)
    linarith
  have hlt : (A + A).card < 4 * (R + 1) :=
    Nat.lt_of_mul_lt_mul_right hmul_pmin
  omega

/-! ### 3. Collinear and Non-Collinear Quadruple Decomposition -/

private def addQuadNat (A : Finset (ℕ × ℕ)) : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦
    intPt q.1.1 + intPt q.1.2 = intPt q.2.1 + intPt q.2.2

private theorem card_addQuadNat_eq_addEnergy (A : Finset (ℕ × ℕ)) :
    (addQuadNat A).card = E[A.image intPt] := by
  rw [Finset.addEnergy_eq_card_filter]
  refine Finset.card_bij (fun q _ ↦ ((intPt q.1.1, intPt q.1.2), (intPt q.2.1, intPt q.2.2)))
    ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hmem, heq⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    rcases Finset.mem_product.mp h1 with ⟨hu1, hu2⟩
    rcases Finset.mem_product.mp h2 with ⟨hu3, hu4⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu1, Finset.mem_image_of_mem _ hu2⟩,
       Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu3, Finset.mem_image_of_mem _ hu4⟩⟩,
      heq⟩
  · intro q₁ _ q₂ _ heq
    exact Prod.ext
      (Prod.ext (intPt_injective (congrArg (Prod.fst ∘ Prod.fst) heq))
        (intPt_injective (congrArg (Prod.snd ∘ Prod.fst) heq)))
      (Prod.ext (intPt_injective (congrArg (Prod.fst ∘ Prod.snd) heq))
        (intPt_injective (congrArg (Prod.snd ∘ Prod.snd) heq)))
  · rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hmem, heq⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    rcases Finset.mem_product.mp h1 with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp h2 with ⟨hx3, hx4⟩
    rcases Finset.mem_image.mp hx1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨u₂, hu₂, rfl⟩
    rcases Finset.mem_image.mp hx3 with ⟨u₃, hu₃, rfl⟩
    rcases Finset.mem_image.mp hx4 with ⟨u₄, hu₄, rfl⟩
    exact ⟨((u₁, u₂), (u₃, u₄)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, Finset.mem_product.mpr ⟨hu₃, hu₄⟩⟩, heq⟩, rfl⟩

private theorem card_collinear_addQuadNat_le (A : Finset (ℕ × ℕ)) :
    ((addQuadNat A).filter fun q ↦ det2 q.1.1 q.1.2 q.2.1 = 0).card ≤
      3 * A.card ^ 2 +
        (((A ×ˢ A) ×ˢ A).filter fun t ↦
          t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧ det2 t.1.1 t.1.2 t.2 = 0).card := by
  set Qcol := (addQuadNat A).filter fun q ↦ det2 q.1.1 q.1.2 q.2.1 = 0
  set Tcol := ((A ×ˢ A) ×ˢ A).filter fun t ↦ det2 t.1.1 t.1.2 t.2 = 0
  have hinj : Set.InjOn (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      ((q.1.1, q.1.2), q.2.1)) (Qcol : Set _) := by
    intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    have h11 : q₁.1.1 = q₂.1.1 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).1
    have h12 : q₁.1.2 = q₂.1.2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).2
    have h21 : q₁.2.1 = q₂.2.1 := (Prod.ext_iff.mp heq).2
    have hs1 : intPt q₁.1.1 + intPt q₁.1.2 = intPt q₁.2.1 + intPt q₁.2.2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
    have hs2 : intPt q₂.1.1 + intPt q₂.1.2 = intPt q₂.2.1 + intPt q₂.2.2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
    rw [h11, h12, h21] at hs1
    have h22 : q₁.2.2 = q₂.2.2 := intPt_injective (add_left_cancel (hs1.symm.trans hs2))
    exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  have hQ_le_T : Qcol.card ≤ Tcol.card := by
    refine Finset.card_le_card_of_injOn (fun q ↦ ((q.1.1, q.1.2), q.2.1)) (fun q hq ↦ ?_) hinj
    rcases Finset.mem_filter.mp hq with ⟨hqA, hdet⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hqA).1 with ⟨h1, h2⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨h1, (Finset.mem_product.mp h2).1⟩, hdet⟩)
  set Tdist := ((A ×ˢ A) ×ˢ A).filter fun t ↦
    t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧ det2 t.1.1 t.1.2 t.2 = 0
  set Tdeg1 := ((A ×ˢ A) ×ˢ A).filter fun t ↦ t.1.1 = t.1.2
  set Tdeg2 := ((A ×ˢ A) ×ˢ A).filter fun t ↦ t.1.1 = t.2
  set Tdeg3 := ((A ×ˢ A) ×ˢ A).filter fun t ↦ t.1.2 = t.2
  have hsub : Tcol ⊆ Tdeg1 ∪ Tdeg2 ∪ Tdeg3 ∪ Tdist := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htA, hdet⟩
    by_cases h12 : t.1.1 = t.1.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨htA, h12⟩)))
    · by_cases h13 : t.1.1 = t.2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨htA, h13⟩)))
      · by_cases h23 : t.1.2 = t.2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨htA, h23⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htA, h12, h13, h23, hdet⟩)
  have hdeg1 : Tdeg1.card ≤ A.card ^ 2 := by
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun t ↦ (t.1.1, t.2)) (fun t ht ↦ ?_) ?_
    · rcases Finset.mem_product.mp (Finset.mem_filter.mp ht).1 with ⟨h1, hu3⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).1, hu3⟩)
    · intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      have h1 : t₁.1.1 = t₁.1.2 := (Finset.mem_filter.mp ht₁).2
      have h2 : t₂.1.1 = t₂.1.2 := (Finset.mem_filter.mp ht₂).2
      have ha : t₁.1.1 = t₂.1.1 := (Prod.ext_iff.mp heq).1
      have hc : t₁.2 = t₂.2 := (Prod.ext_iff.mp heq).2
      exact Prod.ext (Prod.ext ha (h1.symm.trans (ha.trans h2))) hc
  have hdeg2 : Tdeg2.card ≤ A.card ^ 2 := by
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun t ↦ (t.1.1, t.1.2)) (fun t ht ↦ ?_) ?_
    · exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁.1.1 = t₁.2 := (Finset.mem_filter.mp ht₁).2
      have h2 : t₂.1.1 = t₂.2 := (Finset.mem_filter.mp ht₂).2
      have ha : t₁.1.1 = t₂.1.1 := congrArg Prod.fst heq
      have hb : t₁.1.2 = t₂.1.2 := congrArg Prod.snd heq
      exact Prod.ext (Prod.ext ha hb) (h1.symm.trans (ha.trans h2))
  have hdeg3 : Tdeg3.card ≤ A.card ^ 2 := by
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun t ↦ (t.1.1, t.1.2)) (fun t ht ↦ ?_) ?_
    · exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁.1.2 = t₁.2 := (Finset.mem_filter.mp ht₁).2
      have h2 : t₂.1.2 = t₂.2 := (Finset.mem_filter.mp ht₂).2
      have ha : t₁.1.1 = t₂.1.1 := congrArg Prod.fst heq
      have hb : t₁.1.2 = t₂.1.2 := congrArg Prod.snd heq
      exact Prod.ext (Prod.ext ha hb) (h1.symm.trans (hb.trans h2))
  have hu : Tcol.card ≤ Tdeg1.card + Tdeg2.card + Tdeg3.card + Tdist.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  omega

private theorem sum_distinct_collinear_triples_le {L₁ L₂ p_min R : ℕ} {c a₁ a₂ : ℤ}
    {P_nc : Finset ℕ} {U : Finset (ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hmaxL : max L₁ L₂ ≤ p_min)
    (hdeg : ∀ p ∈ P_nc,
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))).card ≤ R)
    (hU : U ⊆ Finset.range L₁ ×ˢ Finset.range L₂) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
    let P_free := nonHeavyFreePrimes B f P_nc R
    ∑ p ∈ P_free,
      ((((U.filter fun u ↦ (p : ℤ) ∣ f u) ×ˢ (U.filter fun u ↦ (p : ℤ) ∣ f u)) ×ˢ
          (U.filter fun u ↦ (p : ℤ) ∣ f u)).filter fun t ↦
        t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧ det2 t.1.1 t.1.2 t.2 = 0).card ≤
      (3 * R + 1) * ∑ L ∈ richDeterminedLines (latPts U) 3 (min R U.card),
        L.pointCount (latPts U) ^ 3 := by
  classical
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
  set P_free := nonHeavyFreePrimes B f P_nc R
  set E := latPts U
  set Lines := richDeterminedLines E 3 (min R U.card)
  have hE_eq : E = U.image latPt' := by ext x; simp [E, latPts, latPt']
  set Tcol := (((U ×ˢ U) ×ˢ U).filter fun t ↦
    t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧ det2 t.1.1 t.1.2 t.2 = 0)
  have hswap : ∑ p ∈ P_free,
        ((((U.filter fun u ↦ (p : ℤ) ∣ f u) ×ˢ (U.filter fun u ↦ (p : ℤ) ∣ f u)) ×ˢ
            (U.filter fun u ↦ (p : ℤ) ∣ f u)).filter fun t ↦
          t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧ det2 t.1.1 t.1.2 t.2 = 0).card =
      ∑ t ∈ Tcol, (P_free.filter fun (p : ℕ) ↦
        (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2).card := by
    have hrew : ∀ p ∈ P_free,
        ((((U.filter fun u ↦ (p : ℤ) ∣ f u) ×ˢ (U.filter fun u ↦ (p : ℤ) ∣ f u)) ×ˢ
            (U.filter fun u ↦ (p : ℤ) ∣ f u)).filter fun t ↦
          t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧ det2 t.1.1 t.1.2 t.2 = 0) =
        Tcol.filter fun t ↦ (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2 := by
      intro p _
      ext ⟨⟨u₁, u₂⟩, u₃⟩
      simp only [Tcol, Finset.mem_filter, Finset.mem_product]
      tauto
    simp_rw [Finset.sum_congr rfl fun p hp ↦ congrArg Finset.card (hrew p hp), Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  set Tcol_pos := Tcol.filter fun t ↦
    ∃ p ∈ P_free, (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2
  have hcol_eq : ∑ t ∈ Tcol, (P_free.filter fun (p : ℕ) ↦
        (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2).card =
      ∑ t ∈ Tcol_pos, (P_free.filter fun (p : ℕ) ↦
        (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2).card := by
    refine (Finset.sum_subset (Finset.filter_subset _ Tcol) fun t ht hnot ↦ ?_).symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hdiv
    exact hnot (Finset.mem_filter.mpr ⟨ht, p, hp, hdiv⟩)
  rw [hcol_eq]
  have hcol_pt : ∀ t ∈ Tcol_pos, (P_free.filter fun (p : ℕ) ↦
      (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2).card ≤ 3 * R + 1 := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htT, p₀, hp₀, hd₀1, hd₀2, _⟩
    rcases Finset.mem_filter.mp htT with ⟨hprod, h12, _, _, _⟩
    have hu₁U := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).1
    have hu₂U := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).2
    have hpair_nc : ¬ IsNonCollinear ({t.1.1, t.1.2} : Finset (ℕ × ℕ)) := by
      rintro ⟨a, ha, b, hb, w, hw, hdet⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hw
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hw with rfl | rfl <;>
        exact hdet (by unfold det2; ring)
    obtain ⟨ℓ, hprim, hℓ⟩ := exists_collinear_line (by rw [Finset.card_pair h12]) hpair_nc
    have hℓ1 : onLine ℓ t.1.1 := hℓ t.1.1 (Finset.mem_insert_self _ _)
    have hℓ2 : onLine ℓ t.1.2 := hℓ t.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h2B : 2 ≤ (B.filter (onLine ℓ)).card := by
      refine (by rw [Finset.card_pair h12] : 2 ≤ ({t.1.1, t.1.2} : Finset (ℕ × ℕ)).card).trans
        (Finset.card_le_card fun v hv ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hU hu₁U, hℓ1⟩
      · exact Finset.mem_filter.mpr ⟨hU hu₂U, hℓ2⟩
    have hsub_on : (P_free.filter fun (p : ℕ) ↦
        (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2) ⊆ onLinePrimes B f P_nc ℓ := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpF, hd1, hd2, _⟩
      have hpnc := nonHeavyFreePrimes_subset B f P_nc R hpF
      exact mem_onLinePrimes_of_two_dvd' hL₁ hL₂ hprim hpnc (hP_prime p hpnc) (hP_ge p hpnc)
        hmaxL (hU hu₁U) (hU hu₂U) h12 hℓ1 hℓ2 hd1 hd2
    have hp₀_on : p₀ ∈ onLinePrimes B f P_nc ℓ := by
      have hp₀nc := nonHeavyFreePrimes_subset B f P_nc R hp₀
      exact mem_onLinePrimes_of_two_dvd' hL₁ hL₂ hprim hp₀nc (hP_prime p₀ hp₀nc) (hP_ge p₀ hp₀nc)
        hmaxL (hU hu₁U) (hU hu₂U) h12 hℓ1 hℓ2 hd₀1 hd₀2
    have hnot_heavy : (onLinePrimes B f P_nc ℓ).card ≤ 3 * R + 1 := by
      by_contra hgt
      exact (Finset.mem_filter.mp hp₀).2 ⟨ℓ, hprim, h2B, hp₀_on, by omega⟩
    exact (Finset.card_le_card hsub_on).trans hnot_heavy
  have h1 : ∑ t ∈ Tcol_pos, (P_free.filter fun (p : ℕ) ↦
      (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2).card ≤
      (3 * R + 1) * Tcol_pos.card := by
    calc ∑ t ∈ Tcol_pos, (P_free.filter fun (p : ℕ) ↦
          (p : ℤ) ∣ f t.1.1 ∧ (p : ℤ) ∣ f t.1.2 ∧ (p : ℤ) ∣ f t.2).card
        ≤ ∑ _t ∈ Tcol_pos, (3 * R + 1) := Finset.sum_le_sum hcol_pt
      _ = (3 * R + 1) * Tcol_pos.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : Tcol_pos.card ≤ ∑ L ∈ Lines, L.pointCount E ^ 3 := by
    let g : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun t ↦ line[ℝ, latPt' t.1.1, latPt' t.1.2]
    have hmaps : ∀ t ∈ Tcol_pos, g t ∈ Lines := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT, p₀, hp₀, hd₀1, hd₀2, _⟩
      rcases Finset.mem_filter.mp htT with ⟨hprod, h12, h13, h23, hdet⟩
      have hu₁U := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).1
      have hu₂U := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).2
      have hu₃U := (Finset.mem_product.mp hprod).2
      have hne12 : latPt' t.1.1 ≠ latPt' t.1.2 := fun h ↦ h12 (latPt'_injective h)
      have hne13 : latPt' t.1.1 ≠ latPt' t.2 := fun h ↦ h13 (latPt'_injective h)
      have hne23 : latPt' t.1.2 ≠ latPt' t.2 := fun h ↦ h23 (latPt'_injective h)
      have hmem1 : latPt' t.1.1 ∈ g t := left_mem_affineSpan_pair ℝ _ _
      have hmem2 : latPt' t.1.2 ∈ g t := right_mem_affineSpan_pair ℝ _ _
      have hmem3 : latPt' t.2 ∈ g t := (mem_line_latPt'_iff_det2_eq_zero h12).mpr hdet
      have hge3 : 3 ≤ (g t).pointCount E := by
        rw [AffineSubspace.pointCount_def]
        have htri : ({latPt' t.1.1, latPt' t.1.2, latPt' t.2} :
            Finset (EuclideanSpace ℝ (Fin 2))) ⊆ E.filter (· ∈ g t) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hE_eq ▸ Finset.mem_image_of_mem _ hu₁U, hmem1⟩
          · exact Finset.mem_filter.mpr ⟨hE_eq ▸ Finset.mem_image_of_mem _ hu₂U, hmem2⟩
          · exact Finset.mem_filter.mpr ⟨hE_eq ▸ Finset.mem_image_of_mem _ hu₃U, hmem3⟩
        have hcard3 : ({latPt' t.1.1, latPt' t.1.2, latPt' t.2} :
            Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
        exact hcard3 ▸ Finset.card_le_card htri
      have hdetL : g t ∈ AffineSubspace.determinedLines ℝ E := by
        rw [AffineSubspace.determinedLines_def, Finset.mem_image, hE_eq]
        exact ⟨(latPt' t.1.1, latPt' t.1.2), Finset.mem_offDiag.mpr
          ⟨Finset.mem_image_of_mem latPt' hu₁U, Finset.mem_image_of_mem latPt' hu₂U, hne12⟩, rfl⟩
      have hleU : (g t).pointCount E ≤ U.card := by
        have hE_card : E.card = U.card := by
          rw [hE_eq]; exact Finset.card_image_of_injective U latPt'_injective
        rw [AffineSubspace.pointCount_def]
        exact (Finset.card_filter_le _ _).trans_eq hE_card
      have hleR : (g t).pointCount E ≤ R := by
        rw [AffineSubspace.pointCount_def]
        have hpair_nc : ¬ IsNonCollinear ({t.1.1, t.1.2} : Finset (ℕ × ℕ)) := by
          rintro ⟨a, ha, b, hb, w, hw, hdet'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hw
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hw with rfl | rfl <;>
            exact hdet' (by unfold det2; ring)
        obtain ⟨ℓ, hprim, hℓ⟩ := exists_collinear_line (by rw [Finset.card_pair h12]) hpair_nc
        have hℓ1 : onLine ℓ t.1.1 := hℓ t.1.1 (Finset.mem_insert_self _ _)
        have hℓ2 : onLine ℓ t.1.2 :=
          hℓ t.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hp₀nc := nonHeavyFreePrimes_subset B f P_nc R hp₀
        have hp₀_on := mem_onLinePrimes_of_two_dvd' hL₁ hL₂ hprim hp₀nc (hP_prime p₀ hp₀nc)
          (hP_ge p₀ hp₀nc) hmaxL (hU hu₁U) (hU hu₂U) h12 hℓ1 hℓ2 hd₀1 hd₀2
        have hsub : E.filter (· ∈ g t) ⊆ (B.filter fun u ↦ (p₀ : ℤ) ∣ f u).image latPt' := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxE, hxL⟩
          rw [hE_eq] at hxE
          rcases Finset.mem_image.mp hxE with ⟨u, huU, rfl⟩
          have hdet_u : det2 t.1.1 t.1.2 u = 0 :=
            (mem_line_latPt'_iff_det2_eq_zero h12).mp hxL
          have hu_on : onLine ℓ u := (onLine_iff_det2_eq_zero' hprim h12 hℓ1 hℓ2).mpr hdet_u
          have hd_u : (p₀ : ℤ) ∣ f u :=
            (Finset.mem_filter.mp hp₀_on).2 u (Finset.mem_filter.mpr ⟨hU huU, hu_on⟩)
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hU huU, hd_u⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hdeg p₀ hp₀nc))
      exact Finset.mem_filter.mpr ⟨hdetL, hge3, le_min hleR hleU⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_le_sum fun L _ ↦ ?_
    have hcube : L.pointCount E ^ 3 =
        (((E.filter (· ∈ L)) ×ˢ (E.filter (· ∈ L))) ×ˢ (E.filter (· ∈ L))).card := by
      rw [AffineSubspace.pointCount_def]
      simp only [Finset.card_product]; ring
    rw [hcube]
    refine Finset.card_le_card_of_injOn (fun t ↦ ((latPt' t.1.1, latPt' t.1.2), latPt' t.2))
      ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htP, hgt⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp htP).1 with ⟨hprod, h12, _, _, hdet⟩
      have hu₁U := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).1
      have hu₂U := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).2
      have hu₃U := (Finset.mem_product.mp hprod).2
      have h1L : latPt' t.1.1 ∈ L := hgt ▸ left_mem_affineSpan_pair ℝ _ _
      have h2L : latPt' t.1.2 ∈ L := hgt ▸ right_mem_affineSpan_pair ℝ _ _
      have h3L : latPt' t.2 ∈ L := hgt ▸ (mem_line_latPt'_iff_det2_eq_zero h12).mpr hdet
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hE_eq ▸ Finset.mem_image_of_mem _ hu₁U, h1L⟩,
         Finset.mem_filter.mpr ⟨hE_eq ▸ Finset.mem_image_of_mem _ hu₂U, h2L⟩⟩,
        Finset.mem_filter.mpr ⟨hE_eq ▸ Finset.mem_image_of_mem _ hu₃U, h3L⟩⟩)
    · intro t₁ _ t₂ _ heq
      exact Prod.ext (Prod.ext (latPt'_injective (congrArg (Prod.fst ∘ Prod.fst) heq))
        (latPt'_injective (congrArg (Prod.snd ∘ Prod.fst) heq)))
        (latPt'_injective (congrArg Prod.snd heq))
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-! ### 4. Heavy-Point Set, Additive Energy Lower Bound, and Schoen BSG -/

/-- **Heavy-point incidence and additive-energy lower bound**: on a box `B = [0, L₁) × [0, L₂)`
with pair-covered non-heavy prime set `P_free` (`4 ≤ |P_free|`), per-prime incidence cap `R`,
per-point divisor cap `K`, and doubled-box divisor bound `25 * L₁ * L₂ < (R + 1) * p_min`,
the heavy-point set `U = {u ∈ B | |P_free| ≤ 4 * R * deg(u)}` satisfies
`|P_free|^2 / (2 * K^2) ≤ |U| ≤ 4 * R^2` and an explicit lower bound on `E[U.image intPt]`. -/
theorem heavy_points_incidence_energy_lower_bound {L₁ L₂ p_min R K : ℕ} {c a₁ a₂ : ℤ}
    {P_nc : Finset ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hP_nc : ∀ p ∈ P_nc, IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))))
    (hmaxL : max L₁ L₂ ≤ p_min) (hpmin_sq : 2 * (L₁ * L₂) < p_min ^ 2)
    (hR_diff : 25 * (L₁ * L₂) < (R + 1) * p_min)
    (hdeg : ∀ p ∈ P_nc,
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))).card ≤ R)
    (hV4 : 4 ≤ (nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R).card)
    (hcov : ∀ p ∈ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R,
      ∀ q ∈ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R,
      p ≠ q → ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (q : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)))
    (hcap : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      ((nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R).filter
        fun (p : ℕ) ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))).card ≤ K) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
    let P_free := nonHeavyFreePrimes B f P_nc R
    let U := B.filter fun u ↦
      P_free.card ≤ 4 * R * (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
    let U_Z := U.image intPt
    U ⊆ B ∧ U_Z.card = U.card ∧
      (P_free.card : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) ≤ (U.card : ℝ) ∧
      (U.card : ℝ) ≤ 4 * (R : ℝ) ^ 2 ∧
      (∀ u ∈ U, (P_free.card : ℝ) ≤
        4 * (R : ℝ) * ((P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card : ℝ)) ∧
      (P_free.card : ℝ) ^ 5 / (128 * (R : ℝ) * (K : ℝ) ^ 4) ≤
        (E[U_Z] : ℝ) + 3 * (R : ℝ) ^ 2 * (P_free.card : ℝ) +
          65536 * (R : ℝ) * ((U.card : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) +
            (U.card : ℝ) * (R : ℝ) ^ 2) := by
  classical
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
  set P_free := nonHeavyFreePrimes B f P_nc R
  let deg : ℕ × ℕ → ℕ := fun u ↦ (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
  set U := B.filter fun u ↦ P_free.card ≤ 4 * R * deg u
  set U_Z := U.image intPt
  have hPfree_sub : P_free ⊆ P_nc := nonHeavyFreePrimes_subset B f P_nc R
  have hU_sub : U ⊆ B := Finset.filter_subset _ B
  have hUZ_card : U_Z.card = U.card := Finset.card_image_of_injective U intPt_injective
  have hV_pos : (0 : ℝ) < (P_free.card : ℝ) := by exact_mod_cast (by omega : 0 < P_free.card)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  -- Total incidences on B are at most V' * R.
  have hinc_B : ∑ u ∈ B, deg u ≤ P_free.card * R := by
    have hswap : ∑ u ∈ B, deg u = ∑ p ∈ P_free, (B.filter fun u ↦ (p : ℤ) ∣ f u).card := by
      simp only [deg, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    calc ∑ p ∈ P_free, (B.filter fun u ↦ (p : ℤ) ∣ f u).card
        ≤ ∑ _p ∈ P_free, R := Finset.sum_le_sum fun p hp ↦ hdeg p (hPfree_sub hp)
      _ = P_free.card * R := by rw [Finset.sum_const, smul_eq_mul]
  -- Pair covering on B: V' * (V' - 1) ≤ ∑ u ∈ B, deg u * (deg u - 1).
  have hpairs_B : P_free.card * (P_free.card - 1) ≤ ∑ u ∈ B, deg u * (deg u - 1) := by
    have hsub : P_free.offDiag ⊆
        B.biUnion fun u ↦ (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).offDiag :=
      fun pq hpq ↦ by
        rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
        obtain ⟨u, hu, hpu, hqu⟩ := hcov pq.1 hp pq.2 hq hne
        exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_offDiag.mpr
          ⟨Finset.mem_filter.mpr ⟨hp, hpu⟩, Finset.mem_filter.mpr ⟨hq, hqu⟩, hne⟩⟩
    rw [show P_free.card * (P_free.card - 1) = P_free.offDiag.card by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  -- Pairs covered outside U are at most V'^2 / 4.
  set U_c := B.filter fun u ↦ ¬ P_free.card ≤ 4 * R * deg u
  have hUc_pairs : 4 * R * ∑ u ∈ U_c, deg u * (deg u - 1) ≤ P_free.card ^ 2 * R := by
    calc 4 * R * ∑ u ∈ U_c, deg u * (deg u - 1)
        = ∑ u ∈ U_c, 4 * R * (deg u * (deg u - 1)) := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ U_c, P_free.card * deg u := Finset.sum_le_sum fun u hu ↦ by
          have hlt : 4 * R * deg u < P_free.card := by
            have := (Finset.mem_filter.mp hu).2; omega
          have h1 : deg u - 1 ≤ deg u := Nat.sub_le _ _
          have h2 : 4 * R * (deg u * (deg u - 1)) ≤ (4 * R * deg u) * deg u := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_left _ h1
          exact h2.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hlt))
      _ = P_free.card * ∑ u ∈ U_c, deg u := (Finset.mul_sum _ _ _).symm
      _ ≤ P_free.card * ∑ u ∈ B, deg u :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ B))
      _ ≤ P_free.card * (P_free.card * R) := Nat.mul_le_mul_left _ hinc_B
      _ = P_free.card ^ 2 * R := by ring
  -- Heavy points cover at least V'^2 / 2 squared degree.
  have hU_deg2 : (P_free.card : ℝ) ^ 2 / 2 ≤ ∑ u ∈ U, (deg u : ℝ) ^ 2 := by
    have hsplit : ∑ u ∈ B, deg u * (deg u - 1) =
        ∑ u ∈ U, deg u * (deg u - 1) + ∑ u ∈ U_c, deg u * (deg u - 1) :=
      (Finset.sum_filter_add_sum_filter_not B _ _).symm
    have hUc_cast : (∑ u ∈ U_c, ((deg u * (deg u - 1) : ℕ) : ℝ)) ≤ (P_free.card : ℝ) ^ 2 / 4 := by
      have hR_real : 4 * (R : ℝ) * ∑ u ∈ U_c, ((deg u * (deg u - 1) : ℕ) : ℝ) ≤
          (P_free.card : ℝ) ^ 2 * (R : ℝ) := by
        have hnat : ((4 * R * ∑ u ∈ U_c, deg u * (deg u - 1) : ℕ) : ℝ) ≤
            ((P_free.card ^ 2 * R : ℕ) : ℝ) := by exact_mod_cast hUc_pairs
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
          Nat.cast_mul, Nat.cast_pow] at hnat
        exact hnat
      have : 4 * (R : ℝ) * ∑ u ∈ U_c, ((deg u * (deg u - 1) : ℕ) : ℝ) ≤
          4 * (R : ℝ) * ((P_free.card : ℝ) ^ 2 / 4) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have hB_real : (P_free.card : ℝ) * ((P_free.card : ℝ) - 1) ≤
        ∑ u ∈ U, ((deg u * (deg u - 1) : ℕ) : ℝ) +
          ∑ u ∈ U_c, ((deg u * (deg u - 1) : ℕ) : ℝ) := by
      have h1 : ((P_free.card * (P_free.card - 1) : ℕ) : ℝ) ≤
          ((∑ u ∈ U, deg u * (deg u - 1) + ∑ u ∈ U_c, deg u * (deg u - 1) : ℕ) : ℝ) := by
        exact_mod_cast (hsplit ▸ hpairs_B)
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ P_free.card), Nat.cast_one,
        Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at h1
      exact h1
    have hU_le_sq : ∑ u ∈ U, ((deg u * (deg u - 1) : ℕ) : ℝ) ≤ ∑ u ∈ U, (deg u : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have : deg u * (deg u - 1) ≤ deg u ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast this
    have hV4_r : (4 : ℝ) ≤ (P_free.card : ℝ) := by exact_mod_cast hV4
    have hV_sq : (3 / 4 : ℝ) * (P_free.card : ℝ) ^ 2 ≤
        (P_free.card : ℝ) * ((P_free.card : ℝ) - 1) := by nlinarith
    linarith
  -- Size lower and upper bounds for U, plus incidence sum lower bound.
  have hU_lo : (P_free.card : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) ≤ (U.card : ℝ) := by
    have hsum_le : ∑ u ∈ U, (deg u : ℝ) ^ 2 ≤ (U.card : ℝ) * (K : ℝ) ^ 2 := by
      calc ∑ u ∈ U, (deg u : ℝ) ^ 2
          ≤ ∑ _u ∈ U, (K : ℝ) ^ 2 := Finset.sum_le_sum fun u hu ↦
            pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (hcap u (hU_sub hu))) 2
        _ = (U.card : ℝ) * (K : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hU_hi : (U.card : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by
    have hnat : U.card * P_free.card ≤ 4 * R ^ 2 * P_free.card := by
      calc U.card * P_free.card
          = ∑ _u ∈ U, P_free.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ U, 4 * R * deg u := Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
        _ = 4 * R * ∑ u ∈ U, deg u := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * R * ∑ u ∈ B, deg u := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hU_sub)
        _ ≤ 4 * R * (P_free.card * R) := Nat.mul_le_mul_left _ hinc_B
        _ = 4 * R ^ 2 * P_free.card := by ring
    have hnat' : U.card ≤ 4 * R ^ 2 :=
      Nat.le_of_mul_le_mul_right hnat (by omega : 0 < P_free.card)
    exact_mod_cast hnat'
  have hU_deg_lo : ∀ u ∈ U, (P_free.card : ℝ) ≤ 4 * (R : ℝ) * (deg u : ℝ) := fun u hu ↦ by
    exact_mod_cast (Finset.mem_filter.mp hu).2
  set I_sum : ℝ := ∑ p ∈ P_free, ((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ)
  have hI_swap : I_sum = ∑ u ∈ U, (deg u : ℝ) := by
    have hnat : ∑ p ∈ P_free, (U.filter fun u ↦ (p : ℤ) ∣ f u).card = ∑ u ∈ U, deg u := by
      simp only [deg, Finset.card_filter]; exact Finset.sum_comm
    dsimp only [I_sum]
    rw [← Nat.cast_sum, ← Nat.cast_sum, hnat]
  have hI_lo : (P_free.card : ℝ) ^ 2 / (2 * (K : ℝ)) ≤ I_sum := by
    have hsum_le : ∑ u ∈ U, (deg u : ℝ) ^ 2 ≤ (K : ℝ) * ∑ u ∈ U, (deg u : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [sq, mul_comm (K : ℝ)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcap u (hU_sub hu))) (Nat.cast_nonneg _)
    rw [hI_swap, div_le_iff₀ (by positivity)]
    linarith
  -- Step 1b: Cauchy-Schwarz on each slice A_p and 4th-power Holder across P_free.
  have hE_sum_lo : (P_free.card : ℝ) ^ 5 / (128 * (R : ℝ) * (K : ℝ) ^ 4) ≤
      ∑ p ∈ P_free, (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ) := by
    have hcs_each : ∀ p ∈ P_free,
        ((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ) ^ 4 ≤
          8 * (R : ℝ) * (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ) := by
      intro p hp
      set Ap := U.filter fun u ↦ (p : ℤ) ∣ f u
      set ApZ := Ap.image intPt
      have hcard_eq : ApZ.card = Ap.card := Finset.card_image_of_injective Ap intPt_injective
      have hadd_le : (ApZ + ApZ).card ≤ 8 * R :=
        card_add_self_intPt_slice_le hL₁ hL₂ hR (hP_prime p (hPfree_sub hp))
          (hP_ge p (hPfree_sub hp)) (hP_not p (hPfree_sub hp)) hR_diff
          (hP_nc p (hPfree_sub hp)) hU_sub
      have hcs_nat : Ap.card ^ 4 ≤ (8 * R) * E[ApZ] := by
        have h1 := Finset.le_card_add_mul_addEnergy ApZ ApZ
        rw [hcard_eq] at h1
        calc Ap.card ^ 4 = Ap.card ^ 2 * Ap.card ^ 2 := by ring
          _ ≤ (ApZ + ApZ).card * E[ApZ] := h1
          _ ≤ (8 * R) * E[ApZ] := Nat.mul_le_mul_right _ hadd_le
      exact_mod_cast hcs_nat
    have hholder := pow_four_sum_le_card_cube_mul_sum_pow_four P_free
      (fun p ↦ ((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ))
    have hI4_le : I_sum ^ 4 ≤ 8 * (R : ℝ) * (P_free.card : ℝ) ^ 3 *
        ∑ p ∈ P_free, (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ) := by
      calc I_sum ^ 4
          ≤ (P_free.card : ℝ) ^ 3 *
              ∑ p ∈ P_free, ((U.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ) ^ 4 := hholder
        _ ≤ (P_free.card : ℝ) ^ 3 *
              ∑ p ∈ P_free, (8 * (R : ℝ) *
                (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcs_each) (by positivity)
        _ = 8 * (R : ℝ) * (P_free.card : ℝ) ^ 3 *
              ∑ p ∈ P_free, (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ) := by
            rw [← Finset.mul_sum]; ring
    have hI4_lo : (P_free.card : ℝ) ^ 8 / (16 * (K : ℝ) ^ 4) ≤ I_sum ^ 4 := by
      have hp4 := pow_le_pow_left₀ (by positivity) hI_lo 4
      rw [div_pow, mul_pow] at hp4
      have hsimp : ((P_free.card : ℝ) ^ 2) ^ 4 / (2 ^ 4 * (K : ℝ) ^ 4) =
          (P_free.card : ℝ) ^ 8 / (16 * (K : ℝ) ^ 4) := by ring
      linarith
    have hcomb : (P_free.card : ℝ) ^ 8 / (16 * (K : ℝ) ^ 4) ≤
        8 * (R : ℝ) * (P_free.card : ℝ) ^ 3 *
          ∑ p ∈ P_free, (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ) :=
      hI4_lo.trans hI4_le
    rw [div_le_iff₀ (by positivity)] at hcomb ⊢
    have hV3_pos : (0 : ℝ) < (P_free.card : ℝ) ^ 3 := pow_pos hV_pos 3
    refine le_of_mul_le_mul_right ?_ hV3_pos
    have hlhs : (P_free.card : ℝ) ^ 5 * (P_free.card : ℝ) ^ 3 = (P_free.card : ℝ) ^ 8 := by ring
    have hrhs : (∑ p ∈ P_free, (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ)) *
        (128 * (R : ℝ) * (K : ℝ) ^ 4) * (P_free.card : ℝ) ^ 3 =
        8 * (R : ℝ) * (P_free.card : ℝ) ^ 3 *
          (∑ p ∈ P_free, (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ)) *
          (16 * (K : ℝ) ^ 4) := by ring
    linarith
  -- Step 1c: Split each E[A_p] into non-collinear (disjoint across p) + collinear/degenerate.
  let Qnc : ℕ → Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) := fun p ↦
    (addQuadNat (U.filter fun u ↦ (p : ℤ) ∣ f u)).filter fun q ↦ det2 q.1.1 q.1.2 q.2.1 ≠ 0
  have hQnc_disj : (P_free : Set ℕ).PairwiseDisjoint Qnc := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    rcases Finset.mem_filter.mp hq₁ with ⟨hq₁A, hdet⟩
    rcases Finset.mem_filter.mp hq₂ with ⟨hq₂A, _⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq₁A).1 with ⟨h1a, h2a⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq₂A).1 with ⟨h1b, h2b⟩
    have hu1a := Finset.mem_filter.mp (Finset.mem_product.mp h1a).1
    have hu2a := Finset.mem_filter.mp (Finset.mem_product.mp h1a).2
    have hu3a := Finset.mem_filter.mp (Finset.mem_product.mp h2a).1
    have hu1b := Finset.mem_filter.mp (Finset.mem_product.mp h1b).1
    have hu2b := Finset.mem_filter.mp (Finset.mem_product.mp h1b).2
    have hu3b := Finset.mem_filter.mp (Finset.mem_product.mp h2b).1
    have hle1 := common_divisors_noncollinear_triple_le_one (c := c) (a₁ := a₁) (a₂ := a₂)
      hP_prime hP_ge hP_not hpmin_sq (hU_sub hu1a.1) (hU_sub hu2a.1) (hU_sub hu3a.1) hdet
    have hp₁m : p₁ ∈ P_nc.filter fun (p : ℕ) ↦
        (p : ℤ) ∣ f q.1.1 ∧ (p : ℤ) ∣ f q.1.2 ∧ (p : ℤ) ∣ f q.2.1 :=
      Finset.mem_filter.mpr ⟨hPfree_sub hp₁, hu1a.2, hu2a.2, hu3a.2⟩
    have hp₂m : p₂ ∈ P_nc.filter fun (p : ℕ) ↦
        (p : ℤ) ∣ f q.1.1 ∧ (p : ℤ) ∣ f q.1.2 ∧ (p : ℤ) ∣ f q.2.1 :=
      Finset.mem_filter.mpr ⟨hPfree_sub hp₂, hu1b.2, hu2b.2, hu3b.2⟩
    exact hne (Finset.card_le_one.mp hle1 p₁ hp₁m p₂ hp₂m)
  have hQnc_sub : P_free.biUnion Qnc ⊆ addQuadNat U := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨p, _, hqp⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hqp).1 with ⟨hmem, heq⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1,
        (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).1⟩,
       Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (Finset.mem_product.mp h2).1).1,
        (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).1⟩⟩, heq⟩
  have hQnc_sum_le : ∑ p ∈ P_free, (Qnc p).card ≤ E[U_Z] := by
    rw [← card_addQuadNat_eq_addEnergy U, ← Finset.card_biUnion hQnc_disj]
    exact Finset.card_le_card hQnc_sub
  -- Combine non-collinear, degenerate, and collinear terms.
  have hE_split : ∑ p ∈ P_free, E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] ≤
      E[U_Z] + 3 * R ^ 2 * P_free.card +
        (3 * R + 1) * ∑ L ∈ richDeterminedLines (latPts U) 3 (min R U.card),
          L.pointCount (latPts U) ^ 3 := by
    have hterm : ∀ p ∈ P_free,
        E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] ≤
          (Qnc p).card + 3 * (U.filter fun u ↦ (p : ℤ) ∣ f u).card ^ 2 +
            ((((U.filter fun u ↦ (p : ℤ) ∣ f u) ×ˢ (U.filter fun u ↦ (p : ℤ) ∣ f u)) ×ˢ
              (U.filter fun u ↦ (p : ℤ) ∣ f u)).filter fun t ↦
              t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧ det2 t.1.1 t.1.2 t.2 = 0).card := by
      intro p _
      set Ap := U.filter fun u ↦ (p : ℤ) ∣ f u
      rw [← card_addQuadNat_eq_addEnergy Ap]
      have hsp : (addQuadNat Ap).card =
          ((addQuadNat Ap).filter fun q ↦ det2 q.1.1 q.1.2 q.2.1 = 0).card +
          ((addQuadNat Ap).filter fun q ↦ ¬ det2 q.1.1 q.1.2 q.2.1 = 0).card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hcol := card_collinear_addQuadNat_le Ap
      have hnc_eq : (Qnc p).card =
          ((addQuadNat Ap).filter fun q ↦ ¬ det2 q.1.1 q.1.2 q.2.1 = 0).card := rfl
      omega
    have hdeg_sum : ∑ p ∈ P_free, 3 * (U.filter fun u ↦ (p : ℤ) ∣ f u).card ^ 2 ≤
        3 * R ^ 2 * P_free.card := by
      calc ∑ p ∈ P_free, 3 * (U.filter fun u ↦ (p : ℤ) ∣ f u).card ^ 2
          ≤ ∑ _p ∈ P_free, 3 * R ^ 2 := Finset.sum_le_sum fun p hp ↦
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
              ((Finset.card_le_card (Finset.filter_subset_filter _ hU_sub)).trans
                (hdeg p (hPfree_sub hp))) 2)
        _ = 3 * R ^ 2 * P_free.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcol_sum : ∑ p ∈ P_free,
        ((((U.filter fun u ↦ (p : ℤ) ∣ f u) ×ˢ (U.filter fun u ↦ (p : ℤ) ∣ f u)) ×ˢ
            (U.filter fun u ↦ (p : ℤ) ∣ f u)).filter fun t ↦
          t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧ det2 t.1.1 t.1.2 t.2 = 0).card ≤
        (3 * R + 1) * ∑ L ∈ richDeterminedLines (latPts U) 3 (min R U.card),
          L.pointCount (latPts U) ^ 3 :=
      sum_distinct_collinear_triples_le hL₁ hL₂ hP_prime hP_ge hmaxL hdeg hU_sub
    have hsum_all := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib] at hsum_all
    exact hsum_all.trans (Nat.add_le_add (Nat.add_le_add hQnc_sum_le hdeg_sum) hcol_sum)
  -- Bound the Szemeredi-Trotter cubic moment.
  have hST : ∑ L ∈ richDeterminedLines (latPts U) 3 (min R U.card),
      (L.pointCount (latPts U) : ℝ) ^ 3 ≤
      16384 * ((U.card : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) + (U.card : ℝ) * (R : ℝ) ^ 2) := by
    have hE_card : (latPts U).card = U.card := by
      have hE_eq : latPts U = U.image latPt' := by ext x; simp [latPts, latPt']
      rw [hE_eq]; exact Finset.card_image_of_injective U latPt'_injective
    by_cases h2 : 2 ≤ min R U.card
    · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      have hsub : richDeterminedLines (latPts U) 3 (min R U.card) ⊆
          richDeterminedLines (latPts U) 2 (min R U.card) := fun L hL ↦ by
        rcases Finset.mem_filter.mp hL with ⟨hdet, h3, hle⟩
        exact Finset.mem_filter.mpr ⟨hdet, by omega, hle⟩
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (sum_cube_pointCount_le_szemerediTrotter hdim (latPts U) h2)
      rw [hE_card] at h1
      have hmin_le : ((min R U.card : ℕ) : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast Nat.min_le_left R U.card
      have hlog_le : Real.log ((min R U.card : ℕ) : ℝ) ≤ Real.log (R : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < min R U.card)) hmin_le
      have hsq_le : ((min R U.card : ℕ) : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hmin_le 2
      have hU2 : 0 ≤ (U.card : ℝ) ^ 2 := sq_nonneg _
      have hU1 : 0 ≤ (U.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hemp : richDeterminedLines (latPts U) 3 (min R U.card) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun L hL ↦ by
          rcases Finset.mem_filter.mp hL with ⟨_, h3, hle⟩; omega
      rw [hemp, Finset.sum_empty]
      have hlogR : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
      positivity
  have hE_split_real : ∑ p ∈ P_free, (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ) ≤
      (E[U_Z] : ℝ) + 3 * (R : ℝ) ^ 2 * (P_free.card : ℝ) +
        65536 * (R : ℝ) * ((U.card : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) +
          (U.card : ℝ) * (R : ℝ) ^ 2) := by
    have hnat_r : ∑ p ∈ P_free, (E[(U.filter fun u ↦ (p : ℤ) ∣ f u).image intPt] : ℝ) ≤
        (E[U_Z] : ℝ) + 3 * (R : ℝ) ^ 2 * (P_free.card : ℝ) +
          ((3 * R + 1 : ℕ) : ℝ) *
            ∑ L ∈ richDeterminedLines (latPts U) 3 (min R U.card),
              (L.pointCount (latPts U) : ℝ) ^ 3 := by
      exact_mod_cast hE_split
    have h3R : ((3 * R + 1 : ℕ) : ℝ) ≤ 4 * (R : ℝ) := by
      have : 3 * R + 1 ≤ 4 * R := by omega
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ L ∈ richDeterminedLines (latPts U) 3 (min R U.card),
        (L.pointCount (latPts U) : ℝ) ^ 3 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hmul : ((3 * R + 1 : ℕ) : ℝ) *
          ∑ L ∈ richDeterminedLines (latPts U) 3 (min R U.card),
            (L.pointCount (latPts U) : ℝ) ^ 3 ≤
        4 * (R : ℝ) *
          (16384 * ((U.card : ℝ) ^ 2 * (1 + Real.log (R : ℝ)) + (U.card : ℝ) * (R : ℝ) ^ 2)) :=
      mul_le_mul h3R hST hsum_nn (by positivity)
    linarith
  exact ⟨hU_sub, hUZ_card, hU_lo, hU_hi, hU_deg_lo, hE_sum_lo.trans hE_split_real⟩

/-- **Schoen BSG extraction on `U_Z ⊆ ℤ × ℤ`**: if `U_Z` is nonempty and satisfies
`(#U_Z : ℝ) ^ 3 / K₀ ≤ (E[U_Z] : ℝ)` with `1 ≤ K₀`, then there exists `U' ⊆ U_Z` with
`(#U_Z : ℝ) / (4 * K₀) ≤ (#U' : ℝ)` and `(#(U' + U') : ℝ) ≤ (4096 * K₀ ^ 4) ^ 2 * (#U' : ℝ)`. -/
theorem exists_small_doubling_heavy_subset {U_Z : Finset (ℤ × ℤ)} {K₀ : ℝ}
    (hK₀ : 1 ≤ K₀) (hU_ne : U_Z.Nonempty) (hE : (U_Z.card : ℝ) ^ 3 / K₀ ≤ (E[U_Z] : ℝ)) :
    ∃ U' ⊆ U_Z,
      (U_Z.card : ℝ) / (4 * K₀) ≤ (U'.card : ℝ) ∧
      ((U' + U').card : ℝ) ≤ (4096 * K₀ ^ 4) ^ 2 * (U'.card : ℝ) :=
  Finset.schoen_balog_szemeredi_gowers_add hK₀ hU_ne hE

/-- **Szemeredi-Trotter bound on non-heavy free primes with a rich collinear subset**:
if every prime `p ∈ P_col ⊆ nonHeavyFreePrimes B f P_nc R` divides `f` on a collinear subset
`S ⊆ U` of size at least `T ≥ 2`, then
`|P_col| ≤ (3 * R + 1) * 4096 * (|U| ^ 2 / T ^ 3 + |U| / T)`. -/
theorem card_primes_with_collinear_subset_le_szemerediTrotter
    {L₁ L₂ p_min R T : ℕ} {c a₁ a₂ : ℤ} {P_nc P_col : Finset ℕ} {U : Finset (ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hT : 2 ≤ T)
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hmaxL : max L₁ L₂ ≤ p_min)
    (hU : U ⊆ Finset.range L₁ ×ˢ Finset.range L₂)
    (hP_col_sub : P_col ⊆ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R)
    (hcol : ∀ p ∈ P_col, ∃ S ⊆ U, T ≤ S.card ∧ ¬ IsNonCollinear S ∧
      ∀ u ∈ S, (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) :
    (P_col.card : ℝ) ≤
      (3 * (R : ℝ) + 1) * 4096 *
        ((U.card : ℝ) ^ 2 * ((T : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (T : ℝ)⁻¹) := by
  classical
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
  set E := latPts U
  have hE_eq : E = U.image latPt' := by ext x; simp [E, latPts, latPt']
  have hE_card : E.card = U.card := by
    rw [hE_eq]; exact Finset.card_image_of_injective U latPt'_injective
  have hdata : ∀ p ∈ P_col, ∃ S ⊆ U, ∃ ℓ : (ℤ × ℤ) × ℤ, ∃ u₁ ∈ S, ∃ u₂ ∈ S,
      T ≤ S.card ∧ ¬ IsNonCollinear S ∧ (∀ u ∈ S, (p : ℤ) ∣ f u) ∧
      IsPrimDir ℓ.1 ∧ (∀ u ∈ S, onLine ℓ u) ∧ u₁ ≠ u₂ := by
    intro p hp
    obtain ⟨S, hSU, hST, hSnc, hSdiv⟩ := hcol p hp
    have hS2 : 2 ≤ S.card := hT.trans hST
    obtain ⟨ℓ, hprim, hℓ⟩ := exists_collinear_line hS2 hSnc
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨S, hSU, ℓ, u₁, hu₁, u₂, hu₂, hST, hSnc, hSdiv, hprim, hℓ, hne⟩
  let g : ℕ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := fun p ↦
    if hp : p ∈ P_col then
      let h1 := hdata p hp
      let h2 := h1.choose_spec.2
      let h3 := h2.choose_spec
      let u₁ := h3.choose
      let h4 := h3.choose_spec.2
      let u₂ := h4.choose
      line[ℝ, latPt' u₁, latPt' u₂]
    else ⊥
  have hg_rich : ∀ p ∈ P_col, g p ∈ AffineSubspace.richLinesFinset ℝ E T := by
    intro p hp
    dsimp only [g]
    simp only [hp, ↓reduceDIte]
    set h1 := hdata p hp
    set S := h1.choose
    set hSU : S ⊆ U := h1.choose_spec.1
    set h2 := h1.choose_spec.2
    set h3 := h2.choose_spec
    set u₁ := h3.choose
    set hu₁ : u₁ ∈ S := h3.choose_spec.1
    set h4 := h3.choose_spec.2
    set u₂ := h4.choose
    set hu₂ : u₂ ∈ S := h4.choose_spec.1
    obtain ⟨hST, hSnc, _, _, _, hne⟩ := h4.choose_spec.2
    have hne' : latPt' u₁ ≠ latPt' u₂ := fun h ↦ hne (latPt'_injective h)
    have hdet_mem : line[ℝ, latPt' u₁, latPt' u₂] ∈ AffineSubspace.determinedLines ℝ E := by
      rw [AffineSubspace.determinedLines_def]
      have hm1 : latPt' u₁ ∈ E := by rw [hE_eq]; exact Finset.mem_image_of_mem _ (hSU hu₁)
      have hm2 : latPt' u₂ ∈ E := by rw [hE_eq]; exact Finset.mem_image_of_mem _ (hSU hu₂)
      exact Finset.mem_image.mpr ⟨(latPt' u₁, latPt' u₂),
        Finset.mem_offDiag.mpr ⟨hm1, hm2, hne'⟩, rfl⟩
    have hcnt : T ≤ (line[ℝ, latPt' u₁, latPt' u₂]).pointCount E := by
      rw [AffineSubspace.pointCount_def]
      have hsub : S.image latPt' ⊆ E.filter (· ∈ line[ℝ, latPt' u₁, latPt' u₂]) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, huS, rfl⟩
        have hmu : latPt' u ∈ E := by rw [hE_eq]; exact Finset.mem_image_of_mem _ (hSU huS)
        refine Finset.mem_filter.mpr ⟨hmu, ?_⟩
        rw [mem_line_latPt'_iff_det2_eq_zero hne]
        by_contra hnz
        exact hSnc ⟨u₁, hu₁, u₂, hu₂, u, huS, hnz⟩
      calc T ≤ S.card := hST
        _ = (S.image latPt').card := (Finset.card_image_of_injective S latPt'_injective).symm
        _ ≤ (E.filter (· ∈ line[ℝ, latPt' u₁, latPt' u₂])).card := Finset.card_le_card hsub
    rw [AffineSubspace.mem_determinedLines_iff] at hdet_mem
    exact (AffineSubspace.mem_richLinesFinset_iff ℝ E T _).mpr ⟨hdet_mem.1, hT.trans hcnt, hcnt⟩
  have hfiber : ∀ L ∈ P_col.image g, (P_col.filter fun p ↦ g p = L).card ≤ 3 * R + 1 := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨p₀, hp₀, rfl⟩
    set h1₀ := hdata p₀ hp₀
    set S₀ := h1₀.choose
    set hS₀U : S₀ ⊆ U := h1₀.choose_spec.1
    set h2₀ := h1₀.choose_spec.2
    set ℓ₀ := h2₀.choose
    set h3₀ := h2₀.choose_spec
    set u₁₀ := h3₀.choose
    set hu₁₀ : u₁₀ ∈ S₀ := h3₀.choose_spec.1
    set h4₀ := h3₀.choose_spec.2
    set u₂₀ := h4₀.choose
    set hu₂₀ : u₂₀ ∈ S₀ := h4₀.choose_spec.1
    obtain ⟨_, _, hS₀div, hprim₀, hℓ₀, hne₀⟩ := h4₀.choose_spec.2
    have hg₀ : g p₀ = line[ℝ, latPt' u₁₀, latPt' u₂₀] := by
      dsimp only [g]; simp only [hp₀, ↓reduceDIte]; rfl
    have h2B : 2 ≤ (B.filter (onLine ℓ₀)).card := by
      have hcp : 2 ≤ ({u₁₀, u₂₀} : Finset (ℕ × ℕ)).card := by rw [Finset.card_pair hne₀]
      refine hcp.trans (Finset.card_le_card fun v hv ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hU (hS₀U hu₁₀), hℓ₀ u₁₀ hu₁₀⟩
      · exact Finset.mem_filter.mpr ⟨hU (hS₀U hu₂₀), hℓ₀ u₂₀ hu₂₀⟩
    have hp₀_free := hP_col_sub hp₀
    have hp₀_nc := nonHeavyFreePrimes_subset B f P_nc R hp₀_free
    have hp₀_on : p₀ ∈ onLinePrimes B f P_nc ℓ₀ :=
      mem_onLinePrimes_of_two_dvd' hL₁ hL₂ hprim₀ hp₀_nc (hP_prime p₀ hp₀_nc) (hP_ge p₀ hp₀_nc)
        hmaxL (hU (hS₀U hu₁₀)) (hU (hS₀U hu₂₀)) hne₀ (hℓ₀ u₁₀ hu₁₀) (hℓ₀ u₂₀ hu₂₀)
        (hS₀div u₁₀ hu₁₀) (hS₀div u₂₀ hu₂₀)
    have hnot_heavy : (onLinePrimes B f P_nc ℓ₀).card ≤ 3 * R + 1 := by
      by_contra hgt
      have hflt := (Finset.mem_filter.mp hp₀_free).2
      exact hflt ⟨ℓ₀, hprim₀, h2B, hp₀_on, not_le.mp hgt⟩
    have hsub_on : P_col.filter (fun p ↦ g p = g p₀) ⊆ onLinePrimes B f P_nc ℓ₀ := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpC, hgeq⟩
      have hgp : g p = line[ℝ, latPt' u₁₀, latPt' u₂₀] := hgeq.trans hg₀
      dsimp only [g] at hgp
      simp only [hpC, ↓reduceDIte] at hgp
      set h1 := hdata p hpC
      set S := h1.choose
      set hSU : S ⊆ U := h1.choose_spec.1
      set h2 := h1.choose_spec.2
      set h3 := h2.choose_spec
      set u₁ := h3.choose
      set hu₁ : u₁ ∈ S := h3.choose_spec.1
      set h4 := h3.choose_spec.2
      set u₂ := h4.choose
      set hu₂ : u₂ ∈ S := h4.choose_spec.1
      obtain ⟨_, _, hSdiv, _, _, hne⟩ := h4.choose_spec.2
      have hmem1 : latPt' u₁ ∈ line[ℝ, latPt' u₁₀, latPt' u₂₀] := by
        rw [← hgp]; exact left_mem_affineSpan_pair ℝ _ _
      have hmem2 : latPt' u₂ ∈ line[ℝ, latPt' u₁₀, latPt' u₂₀] := by
        rw [← hgp]; exact right_mem_affineSpan_pair ℝ _ _
      have hdet1 : det2 u₁₀ u₂₀ u₁ = 0 := (mem_line_latPt'_iff_det2_eq_zero hne₀).mp hmem1
      have hdet2 : det2 u₁₀ u₂₀ u₂ = 0 := (mem_line_latPt'_iff_det2_eq_zero hne₀).mp hmem2
      have hon1 : onLine ℓ₀ u₁ := by
        by_contra hoff
        exact det2_ne_zero_of_not_onLine hne₀ (hℓ₀ u₁₀ hu₁₀) (hℓ₀ u₂₀ hu₂₀) hoff hdet1
      have hon2 : onLine ℓ₀ u₂ := by
        by_contra hoff
        exact det2_ne_zero_of_not_onLine hne₀ (hℓ₀ u₁₀ hu₁₀) (hℓ₀ u₂₀ hu₂₀) hoff hdet2
      have hp_nc := nonHeavyFreePrimes_subset B f P_nc R (hP_col_sub hpC)
      exact mem_onLinePrimes_of_two_dvd' hL₁ hL₂ hprim₀ hp_nc (hP_prime p hp_nc) (hP_ge p hp_nc)
        hmaxL (hU (hSU hu₁)) (hU (hSU hu₂)) hne hon1 hon2 (hSdiv u₁ hu₁) (hSdiv u₂ hu₂)
    exact (Finset.card_le_card hsub_on).trans hnot_heavy
  have hcard_nat : P_col.card ≤ (3 * R + 1) * (AffineSubspace.richLinesFinset ℝ E T).card := by
    calc P_col.card
        ≤ (3 * R + 1) * (P_col.image g).card :=
          Finset.card_le_mul_card_image P_col (3 * R + 1) hfiber
      _ ≤ (3 * R + 1) * (AffineSubspace.richLinesFinset ℝ E T).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.image_subset_iff.mpr hg_rich))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hst := AffineSubspace.card_richLinesFinset_le_szemerediTrotter hdim E hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hpow : (T : ℝ) ^ (-3 : ℝ) = ((T : ℝ) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTpos.le, Real.rpow_natCast]
  rw [hpow, hE_card] at hst
  have hcard_R : (P_col.card : ℝ) ≤
      (3 * (R : ℝ) + 1) * ((AffineSubspace.richLinesFinset ℝ E T).card : ℝ) := by
    exact_mod_cast hcard_nat
  calc (P_col.card : ℝ)
      ≤ (3 * (R : ℝ) + 1) * ((AffineSubspace.richLinesFinset ℝ E T).card : ℝ) := hcard_R
    _ ≤ (3 * (R : ℝ) + 1) *
          (4096 * ((U.card : ℝ) ^ 2 * ((T : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (T : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hst (by positivity)
    _ = (3 * (R : ℝ) + 1) * 4096 *
          ((U.card : ℝ) ^ 2 * ((T : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (T : ℝ)⁻¹) := by ring

end Papers.rank2_umans_wang_refutation

end
