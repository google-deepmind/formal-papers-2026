module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Papers.rank2_umans_wang_refutation.Rank2UmansWangRefutation
public import Papers.rank2_umans_wang_refutation.Rank3PlaneGeometry
public import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.SharpFiniteLatticePacking
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-3 Box Decomposition, 3-Coefficient Prime Bands, and `M₀` / `M₂_horiz` Packing

This internal helper module provides the structural decomposition, Rosser prime-band asymptotics,
and pure finite packing lemmas closing `M₀` (3D non-coplanar) and `M₂_horiz` (horizontal 2D slice)
for the 4-band sliced-2D to 3D-dual super-Chebyshev refutation:

* `Papers.rank2_umans_wang_refutation.gap_rank3_box_decomposition`: unifies all rank-3 GAP pairs
  `S.dim + T.dim ≤ 3` into an explicit 3D box `[0, L₁) × [0, L₂) × [0, L₃)` with
  `L₁ ≤ S.prodSize`, `L₂ ≤ T.prodSize`, `L₃ = gapRank2FiberCount S T`, and
  `L₁ * L₂ * L₃ = S.prodSize * T.prodSize`.
* `Papers.rank2_umans_wang_refutation.eventually_scaledPrimeBand_divisors_le_mul_exp`,
  `eventually_filtered3_band_card_bounds`, `eventually_log_divisor3_cap_le`: 3-coefficient Rosser
  prime-band bounds and divisor caps for multiples of `Real.exp (n ^ α)`.
* `Papers.rank2_umans_wang_refutation.branch_M0_packing_bound` (`M₀`, `r = 3` packing) and
  `branch_M2_horiz_packing_bound` (`M₂` horizontal 2D packing).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### 1. Unified Rank-3 Box Decomposition (`S.dim + T.dim ≤ 3`) -/

private theorem mem_toFinset_singleton_ap {p : ArithProg} {x : ℕ} :
    x ∈ (GeneralizedAP.mk [p]).toFinset ↔ ∃ j ≤ p.bound, x = p.start + j * p.step := by
  rw [GeneralizedAP.mem_toFinset_cons]
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    have hy0 : y = 0 := by simpa using hy
    obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp ha
    exact ⟨j, hj, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨p.start + j * p.step, ArithProg.mem_toFinset.mpr ⟨j, hj, rfl⟩, 0, by simp, by omega⟩

private theorem mem_toFinset_pair_ap {p₁ p₂ : ArithProg} {x : ℕ} :
    x ∈ (GeneralizedAP.mk [p₁, p₂]).toFinset ↔
      ∃ j₁ ≤ p₁.bound, ∃ j₂ ≤ p₂.bound, x = p₁.start + p₂.start + j₁ * p₁.step + j₂ * p₂.step := by
  rw [GeneralizedAP.mem_toFinset_cons]
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    obtain ⟨j₁, hj₁, rfl⟩ := ArithProg.mem_toFinset.mp ha
    obtain ⟨j₂, hj₂, rfl⟩ := mem_toFinset_singleton_ap.mp hy
    exact ⟨j₁, hj₁, j₂, hj₂, by omega⟩
  · rintro ⟨j₁, hj₁, j₂, hj₂, rfl⟩
    exact ⟨p₁.start + j₁ * p₁.step, ArithProg.mem_toFinset.mpr ⟨j₁, hj₁, rfl⟩,
      p₂.start + j₂ * p₂.step, mem_toFinset_singleton_ap.mpr ⟨j₂, hj₂, rfl⟩, by omega⟩

private theorem gapMaxSide_pair_ap (p₁ p₂ : ArithProg) :
    gapMaxSide (GeneralizedAP.mk [p₁, p₂]) = max (p₁.bound + 1) (p₂.bound + 1) := by
  simp only [gapMaxSide, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  rw [max_eq_left (by omega : 1 ≤ p₂.bound + 1)]

/-- Unified 3D box decomposition for every strong divisor pair `(S, T)` with `S.dim + T.dim ≤ 3`
(covering `(1, 1)`, `(2, 1)`, and `(1, 2)` simultaneously): yields positive box side lengths
`(L₁, L₂, L₃)` with `L₁ ≤ S.prodSize`, `L₂ ≤ T.prodSize`, `L₃ = gapRank2FiberCount S T`,
`L₁ * L₂ * L₃ = S.prodSize * T.prodSize`, nonzero bounded linear steps `(a₁, a₂, a₃)` with
`0 < a₁` and `a₂ < 0`, and an affine form `c + a₁ * u.1 + a₂ * u.2.1 + a₃ * u.2.2` taking values
in `(0, H]` on `box3 L₁ L₂ L₃` and representing every difference `(s : ℤ) - (t : ℤ)`. -/
theorem gap_rank3_box_decomposition {n H : ℕ} {α β δ : ℝ} {S T : GeneralizedAP}
    (hpair : IsStrongDivisorPair n α β δ S T)
    (hrank : S.dim + T.dim ≤ 3)
    (hH : ∀ s ∈ S.toFinset, s ≤ H)
    (hHstepS : ∀ p ∈ S.components, p.step ≤ H)
    (hHstepT : ∀ p ∈ T.components, p.step ≤ H) :
    ∃ (L₁ L₂ L₃ : ℕ) (c a₁ a₂ a₃ : ℤ),
      1 ≤ L₁ ∧ 1 ≤ L₂ ∧ 1 ≤ L₃ ∧
      L₁ ≤ S.prodSize ∧ L₂ ≤ T.prodSize ∧ L₃ = gapRank2FiberCount S T ∧
      L₁ * L₂ * L₃ = S.prodSize * T.prodSize ∧
      0 < a₁ ∧ a₁.natAbs ≤ H ∧ a₂ < 0 ∧ a₂.natAbs ≤ H ∧ a₃ ≠ 0 ∧ a₃.natAbs ≤ H ∧
      (∀ u ∈ box3 L₁ L₂ L₃,
        0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) ∧
      (∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
        ∃ u ∈ box3 L₁ L₂ L₃,
          (s : ℤ) - (t : ℤ) = c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) := by
  rcases hpair with ⟨hSne, hTne, _, _, hSp, hTp, _, _, _, _, hdiv⟩
  rcases S with ⟨csS⟩; rcases T with ⟨csT⟩
  simp only [GeneralizedAP.dim_eq_length] at hrank
  have hH_pos : 1 ≤ H := by
    obtain ⟨s, hs⟩ := (GeneralizedAP.mk csS).toFinset_nonempty
    obtain ⟨t, ht⟩ := (GeneralizedAP.mk csT).toFinset_nonempty
    have hpos := hdiv.1 _ ⟨s, hs, t, ht, rfl⟩
    have hle := hH s hs; omega
  match csS, csT with
  | [], _ => exact (hSne rfl).elim
  | _, [] => exact (hTne rfl).elim
  | [p_a], [p_b] =>
    have hpa_pos : 0 < p_a.step := (hSp p_a (by simp)).1
    have hpb_pos : 0 < p_b.step := (hTp p_b (by simp)).1
    have hfib : gapRank2FiberCount (GeneralizedAP.mk [p_a]) (GeneralizedAP.mk [p_b]) = 1 :=
      gapRank2FiberCount_eq_one_of_dim_le_one (by simp) (by simp)
    refine ⟨p_a.bound + 1, p_b.bound + 1, 1, (p_a.start : ℤ) - (p_b.start : ℤ),
      (p_a.step : ℤ), -(p_b.step : ℤ), 1, by omega, by omega, le_rfl, by simp, by simp,
      hfib.symm, by simp, by omega, by simpa using hHstepS p_a (by simp),
      by omega, by simpa using hHstepT p_b (by simp), by decide, by simpa using hH_pos, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_product.mp hu with ⟨hu1, hu23⟩
      rcases Finset.mem_product.mp hu23 with ⟨hu2, hu3⟩
      have h1 : u.1 ≤ p_a.bound := by have := Finset.mem_range.mp hu1; omega
      have h2 : u.2.1 ≤ p_b.bound := by have := Finset.mem_range.mp hu2; omega
      have h3 : u.2.2 = 0 := by have := Finset.mem_range.mp hu3; omega
      set s := p_a.start + u.1 * p_a.step; set t := p_b.start + u.2.1 * p_b.step
      have hs : s ∈ (GeneralizedAP.mk [p_a]).toFinset :=
        mem_toFinset_singleton_ap.mpr ⟨u.1, h1, rfl⟩
      have ht : t ∈ (GeneralizedAP.mk [p_b]).toFinset :=
        mem_toFinset_singleton_ap.mpr ⟨u.2.1, h2, rfl⟩
      have heq : ((p_a.start : ℤ) - (p_b.start : ℤ)) + (p_a.step : ℤ) * (u.1 : ℤ) +
          -(p_b.step : ℤ) * (u.2.1 : ℤ) + 1 * (u.2.2 : ℤ) = (s : ℤ) - (t : ℤ) := by
        rw [h3]; dsimp only [s, t]; push_cast; ring
      rw [heq]; exact ⟨hdiv.1 _ ⟨s, hs, t, ht, rfl⟩, by have := hH s hs; omega⟩
    · intro s hs t ht
      obtain ⟨j₁, hj₁, rfl⟩ := mem_toFinset_singleton_ap.mp hs
      obtain ⟨j₂, hj₂, rfl⟩ := mem_toFinset_singleton_ap.mp ht
      refine ⟨(j₁, (j₂, 0)), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_range.mpr (by dsimp only; omega)⟩⟩,
        by push_cast; ring⟩
  | [p₁, p₂], [p_b] =>
    have hpb_pos : 0 < p_b.step := (hTp p_b (by simp)).1
    have hcase : ∀ q_a q_c : ArithProg,
        ({q_a, q_c} : Finset ArithProg) = ({p₁, p₂} : Finset ArithProg) →
        (q_a = p₁ ∧ q_c = p₂ ∨ q_a = p₂ ∧ q_c = p₁) → q_c.bound ≤ q_a.bound →
        ∃ (L₁ L₂ L₃ : ℕ) (c a₁ a₂ a₃ : ℤ),
          1 ≤ L₁ ∧ 1 ≤ L₂ ∧ 1 ≤ L₃ ∧
          L₁ ≤ (GeneralizedAP.mk [p₁, p₂]).prodSize ∧ L₂ ≤ (GeneralizedAP.mk [p_b]).prodSize ∧
          L₃ = gapRank2FiberCount (GeneralizedAP.mk [p₁, p₂]) (GeneralizedAP.mk [p_b]) ∧
          L₁ * L₂ * L₃ = (GeneralizedAP.mk [p₁, p₂]).prodSize * (GeneralizedAP.mk [p_b]).prodSize ∧
          0 < a₁ ∧ a₁.natAbs ≤ H ∧ a₂ < 0 ∧ a₂.natAbs ≤ H ∧ a₃ ≠ 0 ∧ a₃.natAbs ≤ H ∧
          (∀ u ∈ box3 L₁ L₂ L₃,
            0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
              c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) ∧
          (∀ s ∈ (GeneralizedAP.mk [p₁, p₂]).toFinset, ∀ t ∈ (GeneralizedAP.mk [p_b]).toFinset,
            ∃ u ∈ box3 L₁ L₂ L₃,
              (s : ℤ) - (t : ℤ) = c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) := by
      intro q_a q_c _ hperm hle
      have hqa_mem : q_a ∈ [p₁, p₂] := by rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hqc_mem : q_c ∈ [p₁, p₂] := by rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hqa_pos : 0 < q_a.step := (hSp q_a hqa_mem).1
      have hqc_pos : 0 < q_c.step := (hSp q_c hqc_mem).1
      have hprodS : (GeneralizedAP.mk [p₁, p₂]).prodSize = (q_a.bound + 1) * (q_c.bound + 1) := by
        rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mul_comm]
      have hmaxS : gapMaxSide (GeneralizedAP.mk [p₁, p₂]) = q_a.bound + 1 := by
        rw [gapMaxSide_pair_ap]
        rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact max_eq_left (by omega)
        · exact max_eq_right (by omega)
      have hmaxT : gapMaxSide (GeneralizedAP.mk [p_b]) = p_b.bound + 1 := by
        rw [gapMaxSide_eq_prodSize_of_dim_le_one (by simp)]; simp
      have hfib : gapRank2FiberCount (GeneralizedAP.mk [p₁, p₂]) (GeneralizedAP.mk [p_b]) =
          q_c.bound + 1 := by
        unfold gapRank2FiberCount
        rw [hprodS, hmaxS, hmaxT]
        have hmul : (q_a.bound + 1) * (q_c.bound + 1) * (GeneralizedAP.mk [p_b]).prodSize =
            ((q_a.bound + 1) * (p_b.bound + 1)) * (q_c.bound + 1) := by simp; ring
        rw [hmul, Nat.mul_div_right _ (Nat.mul_pos (by omega) (by omega))]
      refine ⟨q_a.bound + 1, p_b.bound + 1, q_c.bound + 1,
        (q_a.start : ℤ) + (q_c.start : ℤ) - (p_b.start : ℤ),
        (q_a.step : ℤ), -(p_b.step : ℤ), (q_c.step : ℤ),
        by omega, by omega, by omega,
        by rw [hprodS]; exact Nat.le_mul_of_pos_right _ (by omega), by simp, hfib.symm,
        by rw [hprodS]; simp; ring,
        by omega, by simpa using hHstepS q_a hqa_mem,
        by omega, by simpa using hHstepT p_b (by simp),
        by omega, by simpa using hHstepS q_c hqc_mem, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_product.mp hu with ⟨hu1, hu23⟩
        rcases Finset.mem_product.mp hu23 with ⟨hu2, hu3⟩
        have h1 : u.1 ≤ q_a.bound := by have := Finset.mem_range.mp hu1; omega
        have h2 : u.2.1 ≤ p_b.bound := by have := Finset.mem_range.mp hu2; omega
        have h3 : u.2.2 ≤ q_c.bound := by have := Finset.mem_range.mp hu3; omega
        set s := q_a.start + q_c.start + u.1 * q_a.step + u.2.2 * q_c.step
        set t := p_b.start + u.2.1 * p_b.step
        have hs : s ∈ (GeneralizedAP.mk [p₁, p₂]).toFinset := by
          rw [mem_toFinset_pair_ap]
          rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨u.1, h1, u.2.2, h3, rfl⟩
          · exact ⟨u.2.2, h3, u.1, h1, by dsimp only [s]; omega⟩
        have ht : t ∈ (GeneralizedAP.mk [p_b]).toFinset :=
          mem_toFinset_singleton_ap.mpr ⟨u.2.1, h2, rfl⟩
        have heq : ((q_a.start : ℤ) + (q_c.start : ℤ) - (p_b.start : ℤ)) +
            (q_a.step : ℤ) * (u.1 : ℤ) + -(p_b.step : ℤ) * (u.2.1 : ℤ) +
            (q_c.step : ℤ) * (u.2.2 : ℤ) = (s : ℤ) - (t : ℤ) := by
          dsimp only [s, t]; push_cast; ring
        rw [heq]; exact ⟨hdiv.1 _ ⟨s, hs, t, ht, rfl⟩, by have := hH s hs; omega⟩
      · intro s hs t ht
        obtain ⟨j₁, hj₁, j₂, hj₂, rfl⟩ := mem_toFinset_pair_ap.mp hs
        obtain ⟨j_b, hjb, rfl⟩ := mem_toFinset_singleton_ap.mp ht
        rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(j₁, (j_b, j₂)), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (by dsimp only; omega)⟩⟩, by push_cast; ring⟩
        · exact ⟨(j₂, (j_b, j₁)), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (by dsimp only; omega)⟩⟩, by push_cast; ring⟩
    by_cases hle : p₂.bound ≤ p₁.bound
    · exact hcase p₁ p₂ rfl (Or.inl ⟨rfl, rfl⟩) hle
    · exact hcase p₂ p₁ (Finset.pair_comm p₂ p₁) (Or.inr ⟨rfl, rfl⟩) (by omega)
  | [p_a], [p₁, p₂] =>
    have hpa_pos : 0 < p_a.step := (hSp p_a (by simp)).1
    have hcase : ∀ q_b q_c : ArithProg,
        (q_b = p₁ ∧ q_c = p₂ ∨ q_b = p₂ ∧ q_c = p₁) → q_c.bound ≤ q_b.bound →
        ∃ (L₁ L₂ L₃ : ℕ) (c a₁ a₂ a₃ : ℤ),
          1 ≤ L₁ ∧ 1 ≤ L₂ ∧ 1 ≤ L₃ ∧
          L₁ ≤ (GeneralizedAP.mk [p_a]).prodSize ∧ L₂ ≤ (GeneralizedAP.mk [p₁, p₂]).prodSize ∧
          L₃ = gapRank2FiberCount (GeneralizedAP.mk [p_a]) (GeneralizedAP.mk [p₁, p₂]) ∧
          L₁ * L₂ * L₃ = (GeneralizedAP.mk [p_a]).prodSize * (GeneralizedAP.mk [p₁, p₂]).prodSize ∧
          0 < a₁ ∧ a₁.natAbs ≤ H ∧ a₂ < 0 ∧ a₂.natAbs ≤ H ∧ a₃ ≠ 0 ∧ a₃.natAbs ≤ H ∧
          (∀ u ∈ box3 L₁ L₂ L₃,
            0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
              c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) ∧
          (∀ s ∈ (GeneralizedAP.mk [p_a]).toFinset, ∀ t ∈ (GeneralizedAP.mk [p₁, p₂]).toFinset,
            ∃ u ∈ box3 L₁ L₂ L₃,
              (s : ℤ) - (t : ℤ) = c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) := by
      intro q_b q_c hperm hle
      have hqb_mem : q_b ∈ [p₁, p₂] := by rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hqc_mem : q_c ∈ [p₁, p₂] := by rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hqb_pos : 0 < q_b.step := (hTp q_b hqb_mem).1
      have hqc_pos : 0 < q_c.step := (hTp q_c hqc_mem).1
      have hprodT : (GeneralizedAP.mk [p₁, p₂]).prodSize = (q_b.bound + 1) * (q_c.bound + 1) := by
        rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mul_comm]
      have hmaxT : gapMaxSide (GeneralizedAP.mk [p₁, p₂]) = q_b.bound + 1 := by
        rw [gapMaxSide_pair_ap]
        rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact max_eq_left (by omega)
        · exact max_eq_right (by omega)
      have hmaxS : gapMaxSide (GeneralizedAP.mk [p_a]) = p_a.bound + 1 := by
        rw [gapMaxSide_eq_prodSize_of_dim_le_one (by simp)]; simp
      have hfib : gapRank2FiberCount (GeneralizedAP.mk [p_a]) (GeneralizedAP.mk [p₁, p₂]) =
          q_c.bound + 1 := by
        unfold gapRank2FiberCount
        rw [hprodT, hmaxS, hmaxT]
        have hmul : (GeneralizedAP.mk [p_a]).prodSize * ((q_b.bound + 1) * (q_c.bound + 1)) =
            ((p_a.bound + 1) * (q_b.bound + 1)) * (q_c.bound + 1) := by simp; ring
        rw [hmul, Nat.mul_div_right _ (Nat.mul_pos (by omega) (by omega))]
      refine ⟨p_a.bound + 1, q_b.bound + 1, q_c.bound + 1,
        (p_a.start : ℤ) - (q_b.start : ℤ) - (q_c.start : ℤ),
        (p_a.step : ℤ), -(q_b.step : ℤ), -(q_c.step : ℤ),
        by omega, by omega, by omega,
        by simp, by rw [hprodT]; exact Nat.le_mul_of_pos_right _ (by omega), hfib.symm,
        by rw [hprodT]; simp; ring,
        by omega, by simpa using hHstepS p_a (by simp),
        by omega, by simpa using hHstepT q_b hqb_mem,
        by omega, by simpa using hHstepT q_c hqc_mem, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_product.mp hu with ⟨hu1, hu23⟩
        rcases Finset.mem_product.mp hu23 with ⟨hu2, hu3⟩
        have h1 : u.1 ≤ p_a.bound := by have := Finset.mem_range.mp hu1; omega
        have h2 : u.2.1 ≤ q_b.bound := by have := Finset.mem_range.mp hu2; omega
        have h3 : u.2.2 ≤ q_c.bound := by have := Finset.mem_range.mp hu3; omega
        set s := p_a.start + u.1 * p_a.step
        set t := q_b.start + q_c.start + u.2.1 * q_b.step + u.2.2 * q_c.step
        have hs : s ∈ (GeneralizedAP.mk [p_a]).toFinset :=
          mem_toFinset_singleton_ap.mpr ⟨u.1, h1, rfl⟩
        have ht : t ∈ (GeneralizedAP.mk [p₁, p₂]).toFinset := by
          rw [mem_toFinset_pair_ap]
          rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨u.2.1, h2, u.2.2, h3, rfl⟩
          · exact ⟨u.2.2, h3, u.2.1, h2, by dsimp only [t]; omega⟩
        have heq : ((p_a.start : ℤ) - (q_b.start : ℤ) - (q_c.start : ℤ)) +
            (p_a.step : ℤ) * (u.1 : ℤ) + -(q_b.step : ℤ) * (u.2.1 : ℤ) +
            -(q_c.step : ℤ) * (u.2.2 : ℤ) = (s : ℤ) - (t : ℤ) := by
          dsimp only [s, t]; push_cast; ring
        rw [heq]; exact ⟨hdiv.1 _ ⟨s, hs, t, ht, rfl⟩, by have := hH s hs; omega⟩
      · intro s hs t ht
        obtain ⟨j_a, hja, rfl⟩ := mem_toFinset_singleton_ap.mp hs
        obtain ⟨j₁, hj₁, j₂, hj₂, rfl⟩ := mem_toFinset_pair_ap.mp ht
        rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(j_a, (j₁, j₂)), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (by dsimp only; omega)⟩⟩, by push_cast; ring⟩
        · exact ⟨(j_a, (j₂, j₁)), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (by dsimp only; omega)⟩⟩, by push_cast; ring⟩
    by_cases hle : p₂.bound ≤ p₁.bound
    · exact hcase p₁ p₂ (Or.inl ⟨rfl, rfl⟩) hle
    · exact hcase p₂ p₁ (Or.inr ⟨rfl, rfl⟩) (by omega)
  | _ :: _ :: _, _ :: _ :: _ => simp at hrank; omega
  | _ :: _ :: _ :: _, _ :: _ => simp at hrank; omega
  | _ :: _, _ :: _ :: _ :: _ => simp at hrank; omega

/-! ### 2. Three-Coefficient Prime-Band and Exponential-Multiple Divisor Bounds -/

/-- Eventual prime-band divisor cap for any positive integer `m ≤ C_m * exp(n ^ α)`:
for any `C_m > 0`, `0 < α`, `0 < θ`, eventually every `0 < m ≤ C_m * Real.exp (n ^ α)` has at
most `⌊(3 / θ) * n ^ α / Real.log n⌋₊` prime divisors in `scaledPrimeBand (1 / 2) (n ^ θ)`. -/
theorem eventually_scaledPrimeBand_divisors_le_mul_exp {C_m α θ : ℝ}
    (hC : 0 < C_m) (hα : 0 < α) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ C_m * Real.exp ((n : ℝ) ^ α) →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m).card ≤
        ⌊(3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ := by
  have hpow_C : ∀ᶠ n : ℕ in Filter.atTop, Real.log C_m ≤ (1 / 2) * (n : ℝ) ^ α := by
    have ht := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (2 * Real.log C_m)
    filter_upwards [ht] with n hn; dsimp only [Function.comp_apply] at hn; linarith
  have hhalf := eventually_rpow_lt_const_mul_rpow (γ₁ := θ / 2) (γ₂ := θ) (c := 1 / 2)
    (by norm_num) (by linarith)
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hpow_C, hhalf] with n hn hlogC hpow m hm_pos
      hm_le
  set D := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hprod_dvd : (∏ p ∈ D, p) ∣ m := Finset.prod_primes_dvd m
    (fun _ hp ↦ (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).prime)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hprod_pos : 0 < ∏ p ∈ D, p :=
    Finset.prod_pos fun p hp ↦ (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).pos
  have hprod_le : ((∏ p ∈ D, p : ℕ) : ℝ) ≤ C_m * Real.exp ((n : ℝ) ^ α) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hm_pos hprod_dvd)).trans hm_le
  have hlog_prod_le : Real.log ((∏ p ∈ D, p : ℕ) : ℝ) ≤ (3 / 2) * (n : ℝ) ^ α := by
    calc Real.log ((∏ p ∈ D, p : ℕ) : ℝ)
        ≤ Real.log (C_m * Real.exp ((n : ℝ) ^ α)) := Real.log_le_log (by exact_mod_cast hprod_pos)
            hprod_le
      _ = Real.log C_m + (n : ℝ) ^ α := by rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',
            Real.log_exp]
      _ ≤ (3 / 2) * (n : ℝ) ^ α := by linarith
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
  have hcard_le : (D.card : ℝ) ≤ (3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) := by
    rw [show (3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) =
      ((3 / 2) * (n : ℝ) ^ α) / ((θ / 2) * Real.log (n : ℝ)) by field_simp]
    exact (le_div_iff₀ (by positivity)).mpr (hlog_prod_ge.trans hlog_prod_le)
  exact Nat.le_floor hcard_le

/-- Eventual Rosser lower bound and upper bound on `scaledPrimeBand (1 / 2) (n ^ θ)` after
removing primes dividing three nonzero bounded coefficients `a₁, a₂, a₃`. -/
theorem eventually_filtered3_band_card_bounds {α θ : ℝ}
    (hα₀ : 0 < α) (hαθ : α < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ a₁ a₂ a₃ : ℤ,
        0 < a₁.natAbs → (a₁.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        0 < a₂.natAbs → (a₂.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        0 < a₃.natAbs → (a₃.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        let P := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter
          fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂ ∧ ¬ (p : ℤ) ∣ a₃
        (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) ≤ (P.card : ℝ) ∧
          (P.card : ℝ) ≤ (n : ℝ) ^ θ := by
  have hθ_pos : 0 < θ := lt_trans hα₀ hαθ
  have hband := ((tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num))
  have hdiv := eventually_scaledPrimeBand_divisors_le_mul_exp (C_m := 1) (α := α) (θ := θ)
    one_pos hα₀ hθ_pos
  have hgap := eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := θ) (c := θ / 72)
    (by positivity) hαθ
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hband, hdiv, hgap] with n hn hraw hdvd hlt
      a₁ a₂ a₃ ha₁0 ha₁H ha₂0 ha₂H ha₃0 ha₃H
  dsimp only
  set Raw := scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)
  set P := Raw.filter fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂ ∧ ¬ (p : ℤ) ∣ a₃
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hP_le : (P.card : ℝ) ≤ (n : ℝ) ^ θ := by
    have h1 : P.card ≤ ⌊(n : ℝ) ^ θ⌋₊ :=
      (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans
        (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _))
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  refine ⟨?_, hP_le⟩
  have hraw_ge : (1 / 4) * (n : ℝ) ^ θ / Real.log (n : ℝ) ≤ (Raw.card : ℝ) := by
    dsimp only [Function.comp_apply] at hraw
    rw [Real.log_rpow hn_pos] at hraw
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)).trans hraw
  have hsub : Raw \ P ⊆
      (Raw.filter fun p ↦ p ∣ a₁.natAbs) ∪ (Raw.filter fun p ↦ p ∣ a₂.natAbs) ∪
        (Raw.filter fun p ↦ p ∣ a₃.natAbs) := fun p hp ↦ by
    rcases Finset.mem_sdiff.mp hp with ⟨hpR, hnot⟩
    by_cases h1 : (p : ℤ) ∣ a₁
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpR, Int.ofNat_dvd_left.mp h1⟩))
    · by_cases h2 : (p : ℤ) ∣ a₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpR, Int.ofNat_dvd_left.mp h2⟩))
      · have h3 : (p : ℤ) ∣ a₃ := by
          by_contra h3; exact hnot (Finset.mem_filter.mpr ⟨hpR, h1, h2, h3⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, Int.ofNat_dvd_left.mp h3⟩)
  have h1H : (a₁.natAbs : ℝ) ≤ 1 * Real.exp ((n : ℝ) ^ α) := by simpa using ha₁H
  have h2H : (a₂.natAbs : ℝ) ≤ 1 * Real.exp ((n : ℝ) ^ α) := by simpa using ha₂H
  have h3H : (a₃.natAbs : ℝ) ≤ 1 * Real.exp ((n : ℝ) ^ α) := by simpa using ha₃H
  have hdiff_le : (Raw \ P).card ≤ 3 * ⌊(3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ := by
    calc (Raw \ P).card
        ≤ ((Raw.filter fun p ↦ p ∣ a₁.natAbs) ∪ (Raw.filter fun p ↦ p ∣ a₂.natAbs) ∪
            (Raw.filter fun p ↦ p ∣ a₃.natAbs)).card := Finset.card_le_card hsub
      _ ≤ (Raw.filter fun p ↦ p ∣ a₁.natAbs).card + (Raw.filter fun p ↦ p ∣ a₂.natAbs).card +
            (Raw.filter fun p ↦ p ∣ a₃.natAbs).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ _ + _ + _ := Nat.add_le_add (Nat.add_le_add (hdvd _ ha₁0 h1H) (hdvd _ ha₂0 h2H))
            (hdvd _ ha₃0 h3H)
      _ = 3 * ⌊(3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ := by ring
  have hdiff_real : ((Raw \ P).card : ℝ) ≤ (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) := by
    have h1 : ((Raw \ P).card : ℝ) ≤ 3 * ((3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)) :=
      (Nat.cast_le.mpr hdiff_le).trans
        (by rw [Nat.cast_mul, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
    have h2 : 3 * ((3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)) ≤
        (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) := by
      rw [show 3 * ((3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)) =
        (9 / θ * (n : ℝ) ^ α) / Real.log (n : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ hlog_pos.le
      have hmul := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 9 / θ by positivity)
      rw [show 9 / θ * (θ / 72 * (n : ℝ) ^ θ) = (1 / 8) * (n : ℝ) ^ θ by field_simp; norm_num]
        at hmul
      exact hmul.le
    exact h1.trans h2
  have hsum_card : ((Raw \ P).card : ℝ) + (P.card : ℝ) = (Raw.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Raw)
  have hhalf : (1 / 4) * (n : ℝ) ^ θ / Real.log (n : ℝ) -
      (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) =
      (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) := by ring
  linarith

/-- Eventual logarithmic bound for the `3 / θ` divisor cap. -/
theorem eventually_log_divisor3_cap_le {α θ : ℝ} (hα : α < 1) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((Nat.log 2 ⌊(3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
        (1 / Real.log 2 + 1) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge1 := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog_ge1,
    eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := 1) (c := θ / 3) (by positivity) hα]
    with n hn hlog1 hlt
  have hD_le_n : ⌊(3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ ≤ n := by
    refine Nat.floor_le_of_le ?_
    have h1 : (3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) ≤ (3 / θ) * (n : ℝ) ^ α :=
      div_le_self (by positivity) hlog1
    have h2 : (3 / θ) * (n : ℝ) ^ α ≤ (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 3 / θ by positivity)
      rw [show 3 / θ * (θ / 3 * (n : ℝ) ^ (1 : ℝ)) = (n : ℝ) by rw [Real.rpow_one]; field_simp]
        at this
      exact this.le
    exact h1.trans h2
  have hpow2 : ((2 ^ Nat.log 2 ⌊(3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
    by_cases hz : ⌊(3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ = 0
    · rw [hz, Nat.log_zero_right, pow_zero, Nat.cast_one]; exact_mod_cast (by omega : 1 ≤ n)
    · exact_mod_cast (Nat.pow_log_le_self 2 hz).trans hD_le_n
  have hlog_bd : (Nat.log 2 ⌊(3 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ : ℝ) ≤
      (1 / Real.log 2) * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow2
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hlog2).mpr h
  push_cast; nlinarith

/-! ### 3. `M₀` Non-Coplanar 3D Packing and `M₂` Horizontal 2D Packing -/

/-- **`M₀` Packing Bound:** Any non-coplanar modular solution set in
`box3 L₁ L₂ L₃` for a modulus `m` coprime to `a₁` satisfies `card * m ≤ 343 * (L₁ * L₂ * L₃)`. -/
theorem branch_M0_packing_bound {L₁ L₂ L₃ m : ℕ} {c a₁ a₂ a₃ : ℤ}
    (hcop : IsCoprime (m : ℤ) a₁)
    (hnc : IsNonCoplanar3 ((box3 L₁ L₂ L₃).filter fun u ↦
      (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))) :
    ((box3 L₁ L₂ L₃).filter fun u ↦
      (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card * m ≤
      343 * (L₁ * L₂ * L₃) := by
  classical
  let L : Fin 3 → ℕ := fun j ↦ match j with | ⟨0, _⟩ => L₁ | ⟨1, _⟩ => L₂ | ⟨2, _⟩ => L₃
  let a : Fin 3 → ℤ := fun j ↦ match j with | ⟨0, _⟩ => a₁ | ⟨1, _⟩ => a₂ | ⟨2, _⟩ => a₃
  let toFin : ℕ × ℕ × ℕ → (Fin 3 → ℕ) :=
    fun u j ↦ match j with | ⟨0, _⟩ => u.1 | ⟨1, _⟩ => u.2.1 | ⟨2, _⟩ => u.2.2
  have htoFin_inj : Function.Injective toFin := fun u v h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    dsimp only [toFin] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  set S3 := (box3 L₁ L₂ L₃).filter fun u ↦
    (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
  set Bfin := Fintype.piFinset fun j : Fin 3 ↦ Finset.range (L j)
  set Sm := Bfin.filter fun u ↦ (m : ℤ) ∣ c + ∑ j : Fin 3, a j * (u j : ℤ)
  have hmem : ∀ u ∈ S3, toFin u ∈ Sm := fun u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨huB, hdvd⟩
    rcases Finset.mem_product.mp huB with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩
    · fin_cases j
      · exact h1
      · exact h2
      · exact h3
    · rw [Fin.sum_univ_three]
      dsimp only [a, toFin]
      have : c + (a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) =
          c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) := by ring
      rwa [this]
  have hcard_le : S3.card ≤ Sm.card :=
    (Finset.card_image_of_injective S3 htoFin_inj).symm.trans_le
      (Finset.card_le_card fun _ hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact hmem u hu)
  have hfull : ∃ u₀ ∈ Sm, ∃ u : Fin 3 → (Fin 3 → ℕ), (∀ i, u i ∈ Sm) ∧
      (Matrix.of fun j i : Fin 3 ↦ (u i j : ℤ) - (u₀ j : ℤ)).det ≠ 0 := by
    obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, p₃, hp₃, hdet⟩ := hnc
    refine ⟨toFin p₀, hmem p₀ hp₀,
      fun i ↦ match i with | ⟨0, _⟩ => toFin p₁ | ⟨1, _⟩ => toFin p₂ | ⟨2, _⟩ => toFin p₃,
      fun i ↦ by fin_cases i <;> exact hmem _ ‹_›, ?_⟩
    rw [Matrix.det_fin_three]
    dsimp only [Matrix.of_apply, toFin]
    intro h0; apply hdet
    unfold det3 dot3 cross3 diff3; linarith
  have hpack := rDim_fullDim_card_mul_coprime_le (r := 3) (L := L) (c := c) (a := a) (j₀ := 0)
    hcop hfull
  have hprod : ∏ j : Fin 3, L j = L₁ * L₂ * L₃ := by
    rw [Fin.prod_univ_three]
  calc S3.card * m ≤ Sm.card * m := Nat.mul_le_mul_right m hcard_le
    _ ≤ (2 * 3 + 1) ^ 3 * ∏ j : Fin 3, L j := hpack
    _ = 343 * (L₁ * L₂ * L₃) := by rw [hprod]; rfl

/-- **`M₂` Horizontal Packing Bound:** Any non-collinear subset `S` of a horizontal
slice `u.2.2 = z₀` in `box3 L₁ L₂ L₃` satisfying `m ∣ f u` with `Nat.Coprime m a₁.natAbs`
obeys `S.card * m ≤ 4 * (L₁ * L₂)`. -/
theorem branch_M2_horiz_packing_bound {L₁ L₂ L₃ m z₀ : ℕ} {c a₁ a₂ a₃ : ℤ}
    {S : Finset (ℕ × ℕ × ℕ)}
    (hcop : Nat.Coprime m a₁.natAbs)
    (hS : S ⊆ (box3 L₁ L₂ L₃).filter fun u ↦ u.2.2 = z₀ ∧
      (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))
    (hnc : IsNonCollinear3 S) :
    S.card * m ≤ 4 * (L₁ * L₂) := by
  classical
  let proj : ℕ × ℕ × ℕ → ℕ × ℕ := fun u ↦ (u.1, u.2.1)
  set S2 := (Finset.range L₁ ×ˢ Finset.range L₂).filter fun v ↦
    (m : ℤ) ∣ (c + a₃ * (z₀ : ℤ)) + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
  have hproj_mem : ∀ u ∈ S, proj u ∈ S2 := fun u hu ↦ by
    rcases Finset.mem_filter.mp (hS hu) with ⟨huB, hz, hdvd⟩
    rcases Finset.mem_product.mp huB with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
    rw [hz] at hdvd
    have heq : (c + a₃ * (z₀ : ℤ)) + a₁ * ((proj u).1 : ℤ) + a₂ * ((proj u).2 : ℤ) =
        c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (z₀ : ℤ) := by dsimp only [proj]; ring
    rwa [heq]
  have hproj_inj : Set.InjOn proj (S : Set (ℕ × ℕ × ℕ)) := fun u hu v hv h ↦ by
    have hz1 := (Finset.mem_filter.mp (hS hu)).2.1
    have hz2 := (Finset.mem_filter.mp (hS hv)).2.1
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (Prod.ext h2 (hz1.trans hz2.symm))
  have hcard_le : S.card ≤ S2.card :=
    (Finset.card_image_of_injOn hproj_inj).symm.trans_le
      (Finset.card_le_card fun _ hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact hproj_mem u hu)
  have hnc2 : IsNonCollinear S2 := by
    obtain ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, hcr⟩ := hnc
    have hz0 := (Finset.mem_filter.mp (hS hu₀)).2.1
    have hz1 := (Finset.mem_filter.mp (hS hu₁)).2.1
    have hz2 := (Finset.mem_filter.mp (hS hu₂)).2.1
    refine ⟨proj u₀, hproj_mem u₀ hu₀, proj u₁, hproj_mem u₁ hu₁, proj u₂, hproj_mem u₂ hu₂, ?_⟩
    intro hdet0; apply hcr
    unfold cross3 diff3; rw [hz0, hz1, hz2]
    have hdet' : ((u₁.1 : ℤ) - u₀.1) * ((u₂.2.1 : ℤ) - u₀.2.1) -
        ((u₁.2.1 : ℤ) - u₀.2.1) * ((u₂.1 : ℤ) - u₀.1) = 0 := by
      unfold det2 at hdet0; dsimp only [proj] at hdet0; exact hdet0
    exact Prod.ext (by ring) (Prod.ext (by ring) hdet')
  calc S.card * m ≤ S2.card * m := Nat.mul_le_mul_right m hcard_le
    _ ≤ 4 * (L₁ - 1) * (L₂ - 1) := sharp_noncollinear_card_mul_coprime_le hcop hnc2
    _ ≤ 4 * (L₁ * L₂) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))

end Papers.rank2_umans_wang_refutation

end
