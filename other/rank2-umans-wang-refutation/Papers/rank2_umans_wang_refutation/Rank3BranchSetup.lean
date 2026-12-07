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
public import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
public import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.Rank3ReverseKST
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
# Rank-3 Box Decomposition, 3-Coefficient Prime Bands, and Branches B1, B2, B3, B5

This internal helper module provides the structural decomposition, Rosser prime-band asymptotics,
and pure finite packing/classification lemmas closing Branches B1, B2, B3, and B5 of the 4-band
nested rank-3 super-Chebyshev refutation:

* `Papers.rank2_umans_wang_refutation.gap_rank3_box_decomposition`: unifies all rank-3 GAP pairs
  `S.dim + T.dim ≤ 3` into an explicit 3D box `[0, L₁) × [0, L₂) × [0, L₃)` with
  `L₁ ≤ S.prodSize`, `L₂ ≤ T.prodSize`, `L₃ = gapRank2FiberCount S T`, and
  `L₁ * L₂ * L₃ = S.prodSize * T.prodSize`.
* `Papers.rank2_umans_wang_refutation.eventually_scaledPrimeBand_divisors_le_mul_exp`,
  `eventually_filtered3_band_card_bounds`, `eventually_log_divisor3_cap_le`: 3-coefficient Rosser
  prime-band bounds and divisor caps for multiples of `Real.exp (n ^ α)`.
* `Papers.rank2_umans_wang_refutation.branch_M0_packing_bound` (Branch B3, `r = 3` packing) and
  `branch_M2_horiz_packing_bound` (Branch B5, horizontal 2D packing).
* `Papers.rank2_umans_wang_refutation.heavy_plane_forces_horizontal` (Branch B1),
  `four_way_pair_classification_with_p4` and `primDir_p4_sum_deg_le` (Branch B2).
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

/-! ### 3. Branch B3 (`M₀` Non-Coplanar 3D) and Branch B5 (`M₂` Horizontal 2D) Packing -/

/-- **Branch B3 Packing Bound (`M₀`):** Any non-coplanar modular solution set in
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

/-- **Branch B5 Packing Bound (`M₂` Horizontal):** Any non-collinear subset `S` of a horizontal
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

/-! ### 4. Branch B1 (Forcing Horizontal Heavy Plane) and Branch B2 (`p₄`-Enhanced 4-Way Split) -/

/-- **Branch B1 (Horizontal Heavy-Plane Forcing):** If a planar subset
`S₄ ⊆ box3 L₁ L₂ L₃ ∩ Π(n, d)` with `IsPrimVec3 n` exceeds `max L₁ (max L₂ L₃)`, `4 * L₂ * L₃`,
and `4 * L₁ * L₃`, then the plane is forced to be horizontal: `n = (0, 0, 1)` and `d = z₀` for some
`z₀ < L₃`. -/
theorem heavy_plane_forces_horizontal {L₁ L₂ L₃ : ℕ} {n : ℤ × ℤ × ℤ} {d : ℤ}
    {S₄ : Finset (ℕ × ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (_hL₃ : 1 ≤ L₃)
    (hprim : IsPrimVec3 n)
    (hS_box : S₄ ⊆ box3 L₁ L₂ L₃)
    (hS_pl : ∀ u ∈ S₄, onPlane3 n d u)
    (hgt_line : max L₁ (max L₂ L₃) < S₄.card)
    (hgt_x : 4 * (L₂ * L₃) < S₄.card)
    (hgt_y : 4 * (L₁ * L₃) < S₄.card) :
    n = (0, 0, 1) ∧ ∃ z₀ : ℕ, z₀ < L₃ ∧ (z₀ : ℤ) = d := by
  have hnc : IsNonCollinear3 S₄ := by
    by_contra hcol
    have hle := card_collinear3_le_max hS_box hcol
    omega
  have hpack := planeSection_noncollinear_card_mul_max_le hS_box hprim hS_pl hnc
  have hn1 : n.1 = 0 := by
    by_contra hne
    have h1 : 1 ≤ n.1.natAbs := Int.natAbs_pos.mpr hne
    have hmul : S₄.card * L₁ ≤ 4 * (L₁ * L₂ * L₃) := by
      calc S₄.card * L₁ ≤ S₄.card * (n.1.natAbs * L₁) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left L₁ h1)
        _ ≤ S₄.card * max (n.1.natAbs * L₁) (max (n.2.1.natAbs * L₂) (n.2.2.natAbs * L₃)) :=
              Nat.mul_le_mul_left _ (le_max_left _ _)
        _ ≤ 4 * (L₁ * L₂ * L₃) := hpack
    have hmul' : S₄.card * L₁ ≤ 4 * (L₂ * L₃) * L₁ :=
      hmul.trans_eq (by ring)
    have hle : S₄.card ≤ 4 * (L₂ * L₃) :=
      Nat.le_of_mul_le_mul_right hmul' (by omega : 0 < L₁)
    omega
  have hn2 : n.2.1 = 0 := by
    by_contra hne
    have h1 : 1 ≤ n.2.1.natAbs := Int.natAbs_pos.mpr hne
    have hmul : S₄.card * L₂ ≤ 4 * (L₁ * L₂ * L₃) := by
      calc S₄.card * L₂ ≤ S₄.card * (n.2.1.natAbs * L₂) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left L₂ h1)
        _ ≤ S₄.card * max (n.1.natAbs * L₁) (max (n.2.1.natAbs * L₂) (n.2.2.natAbs * L₃)) :=
              Nat.mul_le_mul_left _ ((le_max_left _ _).trans (le_max_right _ _))
        _ ≤ 4 * (L₁ * L₂ * L₃) := hpack
    have hmul' : S₄.card * L₂ ≤ 4 * (L₁ * L₃) * L₂ :=
      hmul.trans_eq (by ring)
    have hle : S₄.card ≤ 4 * (L₁ * L₃) :=
      Nat.le_of_mul_le_mul_right hmul' (by omega : 0 < L₂)
    omega
  have hn3_pos : 0 < n.2.2 := by
    rcases hprim.2 with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have hn3_eq1 : n.2.2 = 1 := by
    have hg := hprim.1
    rw [hn1, hn2] at hg
    simp only [Int.natAbs_zero, Nat.gcd_zero_left] at hg
    omega
  have hn_eq : n = (0, 0, 1) := Prod.ext hn1 (Prod.ext hn2 hn3_eq1)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S₄.card)
  have hu3 : u.2.2 < L₃ :=
    Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp (hS_box hu)).2).2
  have hon := hS_pl u hu
  unfold onPlane3 at hon
  rw [hn1, hn2, hn3_eq1] at hon
  exact ⟨hn_eq, u.2.2, hu3, by linarith⟩

/-- **Branch B2 (`p₄`-Enhanced Four-Way Pair Classification):**
On a horizontal 2D box `[0, L₁) × [0, L₂)` filtered to solutions of `p₄ ∣ g(u)`, any set
`M ⊆ P₁ ×ˢ P₂` of heavy prime pairs (each having `≥ V ≥ 2` solutions with `p₁ * p₂ * p₄ ∣ g(u)`)
triggers either non-collinear packing `V * (p₁_min * p₂_min * p₄) ≤ 4 * (L₁ * L₂)`, a kernel
direction `a₁ * d.1 + a₂ * d.2 = 0` in the shrunken box, `V₁ * (p₁_min * p₂_min) < max L₁ L₂`, or
an explicit covering inequality separating `p₄ ∤ b'` and `p₄ ∣ b'` (using
`primDirsInBox_composite_card_le` on `p₄` for the `p₁ ∤ b', p₂ ∣ b', p₄ ∣ b'` error term). -/
theorem four_way_pair_classification_with_p4
    {L₁ L₂ H D₁ D₂ p₁_min p₂_min p₄ V : ℕ} {c a₁ a₂ : ℤ} {P₁ P₂ : Finset ℕ}
    {M : Finset (ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hV : 2 ≤ V)
    (hp₁_min : 1 ≤ p₁_min) (hp₂_min : 1 ≤ p₂_min)
    (hp₄_prime : Nat.Prime p₄) (hp₄_ndvd : ¬ (p₄ : ℤ) ∣ a₁)
    (hp₄_notP₁ : p₄ ∉ P₁) (hp₄_notP₂ : p₄ ∉ P₂)
    (hdisj : Disjoint P₁ P₂)
    (hP₁_prime : ∀ p ∈ P₁, Nat.Prime p) (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p)
    (hP₁_ge : ∀ p ∈ P₁, p₁_min ≤ p) (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hP₁_ndvd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_ndvd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hB_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hM_sub : M ⊆ P₁ ×ˢ P₂)
    (hM_sol : ∀ pq ∈ M,
      V ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p₄ : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
          (pq.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
          (pq.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card) :
    let V₁ := V - 1
    let D_no4 := (nonAxisPrimDirs (L₁ / (V₁ * p₄)) (L₂ / (V₁ * p₄))).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
    let D_yes4 := (nonAxisPrimDirs (L₁ / V₁) (L₂ / V₁)).filter fun d ↦
      (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2 ∧
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
    V * (p₁_min * p₂_min * p₄) ≤ 4 * (L₁ * L₂) ∨
      (∃ d : ℤ × ℤ, IsPrimDir d ∧ V₁ * d.1.natAbs < L₁ ∧ V₁ * d.2.natAbs < L₂ ∧
        a₁ * d.1 + a₂ * d.2 = 0) ∨
      V₁ * (p₁_min * p₂_min) < max L₁ L₂ ∨
      M.card ≤
        (2 + 2 * (L₁ / (V₁ * p₁_min * p₄)) * (L₂ / (V₁ * p₁_min * p₄))) * (P₁.card * D₂) +
        (4 + 8 * ((L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) / p₄) * (P₁.card * D₂) +
        (2 + 2 * (L₁ / (V₁ * p₂_min)) * (L₂ / (V₁ * p₂_min))) * (D₁ * P₂.card) +
        2 * (D₁ * D₂) +
        (∑ d ∈ D_no4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
        (∑ d ∈ D_yes4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) := by
  classical
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set V₁ := V - 1; have hV₁ : 1 ≤ V₁ := by omega
  let S : ℕ × ℕ → Finset (ℕ × ℕ) := fun pq ↦
    B.filter fun u ↦ (p₄ : ℤ) ∣ f u ∧ (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u
  have hS_eq_prod : ∀ pq ∈ M, S pq = B.filter fun u ↦ ((pq.1 * pq.2 * p₄ : ℕ) : ℤ) ∣ f u := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hne12 : pq.1 ≠ pq.2 := fun heq ↦ Finset.disjoint_left.mp hdisj hp1 (heq ▸ hp2)
    have hne14 : pq.1 ≠ p₄ := fun heq ↦ hp₄_notP₁ (heq ▸ hp1)
    have hne24 : pq.2 ≠ p₄ := fun heq ↦ hp₄_notP₂ (heq ▸ hp2)
    have hc12 : IsCoprime (pq.1 : ℤ) (pq.2 : ℤ) :=
      (Nat.coprime_primes (hP₁_prime _ hp1) (hP₂_prime _ hp2)).mpr hne12 |>.isCoprime
    have hc14 : IsCoprime (pq.1 : ℤ) (p₄ : ℤ) :=
      (Nat.coprime_primes (hP₁_prime _ hp1) hp₄_prime).mpr hne14 |>.isCoprime
    have hc24 : IsCoprime (pq.2 : ℤ) (p₄ : ℤ) :=
      (Nat.coprime_primes (hP₂_prime _ hp2) hp₄_prime).mpr hne24 |>.isCoprime
    have hc12_4 : IsCoprime ((pq.1 : ℤ) * (pq.2 : ℤ)) (p₄ : ℤ) := hc14.mul_left hc24
    ext u; simp only [S, Finset.mem_filter, Nat.cast_mul]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨h4, h1, h2⟩ ↦ hc12_4.mul_dvd (hc12.mul_dvd h1 h2) h4,
       fun h ↦ ⟨dvd_trans (dvd_mul_left _ _) h,
         dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) h,
         dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) h⟩⟩
  by_cases hM2 : ∃ pq ∈ M, IsNonCollinear (S pq)
  · left
    obtain ⟨pq, hpq, hnc⟩ := hM2
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hc1 : Nat.Coprime pq.1 a₁.natAbs :=
      (hP₁_prime _ hp1).coprime_iff_not_dvd.mpr fun h ↦ hP₁_ndvd _ hp1 (Int.ofNat_dvd_left.mpr h)
    have hc2 : Nat.Coprime pq.2 a₁.natAbs :=
      (hP₂_prime _ hp2).coprime_iff_not_dvd.mpr fun h ↦ hP₂_ndvd _ hp2 (Int.ofNat_dvd_left.mpr h)
    have hc4 : Nat.Coprime p₄ a₁.natAbs :=
      hp₄_prime.coprime_iff_not_dvd.mpr fun h ↦ hp₄_ndvd (Int.ofNat_dvd_left.mpr h)
    have hcop : Nat.Coprime (pq.1 * pq.2 * p₄) a₁.natAbs := (hc1.mul_left hc2).mul_left hc4
    have hpack := sharp_noncollinear_card_mul_coprime_le hcop (hS_eq_prod pq hpq ▸ hnc)
    rw [← hS_eq_prod pq hpq] at hpack
    calc V * (p₁_min * p₂_min * p₄)
        ≤ (S pq).card * (pq.1 * pq.2 * p₄) :=
          Nat.mul_le_mul (hM_sol pq hpq)
            (Nat.mul_le_mul_right p₄ (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₂_ge _ hp2)))
      _ ≤ 4 * (L₁ - 1) * (L₂ - 1) := hpack
      _ ≤ 4 * (L₁ * L₂) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hex_line : ∀ pq ∈ M, ∃ d : ℤ × ℤ, IsPrimDir d ∧
      V₁ * d.1.natAbs < L₁ ∧ V₁ * d.2.natAbs < L₂ ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H ∧
      (¬ (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * pq.1 * d.1.natAbs < L₁ ∧ V₁ * pq.1 * d.2.natAbs < L₂) ∧
      (¬ (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 → ¬ (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * pq.1 * p₄ * d.1.natAbs < L₁ ∧ V₁ * pq.1 * p₄ * d.2.natAbs < L₂) ∧
      (¬ (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * pq.2 * d.1.natAbs < L₁ ∧ V₁ * pq.2 * d.2.natAbs < L₂) ∧
      (¬ (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * p₄ * d.1.natAbs < L₁ ∧ V₁ * p₄ * d.2.natAbs < L₂) ∧
      (¬ (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 → ¬ (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * (pq.1 * pq.2) < max L₁ L₂) := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hcard : 2 ≤ (S pq).card := hV.trans (hM_sol pq hpq)
    obtain ⟨ℓ, hprim, hon⟩ := exists_collinear_line hcard fun h ↦ hM2 ⟨pq, hpq, h⟩
    have hSpq_sub : S pq ⊆ B.filter (onLine ℓ) := fun u hu ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hon u hu⟩
    have hPts_ge2 : 2 ≤ (B.filter (onLine ℓ)).card := hcard.trans (Finset.card_le_card hSpq_sub)
    obtain ⟨u_min, hu_min, k_max, hPts_le, hbd1, hbd2, _, hparam, hstep⟩ :=
      line_box_geometry hL₁ hL₂ hprim (show 1 ≤ (B.filter (onLine ℓ)).card by omega)
    change (B.filter (onLine ℓ)).card ≤ k_max + 1 at hPts_le
    have hV1_le : V₁ ≤ k_max := by
      have := (hM_sol pq hpq).trans (Finset.card_le_card hSpq_sub); omega
    obtain ⟨u_step, hu_step_B, hst1, hst2⟩ := hstep (by omega)
    set b' := a₁ * ℓ.1.1 + a₂ * ℓ.1.2
    have hb'_leH : b'.natAbs ≤ H := by
      have h1 := hB_val u_step hu_step_B; have h2 := hB_val u_min (Finset.mem_filter.mp hu_min).1
      have : b' = f u_step - f u_min := by dsimp only [b', f]; rw [hst1, hst2]; ring
      dsimp only [f] at this; omega
    let kOf : ℕ × ℕ → ℕ := fun u ↦
      if hu : u ∈ B.filter (onLine ℓ) then Classical.choose (hparam u hu) else 0
    have hkOf : ∀ u ∈ B.filter (onLine ℓ), kOf u ≤ k_max ∧
        (u.1 : ℤ) = u_min.1 + (kOf u : ℤ) * ℓ.1.1 ∧
        (u.2 : ℤ) = u_min.2 + (kOf u : ℤ) * ℓ.1.2 := fun u hu ↦ by
      dsimp only [kOf]; split_ifs; exact Classical.choose_spec (hparam u hu)
    have hk_step : ∀ m : ℕ, 1 ≤ m →
        (∀ u₁ ∈ S pq, ∀ u₂ ∈ S pq, (m : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂)) →
        V₁ * m ≤ k_max := fun m hm hmod_all ↦ by
      let qMap : ℕ × ℕ → ℕ := fun u ↦ kOf u / m
      have hsub : (S pq).image qMap ⊆ Finset.range (k_max / m + 1) := fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (hkOf u (hSpq_sub hu)).1))
      have hinj : Set.InjOn qMap ((S pq : Finset _) : Set _) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
        have h1 := hkOf u₁ (hSpq_sub hu₁); have h2 := hkOf u₂ (hSpq_sub hu₂)
        have hmod : kOf u₁ % m = kOf u₂ % m := by
          exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
            (Int.emod_eq_zero_of_dvd (hmod_all u₁ hu₁ u₂ hu₂))
        have hk_eq : kOf u₁ = kOf u₂ := by
          have d1 := Nat.div_add_mod (kOf u₁) m; have d2 := Nat.div_add_mod (kOf u₂) m
          have hdiv : kOf u₁ / m = kOf u₂ / m := heq; rw [hdiv, hmod] at d1; omega
        rw [hk_eq] at h1; exact Prod.ext (by omega) (by omega)
      have hle : V ≤ k_max / m + 1 := (hM_sol pq hpq).trans
        ((Finset.card_image_of_injOn hinj).symm.trans_le
          ((Finset.card_le_card hsub).trans_eq (Finset.card_range _)))
      exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.sub_le_of_le_add hle)
    have hdiff_eq : ∀ u₁ ∈ S pq, ∀ u₂ ∈ S pq, ((kOf u₁ : ℤ) - kOf u₂) * b' = f u₁ - f u₂ := by
      intro u₁ hu₁ u₂ hu₂
      have h1 := hkOf u₁ (hSpq_sub hu₁); have h2 := hkOf u₂ (hSpq_sub hu₂)
      dsimp only [f, b']; rw [h1.2.1, h1.2.2, h2.2.1, h2.2.2]; ring
    have hdiv1 : ¬ (pq.1 : ℤ) ∣ b' → ∀ u₁ ∈ S pq, ∀ u₂ ∈ S pq, (pq.1 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp (hP₁_prime _ hp1)).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.2.1
            (Finset.mem_filter.mp hu₂).2.2.1)).resolve_right hnd
    have hdiv2 : ¬ (pq.2 : ℤ) ∣ b' → ∀ u₁ ∈ S pq, ∀ u₂ ∈ S pq, (pq.2 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp (hP₂_prime _ hp2)).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.2.2
            (Finset.mem_filter.mp hu₂).2.2.2)).resolve_right hnd
    have hdiv4 : ¬ (p₄ : ℤ) ∣ b' → ∀ u₁ ∈ S pq, ∀ u₂ ∈ S pq, (p₄ : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp hp₄_prime).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.1
            (Finset.mem_filter.mp hu₂).2.1)).resolve_right hnd
    refine ⟨ℓ.1, hprim,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hbd1,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hbd2, hb'_leH, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnd1
      have hle := hk_step pq.1 (hP₁_prime _ hp1).pos (hdiv1 hnd1)
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd2⟩
    · intro hnd1 hnd4
      have hcop14 : IsCoprime (pq.1 : ℤ) (p₄ : ℤ) :=
        (Nat.coprime_primes (hP₁_prime _ hp1) hp₄_prime).mpr
          (fun heq ↦ hp₄_notP₁ (heq ▸ hp1)) |>.isCoprime
      have hle := hk_step (pq.1 * p₄) (Nat.mul_pos (hP₁_prime _ hp1).pos hp₄_prime.pos)
        fun u₁ hu₁ u₂ hu₂ ↦ by
          rw [Nat.cast_mul]
          exact hcop14.mul_dvd (hdiv1 hnd1 u₁ hu₁ u₂ hu₂) (hdiv4 hnd4 u₁ hu₁ u₂ hu₂)
      rw [← mul_assoc] at hle
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd2⟩
    · intro hnd2
      have hle := hk_step pq.2 (hP₂_prime _ hp2).pos (hdiv2 hnd2)
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd2⟩
    · intro hnd4
      have hle := hk_step p₄ hp₄_prime.pos (hdiv4 hnd4)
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
      have hk_lt : k_max < max L₁ L₂ := by
        rcases hprim.2 with h1 | ⟨_, h2⟩
        · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]) (le_max_left _ _)
        · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]) (le_max_right _ _)
      exact lt_of_le_of_lt hle hk_lt
  by_cases hker : ∃ d : ℤ × ℤ, IsPrimDir d ∧ V₁ * d.1.natAbs < L₁ ∧ V₁ * d.2.natAbs < L₂ ∧
      a₁ * d.1 + a₂ * d.2 = 0
  · right; left; exact hker
  push Not at hker
  by_cases hM1b0 : V₁ * (p₁_min * p₂_min) < max L₁ L₂
  · right; right; left; exact hM1b0
  right; right; right
  set S₁₄ := V₁ * p₁_min * p₄; set S₁ := V₁ * p₁_min; set S₂ := V₁ * p₂_min; set S₄ := V₁ * p₄
  set Dir₁_no4 := (primDirsInBox (L₁ / S₁₄) (L₂ / S₁₄)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set Dir₁_yes4 := (primDirsInBox (L₁ / S₁) (L₂ / S₁)).filter fun d ↦
    (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2 ∧
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set Dir₂ := (primDirsInBox (L₁ / S₂) (L₂ / S₂)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_ax := ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_no4 := (nonAxisPrimDirs (L₁ / S₄) (L₂ / S₄)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_yes4 := (nonAxisPrimDirs (L₁ / V₁) (L₂ / V₁)).filter fun d ↦
    (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2 ∧
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  let B₁a := Dir₁_no4.biUnion fun d ↦ P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let B₁b := Dir₁_yes4.biUnion fun d ↦ P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let B₂ := Dir₂.biUnion fun d ↦ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₂
  let Bax := D_ax.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let Bno4 := D_no4.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let Byes4 := D_yes4.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  have hM_cov : M ⊆ B₁a ∪ B₁b ∪ B₂ ∪ Bax ∪ Bno4 ∪ Byes4 := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    obtain ⟨d, hprim, hb1, hb2, hble, hnd1, hnd14, hnd2, hnd4, hnd12⟩ := hex_line pq hpq
    have hb_pos : 0 < (a₁ * d.1 + a₂ * d.2).natAbs := Int.natAbs_pos.mpr (hker d hprim hb1 hb2)
    by_cases h1 : (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
    · by_cases h2 : (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
      · by_cases hax : d.1 = 0 ∨ d.2 = 0
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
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
          have hx_pos : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
          have hmem_na : ∀ A B_y : ℕ, d.1.natAbs ≤ A → d.2.natAbs ≤ B_y →
              d ∈ nonAxisPrimDirs A B_y := fun A B_y ha hb ↦ by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hprim⟩
            by_cases hy_pos : 0 < d.2
            · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          by_cases h4 : (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,
              Finset.mem_filter.mpr ⟨hmem_na (L₁ / V₁) (L₂ / V₁)
                ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hb1.le))
                ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hb2.le)),
                h4, hb_pos, hble⟩,
              Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩)
          · obtain ⟨h41, h42⟩ := hnd4 h4
            have hS4_pos : 0 < S₄ := Nat.mul_pos hV₁ hp₄_prime.pos
            refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,
              Finset.mem_filter.mpr ⟨hmem_na (L₁ / S₄) (L₂ / S₄)
                ((Nat.le_div_iff_mul_le hS4_pos).mpr (by rw [mul_comm]; exact h41.le))
                ((Nat.le_div_iff_mul_le hS4_pos).mpr (by rw [mul_comm]; exact h42.le)),
                hb_pos, hble⟩,
              Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩))
      · obtain ⟨h21, h22⟩ := hnd2 h2
        have hS2_pos : 0 < S₂ := Nat.mul_pos hV₁ hp₂_min
        have h21' : S₂ * d.1.natAbs < L₁ :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₂_ge _ hp2))) h21
        have h22' : S₂ * d.2.natAbs < L₂ :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₂_ge _ hp2))) h22
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
            ⟨mem_primDirsInBox_of_bounds hprim
              ((Nat.le_div_iff_mul_le hS2_pos).mpr (by rw [mul_comm]; exact h21'.le))
              ((Nat.le_div_iff_mul_le hS2_pos).mpr (by rw [mul_comm]; exact h22'.le)),
             hb_pos, hble⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, hp2⟩⟩))))
    · by_cases h2 : (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
      · by_cases h4 : (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2
        · obtain ⟨h11, h12⟩ := hnd1 h1
          have hS1_pos : 0 < S₁ := Nat.mul_pos hV₁ hp₁_min
          have h11' : S₁ * d.1.natAbs < L₁ :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₁_ge _ hp1))) h11
          have h12' : S₁ * d.2.natAbs < L₂ :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₁_ge _ hp1))) h12
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,
              Finset.mem_filter.mpr ⟨mem_primDirsInBox_of_bounds hprim
                ((Nat.le_div_iff_mul_le hS1_pos).mpr (by rw [mul_comm]; exact h11'.le))
                ((Nat.le_div_iff_mul_le hS1_pos).mpr (by rw [mul_comm]; exact h12'.le)),
                h4, hb_pos, hble⟩,
              Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩)))))
        · obtain ⟨h141, h142⟩ := hnd14 h1 h4
          have hS14_pos : 0 < S₁₄ := Nat.mul_pos (Nat.mul_pos hV₁ hp₁_min) hp₄_prime.pos
          have h141' : S₁₄ * d.1.natAbs < L₁ := lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p₄ (Nat.mul_le_mul_left V₁
              (hP₁_ge _ hp1)))) h141
          have h142' : S₁₄ * d.2.natAbs < L₂ := lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p₄ (Nat.mul_le_mul_left V₁
              (hP₁_ge _ hp1)))) h142
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨d,
              Finset.mem_filter.mpr ⟨mem_primDirsInBox_of_bounds hprim
                ((Nat.le_div_iff_mul_le hS14_pos).mpr (by rw [mul_comm]; exact h141'.le))
                ((Nat.le_div_iff_mul_le hS14_pos).mpr (by rw [mul_comm]; exact h142'.le)),
                hb_pos, hble⟩,
              Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩)))))
      · exfalso
        exact hM1b0 (lt_of_le_of_lt
          (Nat.mul_le_mul_left V₁ (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₂_ge _ hp2))) (hnd12 h1 h2))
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
  have hB1a : B₁a.card ≤ (2 + 2 * (L₁ / S₁₄) * (L₂ / S₁₄)) * (P₁.card * D₂) := by
    calc B₁a.card ≤ ∑ d ∈ Dir₁_no4,
            (P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dir₁_no4, (P₁.card * D₂) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_left _ (hcap2_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = Dir₁_no4.card * (P₁.card * D₂) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 + 2 * (L₁ / S₁₄) * (L₂ / S₁₄)) * (P₁.card * D₂) :=
            Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (card_primDirsInBox_le _ _))
  have hB1b : B₁b.card ≤ (4 + 8 * ((L₁ / S₁) * (L₂ / S₁)) / p₄) * (P₁.card * D₂) := by
    have hcop4 : Nat.Coprime p₄ a₁.natAbs :=
      hp₄_prime.coprime_iff_not_dvd.mpr fun h ↦ hp₄_ndvd (Int.ofNat_dvd_left.mpr h)
    have hDir_le : Dir₁_yes4.card ≤ 4 + 8 * ((L₁ / S₁) * (L₂ / S₁)) / p₄ :=
      (Finset.card_le_card fun d hd ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.1⟩).trans
        (primDirsInBox_composite_card_le hp₄_prime.pos hcop4)
    calc B₁b.card ≤ ∑ d ∈ Dir₁_yes4,
            (P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dir₁_yes4, (P₁.card * D₂) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_left _ (hcap2_d d (Finset.mem_filter.mp hd).2.2.1
              (Finset.mem_filter.mp hd).2.2.2)
      _ = Dir₁_yes4.card * (P₁.card * D₂) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 + 8 * ((L₁ / S₁) * (L₂ / S₁)) / p₄) * (P₁.card * D₂) :=
            Nat.mul_le_mul_right _ hDir_le
  have hB2 : B₂.card ≤ (2 + 2 * (L₁ / S₂) * (L₂ / S₂)) * (D₁ * P₂.card) := by
    calc B₂.card ≤ ∑ d ∈ Dir₂,
            ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₂).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dir₂, (D₁ * P₂.card) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_right _ (hcap1_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = Dir₂.card * (D₁ * P₂.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 + 2 * (L₁ / S₂) * (L₂ / S₂)) * (D₁ * P₂.card) :=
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
  have hBno4 : Bno4.card ≤ ∑ d ∈ D_no4,
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
    Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _)
  have hByes4 : Byes4.card ≤ ∑ d ∈ D_yes4,
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
    Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _)
  have hunion : M.card ≤ B₁a.card + B₁b.card + B₂.card + Bax.card + Bno4.card + Byes4.card := by
    have h1 := (Finset.card_le_card hM_cov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (B₁a ∪ B₁b ∪ B₂ ∪ Bax) Bno4
    have h3 := Finset.card_union_le (B₁a ∪ B₁b ∪ B₂) Bax
    have h4 := Finset.card_union_le (B₁a ∪ B₁b) B₂
    have h5 := Finset.card_union_le B₁a B₁b
    omega
  omega

/-- Composite-modulus degree-sum bound on `D* ⊆ nonAxisPrimDirs A B_y` when every `d ∈ D*`
satisfies `p₄ ∣ a₁ * d.1 + a₂ * d.2`: summing `primDir_composite_card_le` over `m = p * p₄` yields
`Dstar.card * W₂ ≤ P₂.card * (2 + 8 * (A * B_y) / (p₂_min * p₄))`. -/
theorem primDir_p4_sum_deg_le {A B_y W₂ p₂_min p₄ : ℕ} {a₁ a₂ : ℤ}
    {P₂ : Finset ℕ} {Dstar : Finset (ℤ × ℤ)}
    (hp₂_min : 1 ≤ p₂_min) (hp₄_prime : Nat.Prime p₄) (hp₄_ndvd : ¬ (p₄ : ℤ) ∣ a₁)
    (hp₄_notP₂ : p₄ ∉ P₂)
    (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p) (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hP₂_ndvd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hDstar_sub : Dstar ⊆ nonAxisPrimDirs A B_y)
    (hDstar_p4 : ∀ d ∈ Dstar, (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    (hdeg₂ : ∀ d ∈ Dstar, W₂ ≤ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) :
    Dstar.card * W₂ ≤ P₂.card * (2 + 8 * (A * B_y) / (p₂_min * p₄)) := by
  have hsum : Dstar.card * W₂ ≤
      ∑ p ∈ P₂, (Dstar.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
    calc Dstar.card * W₂ = ∑ _d ∈ Dstar, W₂ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ Dstar, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
            Finset.sum_le_sum hdeg₂
      _ = ∑ p ∈ P₂, (Dstar.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
  have hterm : ∀ p ∈ P₂, (Dstar.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤
      2 + 8 * (A * B_y) / (p₂_min * p₄) := fun p hp ↦ by
    have hpr := hP₂_prime p hp
    have hcop_p : Nat.Coprime p a₁.natAbs :=
      hpr.coprime_iff_not_dvd.mpr fun h ↦ hP₂_ndvd p hp (Int.ofNat_dvd_left.mpr h)
    have hcop_4 : Nat.Coprime p₄ a₁.natAbs :=
      hp₄_prime.coprime_iff_not_dvd.mpr fun h ↦ hp₄_ndvd (Int.ofNat_dvd_left.mpr h)
    have hcop_p4 : IsCoprime (p : ℤ) (p₄ : ℤ) :=
      (Nat.coprime_primes hpr hp₄_prime).mpr (fun heq ↦ hp₄_notP₂ (heq ▸ hp)) |>.isCoprime
    have hsub : Dstar.filter (fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ⊆
        (nonAxisPrimDirs A B_y).filter fun d ↦ ((p * p₄ : ℕ) : ℤ) ∣ a₁ * d.1 + a₂ * d.2 := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdD, hdp⟩
      refine Finset.mem_filter.mpr ⟨hDstar_sub hdD, ?_⟩
      rw [Nat.cast_mul]; exact hcop_p4.mul_dvd hdp (hDstar_p4 d hdD)
    have hpack := primDir_composite_card_le (A := A) (B_y := B_y) (a₂ := a₂)
      (Nat.mul_pos hpr.pos hp₄_prime.pos) (hcop_p.mul_left hcop_4)
    have hdiv : 8 * (A * B_y) / (p * p₄) ≤ 8 * (A * B_y) / (p₂_min * p₄) :=
      Nat.div_le_div_left (Nat.mul_le_mul_right p₄ (hP₂_ge p hp))
        (Nat.mul_pos hp₂_min hp₄_prime.pos)
    exact ((Finset.card_le_card hsub).trans hpack).trans (Nat.add_le_add_left hdiv 2)
  exact hsum.trans ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, smul_eq_mul]))

end Papers.rank2_umans_wang_refutation

end
