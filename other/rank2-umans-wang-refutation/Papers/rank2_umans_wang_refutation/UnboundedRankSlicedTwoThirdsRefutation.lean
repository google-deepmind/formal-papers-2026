module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Papers.rank2_umans_wang_refutation.Rank2UmansWangRefutation
public import Papers.rank2_umans_wang_refutation.Rank3NestedFourBandRefutation
public import Papers.rank2_umans_wang_refutation.Rank3PlaneGeometry
public import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded-Rank `r ≥ 4` Sliced-2D to 3D-Dual Two-Thirds Refutation (`Theorem A2-1`)

This module extends the `τ < (2 / 3) * α - (7 / 2) * α ^ 2` Rank-3 refutation to completely
arbitrary unbounded GAP rank `r = S.dim + T.dim ≥ 4`, **doubling** PR #4's `α / 3` ceiling for
unbounded rank!

Given any arbitrary-rank strong divisor pair `(S, T)`:
* Extract a longest component `p_a ∈ S.components` (`L₁ = gapMaxSide S`) and a longest component
  `p_b ∈ T.components` (`L₂ = gapMaxSide T`),
* Extract a third longest remaining component `p_c` across `(S \ {p_a}) ∪ (T \ {p_b})` of length
  `L₃ = gapRank3ThirdSide S T` (or `L₃ = 1` if rank is `2`),
* Slice over the remaining outer fibers `Z_rest` (`1 ≤ |Z_rest| ≤ gapRank3OuterFiberCount S T`),
  applying the shared 4-band sliced-2D to 3D-dual engine with per-triple outer-fiber offsets `cOf`
  (`Rank3NestedFourBandRefutation.eventually_sliced_fourBand_floorAligned`).

## Main results

* `Papers.rank2_umans_wang_refutation.gapRank3ThirdSide` and `gapRank3OuterFiberCount`: third
  axis length `L₃` and outer-fiber multiplicity `F_rest` with
  `gapRank3ThirdSide S T * gapRank3OuterFiberCount S T = gapRank2FiberCount S T`.
* `Papers.rank2_umans_wang_refutation.Rank3SlicedStrongDivisorConjecture`: arbitrary unbounded-rank
  strong divisor conjecture with `L₃ ≤ n ^ τ₃` and `F_rest ≤ n ^ τ_rest`.
* `Papers.rank2_umans_wang_refutation.gap_rank3_slice_decomposition`: exact outer-fiber sliced 3D
  box decomposition of `S - T` for arbitrary unbounded rank `r ≥ 2`.
* `Papers.rank2_umans_wang_refutation.unboundedRank_sliced_twoThirds_refutation` (**Theorem A2-1**):
  for ALL `0 < α ≤ 1 / 13`, `0 ≤ τ₃`, `0 ≤ τ_rest` with
  `τ₃ + τ_rest < (2 / 3) * α - (7 / 2) * α ^ 2`, `τ_rest < (1 / 6) * α - (3 / 2) * α ^ 2`,
  `2 * β < 1 - (9 / 10) * α`, `2 * β + (τ₃ + τ_rest) < 1 - (1 / 3) * α - (7 / 2) * α ^ 2`, and
  `2 * β + 2 * τ_rest < 1 - (2 / 3) * α - 3 * α ^ 2`,
  `¬ Rank3SlicedStrongDivisorConjecture τ₃ τ_rest α β`.
* `Papers.rank2_umans_wang_refutation.unboundedRank_sliced_twoThirds_canonical` and
  `unboundedRank_breaks_alpha_over_3_ceiling`: canonical `β = (1 - α) / 2` and strictly
  super-Chebyshev (`2 * β > 1 - α`) corollaries breaking the `α / 3` ceiling for all `r ≥ 4`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### 1. Rank-3 Third Side, Outer Fiber Count, and Unbounded-Rank Conjecture -/

/-- Remaining component lengths of a GAP `G` after erasing one occurrence of its longest side
`gapMaxSide G`. -/
@[expose] def gapRemainingSideLengths (G : GeneralizedAP) : List ℕ :=
  (G.components.map fun p ↦ p.bound + 1).erase (gapMaxSide G)

/-- Third longest side length `L₃` among the remaining components of `S` and `T` after removing one
longest component from `S` and one longest component from `T` (equals `1` if `S.dim ≤ 1` and
`T.dim ≤ 1`). -/
@[expose] def gapRank3ThirdSide (S T : GeneralizedAP) : ℕ :=
  max ((gapRemainingSideLengths S).foldr max 1) ((gapRemainingSideLengths T).foldr max 1)

/-- Outer-fiber count `F_rest = (S.prodSize * T.prodSize) / (L₁ * L₂ * L₃)` after extracting the
longest side `L₁` of `S`, longest side `L₂` of `T`, and third longest remaining side `L₃`.
Equals `1` whenever `S.dim + T.dim ≤ 3`. -/
@[expose] def gapRank3OuterFiberCount (S T : GeneralizedAP) : ℕ :=
  (S.prodSize * T.prodSize) / (gapMaxSide S * gapMaxSide T * gapRank3ThirdSide S T)

/-- Arbitrary unbounded-rank (`r = S.dim + T.dim ≥ 2`) specialization of Umans and Wang's Strong
Divisor Conjecture parameterized by the third side `gapRank3ThirdSide S T ≤ n ^ τ₃` and the
remaining outer-fiber multiplicity `gapRank3OuterFiberCount S T ≤ n ^ τ_rest`. -/
@[expose] def Rank3SlicedStrongDivisorConjecture (τ₃ τ_rest α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ S T : GeneralizedAP,
      (gapRank3ThirdSide S T : ℝ) ≤ (n : ℝ) ^ τ₃ ∧
      (gapRank3OuterFiberCount S T : ℝ) ≤ (n : ℝ) ^ τ_rest ∧
      IsStrongDivisorPair n α β (o n) S T

/-- Monotonicity of `Rank3SlicedStrongDivisorConjecture` in `β`. -/
theorem rank3SlicedStrongDivisorConjecture_mono_beta {τ₃ τ_rest α β β' : ℝ}
    (hβ : β ≤ β') (h : Rank3SlicedStrongDivisorConjecture τ₃ τ_rest α β) :
    Rank3SlicedStrongDivisorConjecture τ₃ τ_rest α β' := by
  rcases h with ⟨o, ho0, hotend, hconj⟩
  refine ⟨o, ho0, hotend, fun N ↦ ?_⟩
  obtain ⟨n, hn, S, T, hL3, hF, h1, h2, h3, h4, h5, h6, h7, h8, hpS, hpT, hdiv⟩ :=
    hconj (max N 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hpow : (n : ℝ) ^ β ≤ (n : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hn1 hβ
  exact ⟨n, le_trans (le_max_left N 1) hn, S, T, hL3, hF, h1, h2, h3, h4, h5, h6, h7, h8,
    hpS.trans hpow, hpT.trans hpow, hdiv⟩

/-! ### 2. Exact Outer-Fiber Sliced 3D Box Decomposition for Arbitrary Rank -/

private theorem foldr_max_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    l₁.foldr max 1 = l₂.foldr max 1 := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap _ _ _ => simp only [List.foldr_cons, max_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem list_foldr_max_ge_one (l : List ℕ) : 1 ≤ l.foldr max 1 := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih => exact le_trans ih (le_max_right a _)

private theorem list_foldr_max_mem {l : List ℕ} (hl : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    l.foldr max 1 ∈ l := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      have ha : 1 ≤ a := hpos a (List.mem_cons_self ..)
      simp [max_eq_left ha]
    | cons b t' =>
      have hmem := ih (List.cons_ne_nil b t') (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
      have hstep : (a :: b :: t').foldr max 1 = max a ((b :: t').foldr max 1) := rfl
      rw [hstep]
      by_cases hle : a ≤ (b :: t').foldr max 1
      · rw [max_eq_right hle]; exact List.mem_cons_of_mem a hmem
      · rw [max_eq_left (by omega)]; exact List.mem_cons_self ..

private theorem mem_toFinset_append {l₁ l₂ : List ArithProg} {x : ℕ} :
    x ∈ (GeneralizedAP.mk (l₁ ++ l₂)).toFinset ↔
      ∃ u ∈ (GeneralizedAP.mk l₁).toFinset, ∃ v ∈ (GeneralizedAP.mk l₂).toFinset, u + v = x := by
  induction l₁ generalizing x with
  | nil => simp
  | cons p l₁ ih =>
    rw [List.cons_append, GeneralizedAP.mem_toFinset_cons]
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := ih.mp hy
      exact ⟨a + u, GeneralizedAP.mem_toFinset_cons.mpr ⟨a, ha, u, hu, rfl⟩, v, hv, by omega⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, ha, u', hu', rfl⟩ := GeneralizedAP.mem_toFinset_cons.mp hu
      exact ⟨a, ha, u' + v, ih.mpr ⟨u', hu', v, hv, rfl⟩, by omega⟩

private theorem exists_remove_component (g : GeneralizedAP) {p : ArithProg}
    (hp : p ∈ g.components) :
    ∃ g' : GeneralizedAP,
      (p.bound + 1) * g'.prodSize = g.prodSize ∧
      (g'.components.map fun q ↦ q.bound + 1).Perm
        ((g.components.map fun q ↦ q.bound + 1).erase (p.bound + 1)) ∧
      (∀ q ∈ g'.components, q ∈ g.components) ∧
      (∀ x ∈ g.toFinset, ∃ y ∈ g'.toFinset, ∃ j ≤ p.bound, x = y + p.start + j * p.step) ∧
      (∀ y ∈ g'.toFinset, ∀ j ≤ p.bound, y + p.start + j * p.step ∈ g.toFinset) := by
  rcases g with ⟨cs⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
  refine ⟨GeneralizedAP.mk (l₁ ++ l₂), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [GeneralizedAP.prodSize_append, GeneralizedAP.prodSize_cons]; ring
  · have hpm : ((l₁ ++ p :: l₂).map fun q ↦ q.bound + 1).Perm
        ((p.bound + 1) :: ((l₁ ++ l₂).map fun q ↦ q.bound + 1)) := by
      simp only [List.map_append, List.map_cons]
      exact List.perm_middle
    have he := hpm.erase (p.bound + 1)
    rw [List.erase_cons_head] at he
    exact he.symm
  · intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
  · intro x hx
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_toFinset_append.mp hx
    obtain ⟨w, hw, v, hv, rfl⟩ := GeneralizedAP.mem_toFinset_cons.mp hz
    obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hw
    exact ⟨u + v, mem_toFinset_append.mpr ⟨u, hu, v, hv, rfl⟩, j, hj, by omega⟩
  · intro y hy j hj
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_toFinset_append.mp hy
    refine mem_toFinset_append.mpr ⟨u, hu, (p.start + j * p.step) + v, ?_, by omega⟩
    exact GeneralizedAP.mem_toFinset_cons.mpr
      ⟨p.start + j * p.step, ArithProg.mem_toFinset.mpr ⟨j, hj, rfl⟩, v, hv, rfl⟩

/-- Exact outer-fiber sliced 3D box decomposition for arbitrary unbounded-rank strong divisor
pairs `(S, T)`: extracts a longest component of `S` (`L₁ = gapMaxSide S`), a longest component of
`T` (`L₂ = gapMaxSide T`), a third longest remaining component (`L₃ = gapRank3ThirdSide S T`), and
slices all remaining coordinates into a nonempty finite set `Z_rest ⊆ ℤ` with
`1 ≤ Z_rest.card ≤ gapRank3OuterFiberCount S T` and
`L₁ * L₂ * L₃ * Z_rest.card ≤ S.prodSize * T.prodSize`. -/
theorem gap_rank3_slice_decomposition {n H : ℕ} {α β δ : ℝ} {S T : GeneralizedAP}
    (hpair : IsStrongDivisorPair n α β δ S T)
    (hH : ∀ s ∈ S.toFinset, s ≤ H)
    (hHstepS : ∀ p ∈ S.components, p.step ≤ H)
    (hHstepT : ∀ p ∈ T.components, p.step ≤ H) :
    ∃ (Z_rest : Finset ℤ) (a₁ a₂ a₃ : ℤ),
      1 ≤ Z_rest.card ∧ Z_rest.card ≤ gapRank3OuterFiberCount S T ∧
      gapRank3OuterFiberCount S T *
        (gapMaxSide S * gapMaxSide T * gapRank3ThirdSide S T) = S.prodSize * T.prodSize ∧
      1 ≤ gapMaxSide S ∧ gapMaxSide S ≤ S.prodSize ∧
      1 ≤ gapMaxSide T ∧ gapMaxSide T ≤ T.prodSize ∧
      1 ≤ gapRank3ThirdSide S T ∧
      0 < a₁ ∧ a₁.natAbs ≤ H ∧ a₂ < 0 ∧ a₂.natAbs ≤ H ∧ a₃ ≠ 0 ∧ a₃.natAbs ≤ H ∧
      (∀ z ∈ Z_rest, ∀ u ∈ box3 (gapMaxSide S) (gapMaxSide T) (gapRank3ThirdSide S T),
        0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) ∧
      (∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
        ∃ z ∈ Z_rest, ∃ u ∈ box3 (gapMaxSide S) (gapMaxSide T) (gapRank3ThirdSide S T),
          (s : ℤ) - (t : ℤ) = z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) := by
  rcases hpair with ⟨hSne, hTne, _, _, hSp, hTp, _, _, _, _, hdiv⟩
  have hSmap_ne : (S.components.map fun p ↦ p.bound + 1) ≠ [] := by simp [hSne]
  have hTmap_ne : (T.components.map fun p ↦ p.bound + 1) ≠ [] := by simp [hTne]
  have hmemS : gapMaxSide S ∈ S.components.map fun p ↦ p.bound + 1 :=
    list_foldr_max_mem hSmap_ne (fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega)
  have hmemT : gapMaxSide T ∈ T.components.map fun p ↦ p.bound + 1 :=
    list_foldr_max_mem hTmap_ne (fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega)
  obtain ⟨p_a, hpa_mem, hpa_len⟩ := List.mem_map.mp hmemS
  obtain ⟨p_b, hpb_mem, hpb_len⟩ := List.mem_map.mp hmemT
  obtain ⟨S', hS'_prod, hS'_perm, hS'_sub, hS'_fwd, hS'_bwd⟩ := exists_remove_component S hpa_mem
  obtain ⟨T', hT'_prod, hT'_perm, hT'_sub, hT'_fwd, hT'_bwd⟩ := exists_remove_component T hpb_mem
  have hLa_pos : 1 ≤ gapMaxSide S := by omega
  have hLb_pos : 1 ≤ gapMaxSide T := by omega
  have hLa_le : gapMaxSide S ≤ S.prodSize := by
    rw [← hpa_len, ← hS'_prod]; exact Nat.le_mul_of_pos_right _ S'.prodSize_pos
  have hLb_le : gapMaxSide T ≤ T.prodSize := by
    rw [← hpb_len, ← hT'_prod]; exact Nat.le_mul_of_pos_right _ T'.prodSize_pos
  have hpa_pos : 0 < p_a.step := (hSp p_a hpa_mem).1
  have hpb_pos : 0 < p_b.step := (hTp p_b hpb_mem).1
  have hH_ge1 : 1 ≤ H := by
    obtain ⟨s₀, hs₀⟩ := S.toFinset_nonempty
    obtain ⟨t₀, ht₀⟩ := T.toFinset_nonempty
    have hpos := hdiv.1 _ ⟨s₀, hs₀, t₀, ht₀, rfl⟩
    have hle := hH s₀ hs₀
    omega
  have hL3_eq : gapRank3ThirdSide S T = max (gapMaxSide S') (gapMaxSide T') := by
    unfold gapRank3ThirdSide gapRemainingSideLengths
    rw [← hpa_len, ← hpb_len]
    unfold gapMaxSide
    rw [foldr_max_perm hS'_perm, foldr_max_perm hT'_perm]
  have hL3_pos : 1 ≤ gapRank3ThirdSide S T := by
    rw [hL3_eq]; exact le_trans (list_foldr_max_ge_one _) (le_max_left _ _)
  -- Three exhaustive cases for the third longest component across S' and T'.
  by_cases hS'ne : S'.components ≠ [] ∧ gapMaxSide T' ≤ gapMaxSide S'
  · -- Case 1: third longest component lies in S'.
    rcases hS'ne with ⟨hS'_ne, hT'_le_S'⟩
    have hL3_S' : gapRank3ThirdSide S T = gapMaxSide S' := by
      rw [hL3_eq, max_eq_left hT'_le_S']
    have hS'map_ne : (S'.components.map fun p ↦ p.bound + 1) ≠ [] := by simp [hS'_ne]
    have hmemS' : gapMaxSide S' ∈ S'.components.map fun p ↦ p.bound + 1 :=
      list_foldr_max_mem hS'map_ne (fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega)
    obtain ⟨p_c, hpc_mem, hpc_len⟩ := List.mem_map.mp hmemS'
    obtain ⟨S'', hS''_prod, _, _, hS''_fwd, hS''_bwd⟩ := exists_remove_component S' hpc_mem
    have hpc_in_S : p_c ∈ S.components := hS'_sub p_c hpc_mem
    have hpc_pos : 0 < p_c.step := (hSp p_c hpc_in_S).1
    have hmul_eq : (gapMaxSide S * gapMaxSide T * gapRank3ThirdSide S T) *
        (S''.prodSize * T'.prodSize) = S.prodSize * T.prodSize := by
      rw [hL3_S', ← hpa_len, ← hpb_len, ← hpc_len]
      calc (p_a.bound + 1) * (p_b.bound + 1) * (p_c.bound + 1) * (S''.prodSize * T'.prodSize)
          = ((p_a.bound + 1) * ((p_c.bound + 1) * S''.prodSize)) *
              ((p_b.bound + 1) * T'.prodSize) := by ring
        _ = S.prodSize * T.prodSize := by rw [hS''_prod, hS'_prod, hT'_prod]
    have hfib_eq : S''.prodSize * T'.prodSize = gapRank3OuterFiberCount S T := by
      unfold gapRank3OuterFiberCount
      rw [← hmul_eq, Nat.mul_div_right _ (Nat.mul_pos (Nat.mul_pos hLa_pos hLb_pos) hL3_pos)]
    have hmul_tot : gapRank3OuterFiberCount S T *
        (gapMaxSide S * gapMaxSide T * gapRank3ThirdSide S T) = S.prodSize * T.prodSize := by
      rw [← hfib_eq, mul_comm, hmul_eq]
    set Z_rest : Finset ℤ :=
      (S''.toFinset ×ˢ T'.toFinset).image fun st ↦
        (st.1 : ℤ) + (p_c.start : ℤ) + (p_a.start : ℤ) - ((st.2 : ℤ) + (p_b.start : ℤ))
    have hZ_ne : Z_rest.Nonempty := (S''.toFinset_nonempty.product T'.toFinset_nonempty).image _
    have hZ_le : Z_rest.card ≤ gapRank3OuterFiberCount S T := by
      rw [← hfib_eq]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul S''.card_toFinset_le_prodSize T'.card_toFinset_le_prodSize
    refine ⟨Z_rest, (p_a.step : ℤ), -(p_b.step : ℤ), (p_c.step : ℤ),
      Finset.card_pos.mpr hZ_ne, hZ_le, hmul_tot,
      hLa_pos, hLa_le, hLb_pos, hLb_le, hL3_pos,
      by omega, by simpa using hHstepS p_a hpa_mem,
      by omega, by simpa using hHstepT p_b hpb_mem,
      by omega, by simpa using hHstepS p_c hpc_in_S, ?_, ?_⟩
    · intro z hz u hu
      rcases Finset.mem_image.mp hz with ⟨⟨s'', t'⟩, hst, rfl⟩
      rcases Finset.mem_product.mp hst with ⟨hs'', ht'⟩
      rcases Finset.mem_product.mp hu with ⟨hu1, hu23⟩
      rcases Finset.mem_product.mp hu23 with ⟨hu2, hu3⟩
      have hj1 : u.1 ≤ p_a.bound := by have := Finset.mem_range.mp hu1; omega
      have hj2 : u.2.1 ≤ p_b.bound := by have := Finset.mem_range.mp hu2; omega
      have hj3 : u.2.2 ≤ p_c.bound := by have := Finset.mem_range.mp hu3; omega
      set s' := s'' + p_c.start + u.2.2 * p_c.step
      set s := s' + p_a.start + u.1 * p_a.step
      set t := t' + p_b.start + u.2.1 * p_b.step
      have hs : s ∈ S.toFinset := hS'_bwd s' (hS''_bwd s'' hs'' u.2.2 hj3) u.1 hj1
      have ht : t ∈ T.toFinset := hT'_bwd t' ht' u.2.1 hj2
      have heq : ((s'' : ℤ) + (p_c.start : ℤ) + (p_a.start : ℤ) - ((t' : ℤ) + (p_b.start : ℤ))) +
          (p_a.step : ℤ) * (u.1 : ℤ) + -(p_b.step : ℤ) * (u.2.1 : ℤ) +
          (p_c.step : ℤ) * (u.2.2 : ℤ) = (s : ℤ) - (t : ℤ) := by
        dsimp only [s, s', t]; push_cast; ring
      rw [heq]
      exact ⟨hdiv.1 _ ⟨s, hs, t, ht, rfl⟩, by have := hH s hs; omega⟩
    · intro s hs t ht
      obtain ⟨s', hs', j₁, hj₁, rfl⟩ := hS'_fwd s hs
      obtain ⟨s'', hs'', j₃, hj₃, rfl⟩ := hS''_fwd s' hs'
      obtain ⟨t', ht', j₂, hj₂, rfl⟩ := hT'_fwd t ht
      refine ⟨(s'' : ℤ) + (p_c.start : ℤ) + (p_a.start : ℤ) - ((t' : ℤ) + (p_b.start : ℤ)),
        Finset.mem_image.mpr ⟨(s'', t'), Finset.mem_product.mpr ⟨hs'', ht'⟩, rfl⟩,
        (j₁, j₂, j₃), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_range.mpr (by dsimp only; omega)⟩⟩,
        by push_cast; ring⟩
  · by_cases hT'ne : T'.components ≠ []
    · -- Case 2: third longest component lies in T'.
      have hS'_le_T' : gapMaxSide S' ≤ gapMaxSide T' := by
        by_cases hS'e : S'.components = []
        · have : gapMaxSide S' = 1 := by unfold gapMaxSide; rw [hS'e]; rfl
          rw [this]; exact list_foldr_max_ge_one _
        · push Not at hS'ne; exact (hS'ne hS'e).le
      have hL3_T' : gapRank3ThirdSide S T = gapMaxSide T' := by
        rw [hL3_eq, max_eq_right hS'_le_T']
      have hT'map_ne : (T'.components.map fun p ↦ p.bound + 1) ≠ [] := by simp [hT'ne]
      have hmemT' : gapMaxSide T' ∈ T'.components.map fun p ↦ p.bound + 1 :=
        list_foldr_max_mem hT'map_ne
          (fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega)
      obtain ⟨p_c, hpc_mem, hpc_len⟩ := List.mem_map.mp hmemT'
      obtain ⟨T'', hT''_prod, _, _, hT''_fwd, hT''_bwd⟩ := exists_remove_component T' hpc_mem
      have hpc_in_T : p_c ∈ T.components := hT'_sub p_c hpc_mem
      have hpc_pos : 0 < p_c.step := (hTp p_c hpc_in_T).1
      have hmul_eq : (gapMaxSide S * gapMaxSide T * gapRank3ThirdSide S T) *
          (S'.prodSize * T''.prodSize) = S.prodSize * T.prodSize := by
        rw [hL3_T', ← hpa_len, ← hpb_len, ← hpc_len]
        calc (p_a.bound + 1) * (p_b.bound + 1) * (p_c.bound + 1) * (S'.prodSize * T''.prodSize)
            = ((p_a.bound + 1) * S'.prodSize) *
                ((p_b.bound + 1) * ((p_c.bound + 1) * T''.prodSize)) := by ring
          _ = S.prodSize * T.prodSize := by rw [hT''_prod, hS'_prod, hT'_prod]
      have hfib_eq : S'.prodSize * T''.prodSize = gapRank3OuterFiberCount S T := by
        unfold gapRank3OuterFiberCount
        rw [← hmul_eq, Nat.mul_div_right _ (Nat.mul_pos (Nat.mul_pos hLa_pos hLb_pos) hL3_pos)]
      have hmul_tot : gapRank3OuterFiberCount S T *
          (gapMaxSide S * gapMaxSide T * gapRank3ThirdSide S T) = S.prodSize * T.prodSize := by
        rw [← hfib_eq, mul_comm, hmul_eq]
      set Z_rest : Finset ℤ :=
        (S'.toFinset ×ˢ T''.toFinset).image fun st ↦
          (st.1 : ℤ) + (p_a.start : ℤ) - ((st.2 : ℤ) + (p_c.start : ℤ) + (p_b.start : ℤ))
      have hZ_ne : Z_rest.Nonempty := (S'.toFinset_nonempty.product T''.toFinset_nonempty).image _
      have hZ_le : Z_rest.card ≤ gapRank3OuterFiberCount S T := by
        rw [← hfib_eq]
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product]
        exact Nat.mul_le_mul S'.card_toFinset_le_prodSize T''.card_toFinset_le_prodSize
      refine ⟨Z_rest, (p_a.step : ℤ), -(p_b.step : ℤ), -(p_c.step : ℤ),
        Finset.card_pos.mpr hZ_ne, hZ_le, hmul_tot,
        hLa_pos, hLa_le, hLb_pos, hLb_le, hL3_pos,
        by omega, by simpa using hHstepS p_a hpa_mem,
        by omega, by simpa using hHstepT p_b hpb_mem,
        by omega, by simpa using hHstepT p_c hpc_in_T, ?_, ?_⟩
      · intro z hz u hu
        rcases Finset.mem_image.mp hz with ⟨⟨s', t''⟩, hst, rfl⟩
        rcases Finset.mem_product.mp hst with ⟨hs', ht''⟩
        rcases Finset.mem_product.mp hu with ⟨hu1, hu23⟩
        rcases Finset.mem_product.mp hu23 with ⟨hu2, hu3⟩
        have hj1 : u.1 ≤ p_a.bound := by have := Finset.mem_range.mp hu1; omega
        have hj2 : u.2.1 ≤ p_b.bound := by have := Finset.mem_range.mp hu2; omega
        have hj3 : u.2.2 ≤ p_c.bound := by have := Finset.mem_range.mp hu3; omega
        set s := s' + p_a.start + u.1 * p_a.step
        set t' := t'' + p_c.start + u.2.2 * p_c.step
        set t := t' + p_b.start + u.2.1 * p_b.step
        have hs : s ∈ S.toFinset := hS'_bwd s' hs' u.1 hj1
        have ht : t ∈ T.toFinset := hT'_bwd t' (hT''_bwd t'' ht'' u.2.2 hj3) u.2.1 hj2
        have heq : ((s' : ℤ) + (p_a.start : ℤ) - ((t'' : ℤ) + (p_c.start : ℤ) + (p_b.start : ℤ))) +
            (p_a.step : ℤ) * (u.1 : ℤ) + -(p_b.step : ℤ) * (u.2.1 : ℤ) +
            -(p_c.step : ℤ) * (u.2.2 : ℤ) = (s : ℤ) - (t : ℤ) := by
          dsimp only [s, t', t]; push_cast; ring
        rw [heq]
        exact ⟨hdiv.1 _ ⟨s, hs, t, ht, rfl⟩, by have := hH s hs; omega⟩
      · intro s hs t ht
        obtain ⟨s', hs', j₁, hj₁, rfl⟩ := hS'_fwd s hs
        obtain ⟨t', ht', j₂, hj₂, rfl⟩ := hT'_fwd t ht
        obtain ⟨t'', ht'', j₃, hj₃, rfl⟩ := hT''_fwd t' ht'
        refine ⟨(s' : ℤ) + (p_a.start : ℤ) - ((t'' : ℤ) + (p_c.start : ℤ) + (p_b.start : ℤ)),
          Finset.mem_image.mpr ⟨(s', t''), Finset.mem_product.mpr ⟨hs', ht''⟩, rfl⟩,
          (j₁, j₂, j₃), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_range.mpr (by dsimp only; omega)⟩⟩,
          by push_cast; ring⟩
    · -- Case 3: both S' and T' are empty (rank-2 pair); L₃ = 1, F_rest = 1, dummy step a₃ = 1.
      push Not at hT'ne
      have hS'e : S'.components = [] := by
        by_contra hne
        have hT'1 : gapMaxSide T' = 1 := by unfold gapMaxSide; rw [hT'ne]; rfl
        exact hS'ne ⟨hne, by rw [hT'1]; exact list_foldr_max_ge_one _⟩
      have hL3_1 : gapRank3ThirdSide S T = 1 := by
        rw [hL3_eq]; unfold gapMaxSide; rw [hS'e, hT'ne]; rfl
      have hS'p1 : S'.prodSize = 1 := by
        rcases S' with ⟨cs⟩; subst hS'e; exact GeneralizedAP.prodSize_nil
      have hT'p1 : T'.prodSize = 1 := by
        rcases T' with ⟨ct⟩; subst hT'ne; exact GeneralizedAP.prodSize_nil
      have hmul_eq : (gapMaxSide S * gapMaxSide T * gapRank3ThirdSide S T) * 1 =
          S.prodSize * T.prodSize := by
        rw [hL3_1, mul_one, mul_one, ← hpa_len, ← hpb_len]
        have h1 : p_a.bound + 1 = S.prodSize := by rw [← hS'_prod, hS'p1, mul_one]
        have h2 : p_b.bound + 1 = T.prodSize := by rw [← hT'_prod, hT'p1, mul_one]
        rw [h1, h2]
      have hfib_1 : gapRank3OuterFiberCount S T = 1 := by
        unfold gapRank3OuterFiberCount
        rw [← hmul_eq, Nat.mul_div_right _ (Nat.mul_pos (Nat.mul_pos hLa_pos hLb_pos) hL3_pos)]
      set Z_rest : Finset ℤ := {(p_a.start : ℤ) - (p_b.start : ℤ)}
      refine ⟨Z_rest, (p_a.step : ℤ), -(p_b.step : ℤ), 1,
        by simp [Z_rest], by simp [Z_rest, hfib_1], by rw [hfib_1, one_mul, ← hmul_eq, mul_one],
        hLa_pos, hLa_le, hLb_pos, hLb_le, hL3_pos,
        by omega, by simpa using hHstepS p_a hpa_mem,
        by omega, by simpa using hHstepT p_b hpb_mem,
        by omega, by simpa using hH_ge1, ?_, ?_⟩
      · intro z hz u hu
        have hz_eq : z = (p_a.start : ℤ) - (p_b.start : ℤ) := Finset.mem_singleton.mp hz
        rcases Finset.mem_product.mp hu with ⟨hu1, hu23⟩
        rcases Finset.mem_product.mp hu23 with ⟨hu2, hu3⟩
        have hj1 : u.1 ≤ p_a.bound := by have := Finset.mem_range.mp hu1; omega
        have hj2 : u.2.1 ≤ p_b.bound := by have := Finset.mem_range.mp hu2; omega
        have hj3 : u.2.2 = 0 := by have := Finset.mem_range.mp hu3; omega
        have hs'0 : (0 : ℕ) ∈ S'.toFinset := by rcases S' with ⟨cs⟩; subst hS'e; simp
        have ht'0 : (0 : ℕ) ∈ T'.toFinset := by rcases T' with ⟨cs⟩; subst hT'ne; simp
        set s := 0 + p_a.start + u.1 * p_a.step
        set t := 0 + p_b.start + u.2.1 * p_b.step
        have hs : s ∈ S.toFinset := hS'_bwd 0 hs'0 u.1 hj1
        have ht : t ∈ T.toFinset := hT'_bwd 0 ht'0 u.2.1 hj2
        have heq : z + (p_a.step : ℤ) * (u.1 : ℤ) + -(p_b.step : ℤ) * (u.2.1 : ℤ) +
            (1 : ℤ) * (u.2.2 : ℤ) = (s : ℤ) - (t : ℤ) := by
          rw [hz_eq, hj3]; dsimp only [s, t]; push_cast; ring
        rw [heq]
        exact ⟨hdiv.1 _ ⟨s, hs, t, ht, rfl⟩, by have := hH s hs; omega⟩
      · intro s hs t ht
        obtain ⟨s', hs', j₁, hj₁, rfl⟩ := hS'_fwd s hs
        obtain ⟨t', ht', j₂, hj₂, rfl⟩ := hT'_fwd t ht
        have hs'0 : s' = 0 := by rcases S' with ⟨cs⟩; subst hS'e; simpa using hs'
        have ht'0 : t' = 0 := by rcases T' with ⟨cs⟩; subst hT'ne; simpa using ht'
        refine ⟨(p_a.start : ℤ) - (p_b.start : ℤ), Finset.mem_singleton_self _,
          (j₁, j₂, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_range.mpr (by dsimp only; omega)⟩⟩,
          by rw [hs'0, ht'0]; push_cast; ring⟩

/-! ### 3. Flagship Theorem A2-1 (Unbounded Rank `r ≥ 4` Two-Thirds Ceiling) -/

/-- **Theorem A2-1 (Unbounded-Rank `r ≥ 4` Doubled-Ceiling Refutation):**
For EVERY `0 < α ≤ 1 / 13`, EVERY `0 ≤ τ₃`, `0 ≤ τ_rest` satisfying
`τ₃ + τ_rest < (2 / 3) * α - (7 / 2) * α ^ 2` and `τ_rest < (1 / 6) * α - (3 / 2) * α ^ 2`, and
EVERY `β` satisfying `2 * β < 1 - (9 / 10) * α`,
`2 * β + (τ₃ + τ_rest) < 1 - (1 / 3) * α - (7 / 2) * α ^ 2`, and
`2 * β + 2 * τ_rest < 1 - (2 / 3) * α - 3 * α ^ 2`,
there is NO asymptotic family of arbitrary-rank strong divisor pairs `(S, T)` with
`gapRank3ThirdSide S T ≤ n ^ τ₃` and `gapRank3OuterFiberCount S T ≤ n ^ τ_rest`.

This doubles PR #4's `α / 3` ceiling for arbitrary unbounded rank `r ≥ 4` to `(2 / 3) * α`! -/
theorem unboundedRank_sliced_twoThirds_refutation
    (α β τ₃ τ_rest : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / 13)
    (hτ₃ : 0 ≤ τ₃) (hτr : 0 ≤ τ_rest)
    (hτ_tot : τ₃ + τ_rest < (2 / 3) * α - (7 / 2) * α ^ 2)
    (hτr_hi : τ_rest < (1 / 6) * α - (3 / 2) * α ^ 2)
    (hβ₁ : 2 * β < 1 - (9 / 10) * α)
    (hβ₂ : 2 * β + (τ₃ + τ_rest) < 1 - (1 / 3) * α - (7 / 2) * α ^ 2)
    (hβ₃ : 2 * β + 2 * τ_rest < 1 - (2 / 3) * α - 3 * α ^ 2) :
    ¬ Rank3SlicedStrongDivisorConjecture τ₃ τ_rest α β := by
  intro hconj0
  set β' := max β ((1 - α) / 2)
  have hconj : Rank3SlicedStrongDivisorConjecture τ₃ τ_rest α β' :=
    rank3SlicedStrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  have h2β'_lo : 1 - α ≤ 2 * β' := by linarith [le_max_right β ((1 - α) / 2)]
  have h2β'_hi : 2 * β' < 1 - (9 / 10) * α := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    exact ⟨hβ₁, by linarith⟩
  have h2β'τ : 2 * β' + (τ₃ + τ_rest) < 1 - (1 / 3) * α - (7 / 2) * α ^ 2 := by
    dsimp only [β']
    rcases max_cases β ((1 - α) / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have h2β'τr : 2 * β' + 2 * τ_rest < 1 - (2 / 3) * α - 3 * α ^ 2 := by
    dsimp only [β']
    rcases max_cases β ((1 - α) / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hev := eventually_sliced_fourBand_floorAligned hα₀ hα hτ₃ hτr
    h2β'_lo h2β'_hi h2β'τ h2β'τr
  rcases hconj with ⟨_, _, _, hwit⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop (1 : ℕ)))
  obtain ⟨n, hnN, S, T, hL3_bd, hF_bd, hpair⟩ := hwit N
  obtain ⟨hcontra, hn1⟩ := hN n hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set H := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  have hH_exp : (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := Nat.floor_le (Real.exp_nonneg _)
  obtain ⟨Z_rest, a₁, a₂, a₃, hZ1, hZ_le, hprod_eq, hLa1, hLaS, hLb1, hLbT, hL31,
    ha₁_pos, ha₁_H, ha₂_neg, ha₂_H, ha₃_ne, ha₃_H, hB_val, hrepr⟩ :=
    gap_rank3_slice_decomposition (H := H) hpair
      (fun s hs ↦ Nat.le_floor (hpair.2.2.2.2.2.2.1 s hs).2)
      (fun p hp ↦ Nat.le_floor (hpair.2.2.2.2.1 p hp).2.2)
      (fun p hp ↦ Nat.le_floor (hpair.2.2.2.2.2.1 p hp).2.2)
  have hZ_r : (Z_rest.card : ℝ) ≤ (n : ℝ) ^ τ_rest := (Nat.cast_le.mpr hZ_le).trans hF_bd
  have hL₁_r : (gapMaxSide S : ℝ) ≤ (n : ℝ) ^ β' :=
    (Nat.cast_le.mpr hLaS).trans hpair.2.2.2.2.2.2.2.2.1
  have hL₂_r : (gapMaxSide T : ℝ) ≤ (n : ℝ) ^ β' :=
    (Nat.cast_le.mpr hLbT).trans hpair.2.2.2.2.2.2.2.2.2.1
  have hL123F_r :
      ((gapMaxSide S * gapMaxSide T * gapRank3ThirdSide S T * Z_rest.card : ℕ) : ℝ) ≤
        (n : ℝ) ^ (2 * β') := by
    have hnat : gapMaxSide S * gapMaxSide T * gapRank3ThirdSide S T * Z_rest.card ≤
        S.prodSize * T.prodSize := by
      rw [← hprod_eq, mul_comm (gapRank3OuterFiberCount S T)]
      exact Nat.mul_le_mul_left _ hZ_le
    refine (Nat.cast_le.mpr hnat).trans ?_
    rw [Nat.cast_mul]
    have hm := mul_le_mul hpair.2.2.2.2.2.2.2.2.1 hpair.2.2.2.2.2.2.2.2.2.1
      (Nat.cast_nonneg _) (by positivity)
    rwa [← Real.rpow_add hn_pos, ← two_mul] at hm
  refine hcontra Z_rest (gapMaxSide S) (gapMaxSide T) (gapRank3ThirdSide S T) H a₁ a₂ a₃
    hZ1 hZ_r hLa1 hLb1 hL31 ha₁_pos ha₁_H ha₂_neg ha₂_H ha₃_ne ha₃_H hH_exp
    hL₁_r hL₂_r hL3_bd hL123F_r hB_val (fun i hi1 hin ↦ ?_)
  obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hd⟩ := hpair.2.2.2.2.2.2.2.2.2.2.2 i hi1 hin
  obtain ⟨z, hz, u, hu, heq⟩ := hrepr s hs t ht
  exact ⟨z, hz, u, hu, by rwa [← heq]⟩

/-- **Canonical-Threshold Theorem A2-1 (`β = (1 - α) / 2`):**
At the canonical Chebyshev threshold `2 * β = 1 - α`, arbitrary unbounded-rank strong divisor pairs
are refuted whenever `τ₃ + τ_rest < (2 / 3) * α - (7 / 2) * α ^ 2` and
`τ_rest < (1 / 6) * α - (3 / 2) * α ^ 2` for all `0 < α ≤ 1 / 13`. -/
theorem unboundedRank_sliced_twoThirds_canonical
    (α τ₃ τ_rest : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / 13)
    (hτ₃ : 0 ≤ τ₃) (hτr : 0 ≤ τ_rest)
    (hτ_tot : τ₃ + τ_rest < (2 / 3) * α - (7 / 2) * α ^ 2)
    (hτr_hi : τ_rest < (1 / 6) * α - (3 / 2) * α ^ 2) :
    ¬ Rank3SlicedStrongDivisorConjecture τ₃ τ_rest α ((1 - α) / 2) :=
  unboundedRank_sliced_twoThirds_refutation α ((1 - α) / 2) τ₃ τ_rest hα₀ hα hτ₃ hτr
    hτ_tot hτr_hi (by linarith) (by linarith) (by linarith)

/-- **Super-Chebyshev Unbounded-Rank Ceiling-Breaking Corollary:**
For EVERY `0 < α ≤ 1 / 13`, EVERY `0 ≤ τ₃`, `0 ≤ τ_rest` with
`τ₃ + τ_rest < (2 / 3) * α - (7 / 2) * α ^ 2` and `τ_rest < (1 / 6) * α - (3 / 2) * α ^ 2`,
there exists a strictly super-Chebyshev exponent `β` (`1 - α < 2 * β`) refuting
`Rank3SlicedStrongDivisorConjecture τ₃ τ_rest α β`. -/
theorem unboundedRank_breaks_alpha_over_3_ceiling
    (α τ₃ τ_rest : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / 13)
    (hτ₃ : 0 ≤ τ₃) (hτr : 0 ≤ τ_rest)
    (hτ_tot : τ₃ + τ_rest < (2 / 3) * α - (7 / 2) * α ^ 2)
    (hτr_hi : τ_rest < (1 / 6) * α - (3 / 2) * α ^ 2) :
    ∃ β : ℝ, 1 - α < 2 * β ∧ ¬ Rank3SlicedStrongDivisorConjecture τ₃ τ_rest α β := by
  set δ := min (min (((2 / 3) * α - (7 / 2) * α ^ 2 - (τ₃ + τ_rest)) / 2)
    ((1 / 3) * α - 3 * α ^ 2 - 2 * τ_rest)) ((1 / 20) * α)
  have hδ_pos : 0 < δ := by
    have h1 : 0 < (2 / 3) * α - (7 / 2) * α ^ 2 - (τ₃ + τ_rest) := by linarith
    have h2 : 0 < (1 / 3) * α - 3 * α ^ 2 - 2 * τ_rest := by linarith
    positivity
  have hδ1 : δ ≤ ((2 / 3) * α - (7 / 2) * α ^ 2 - (τ₃ + τ_rest)) / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (1 / 3) * α - 3 * α ^ 2 - 2 * τ_rest :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ (1 / 20) * α := min_le_right _ _
  refine ⟨(1 - α + δ / 2) / 2, by linarith, ?_⟩
  exact unboundedRank_sliced_twoThirds_refutation α ((1 - α + δ / 2) / 2) τ₃ τ_rest
    hα₀ hα hτ₃ hτr hτ_tot hτr_hi (by linarith) (by linarith) (by linarith)

/-! ### 4. Concrete Super-Chebyshev Unbounded-Rank Rational Corollaries -/

/-- Concrete unbounded-rank (`r ≥ 4`) super-Chebyshev refutation at `α = 1 / 200`,
`τ₃ = 27 / 10000`, `τ_rest = 1 / 2000` (`τ₃ + τ_rest = 0.6400 * α`, nearly 2x PR #4's `α / 3`!),
`2 * β = 1 - 1 / 200 + 1 / 25000 > 1 - α`. -/
theorem unboundedRank_concrete_one_twohundredth :
    ¬ Rank3SlicedStrongDivisorConjecture (27 / 10000) (1 / 2000) (1 / 200) (6219 / 12500) :=
  unboundedRank_sliced_twoThirds_refutation (1 / 200) (6219 / 12500) (27 / 10000) (1 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete unbounded-rank (`r ≥ 4`) super-Chebyshev refutation at `α = 1 / 100`,
`τ₃ = 1 / 200`, `τ_rest = 1 / 1000` (`τ₃ + τ_rest = 0.6000 * α`),
`2 * β = 1 - 1 / 100 + 3 / 10000 > 1 - α`. -/
theorem unboundedRank_concrete_one_hundredth :
    ¬ Rank3SlicedStrongDivisorConjecture (1 / 200) (1 / 1000) (1 / 100) (9903 / 20000) :=
  unboundedRank_sliced_twoThirds_refutation (1 / 100) (9903 / 20000) (1 / 200) (1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete unbounded-rank (`r ≥ 4`) super-Chebyshev refutation at `α = 1 / 25`,
`τ₃ = 43 / 2500`, `τ_rest = 2 / 625` (`τ₃ + τ_rest = 0.5100 * α`),
`2 * β = 1 - 1 / 25 + 6 / 10000 > 1 - α`. -/
theorem unboundedRank_concrete_one_twentyfifth :
    ¬ Rank3SlicedStrongDivisorConjecture (43 / 2500) (2 / 625) (1 / 25) (4803 / 10000) :=
  unboundedRank_sliced_twoThirds_refutation (1 / 25) (4803 / 10000) (43 / 2500) (2 / 625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Constructive intended-domain non-vacuousness witness: genuine rank-4 GAP pair
(`S.dim = 2, T.dim = 2`, `gapRank3ThirdSide S T = 2 > 1`, `gapRank3OuterFiberCount S T = 2 > 1`,
all steps `= 1 > 0`) witnessing `Rank3SlicedStrongDivisorConjecture 1 1 1 2`. -/
private theorem rank3Sliced_witness_nonvacuous :
    Rank3SlicedStrongDivisorConjecture 1 1 1 2 := by
  let o : ℕ → ℝ := fun n ↦ if n ≤ 2 then 0 else Real.log 3 / Real.log (n : ℝ)
  have ho_nn : ∀ n, 0 ≤ o n := fun n ↦ by
    dsimp only [o]
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg (Real.log_nonneg (by norm_num))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  have ho_tend : Filter.Tendsto o Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log 3 / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact h1.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
      dsimp only [o]; split_ifs <;> first | omega | rfl)
  refine ⟨o, ho_nn, ho_tend, fun N ↦ ?_⟩
  let n : ℕ := max N 16
  have hnN : N ≤ n := le_max_left _ _
  have hn16 : 16 ≤ n := le_max_right _ _
  let S : GeneralizedAP := ⟨[⟨5, 1, n - 1⟩, ⟨1, 1, 1⟩]⟩
  let T : GeneralizedAP := ⟨[⟨2, 1, 1⟩, ⟨1, 1, 1⟩]⟩
  have hSdim : S.dim = 2 := by rw [GeneralizedAP.dim_eq_length]; rfl
  have hTdim : T.dim = 2 := by rw [GeneralizedAP.dim_eq_length]; rfl
  have hSprod : S.prodSize = 2 * n := by
    simp only [S, GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil]; omega
  have hTprod : T.prodSize = 4 := by
    simp only [T, GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil]
  have hSmax : gapMaxSide S = n := by
    unfold gapMaxSide; simp only [S, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    omega
  have hTmax : gapMaxSide T = 2 := rfl
  have hSrem : gapRemainingSideLengths S = [2] := by
    unfold gapRemainingSideLengths
    rw [hSmax]
    have hlen : n - 1 + 1 = n := by omega
    simp only [S, List.map_cons, List.map_nil, hlen, List.erase_cons_head]
  have hTrem : gapRemainingSideLengths T = [2] := rfl
  have hL3 : gapRank3ThirdSide S T = 2 := by
    unfold gapRank3ThirdSide; rw [hSrem, hTrem]; rfl
  have hFrest : gapRank3OuterFiberCount S T = 2 := by
    unfold gapRank3OuterFiberCount
    rw [hSprod, hTprod, hSmax, hTmax, hL3]
    have heq : 2 * n * 4 = (n * 2 * 2) * 2 := by ring
    rw [heq]
    exact Nat.mul_div_right 2 (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ho_eq : o n = Real.log 3 / Real.log (n : ℝ) := by
    dsimp only [o]; split_ifs <;> first | omega | rfl
  have hno : (n : ℝ) ^ o n = 3 := by
    rw [ho_eq, Real.rpow_def_of_pos hnr_pos,
      mul_div_cancel₀ _ hlogn_pos.ne', Real.exp_log (by norm_num)]
  have hexp_ge : (n : ℝ) + 7 ≤ Real.exp ((n : ℝ) ^ (1 : ℝ)) := by
    rw [Real.rpow_one]
    have hq := Real.quadratic_le_exp_of_nonneg hnr_pos.le
    have hn16r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    nlinarith
  refine ⟨n, hnN, S, T,
    by rw [hL3, Real.rpow_one]; exact_mod_cast (by omega : 2 ≤ n),
    by rw [hFrest, Real.rpow_one]; exact_mod_cast (by omega : 2 ≤ n),
    List.cons_ne_nil _ _, List.cons_ne_nil _ _,
    by rw [hSdim, hno]; norm_num, by rw [hTdim, hno]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      · dsimp only; refine ⟨by omega, by push_cast; linarith, by push_cast; linarith⟩
  · intro p hp
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      · dsimp only; refine ⟨by omega, by push_cast; linarith, by push_cast; linarith⟩
  · intro s hs
    rw [GeneralizedAP.mem_toFinset_cons] at hs
    obtain ⟨a, ha, u, hu, rfl⟩ := hs
    rw [GeneralizedAP.toFinset_singleton] at hu
    obtain ⟨i, hi, rfl⟩ := ArithProg.mem_toFinset.mp ha
    obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hu
    dsimp only at hi hj ⊢
    have hle : ((5 + i * 1 + (1 + j * 1) : ℕ) : ℝ) ≤ (n : ℝ) + 7 := by
      exact_mod_cast (by omega : 5 + i * 1 + (1 + j * 1) ≤ n + 7)
    exact ⟨by omega, by linarith⟩
  · intro t ht
    rw [GeneralizedAP.mem_toFinset_cons] at ht
    obtain ⟨a, ha, u, hu, rfl⟩ := ht
    rw [GeneralizedAP.toFinset_singleton] at hu
    obtain ⟨i, hi, rfl⟩ := ArithProg.mem_toFinset.mp ha
    obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hu
    dsimp only at hi hj ⊢
    have hle : ((2 + i * 1 + (1 + j * 1) : ℕ) : ℝ) ≤ (n : ℝ) + 7 := by
      exact_mod_cast (by omega : 2 + i * 1 + (1 + j * 1) ≤ n + 7)
    exact ⟨by omega, by linarith⟩
  · rw [hSprod, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn16r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    push_cast; nlinarith
  · rw [hTprod, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn16r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    push_cast; nlinarith
  · refine ⟨?_, ?_⟩
    · rintro a ⟨s, hs, t, ht, rfl⟩
      rw [GeneralizedAP.mem_toFinset_cons] at hs ht
      obtain ⟨a₁, ha₁, u₁, hu₁, rfl⟩ := hs
      obtain ⟨a₂, ha₂, u₂, hu₂, rfl⟩ := ht
      rw [GeneralizedAP.toFinset_singleton] at hu₁ hu₂
      obtain ⟨i₁, hi₁, rfl⟩ := ArithProg.mem_toFinset.mp ha₁
      obtain ⟨j₁, hj₁, rfl⟩ := ArithProg.mem_toFinset.mp hu₁
      obtain ⟨i₂, hi₂, rfl⟩ := ArithProg.mem_toFinset.mp ha₂
      obtain ⟨j₂, hj₂, rfl⟩ := ArithProg.mem_toFinset.mp hu₂
      dsimp only at hi₁ hj₁ hi₂ hj₂ ⊢; omega
    · intro i hi1 hin
      have hs : i + 5 ∈ S.toFinset := by
        rw [GeneralizedAP.mem_toFinset_cons]
        refine ⟨5 + (i - 1) * 1, ArithProg.mem_toFinset.mpr ⟨i - 1, by dsimp only; omega, rfl⟩,
          1 + 0 * 1, GeneralizedAP.toFinset_singleton _ ▸
            ArithProg.mem_toFinset.mpr ⟨0, by dsimp only; omega, rfl⟩, by omega⟩
      have ht : 5 ∈ T.toFinset := by
        rw [GeneralizedAP.mem_toFinset_cons]
        refine ⟨2 + 1 * 1, ArithProg.mem_toFinset.mpr ⟨1, by dsimp only; omega, rfl⟩,
          1 + 1 * 1, GeneralizedAP.toFinset_singleton _ ▸
            ArithProg.mem_toFinset.mpr ⟨1, by dsimp only; omega, rfl⟩, by omega⟩
      exact ⟨(i : ℤ), ⟨i + 5, hs, 5, ht, by omega⟩, dvd_refl _⟩

end Papers.rank2_umans_wang_refutation

end
