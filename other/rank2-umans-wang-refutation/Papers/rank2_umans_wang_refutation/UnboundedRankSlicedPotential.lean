module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Papers.rank2_umans_wang_refutation.Rank2UmansWangRefutation
public import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded-Rank Sliced Potential Drop, Four-Way Classification, and Universal `r`-Dim Lemmas

This module generalizes the rank-2 triple-prime potential-drop and four-way pair classification
engine to arbitrary-rank generalized arithmetic progressions via rank-2 slicing, and establishes
two universal `r`-dimensional structural lemmas for all `r ≥ 1`:

* `Papers.rank2_umans_wang_refutation.gapMaxSide` and `gapRank2FiberCount`: longest axis per GAP
  and rank-2 fiber count `(S.prodSize * T.prodSize) / (gapMaxSide S * gapMaxSide T)` (equal to `1`
  for every rank-2 pair and allowing completely arbitrary unbounded rank).
* `Papers.rank2_umans_wang_refutation.gap_rank2_slice_decomposition`: exact slice decomposition of
  `S - T` into `F_eff ≤ gapRank2FiberCount S T` parallel 2D boxes with identical steps `(a₁, a₂)`.
* `Papers.rank2_umans_wang_refutation.sliced_potential_drop_iteration`: zero-loss Holder sliced
  potential-drop iteration achieving `(Δ*) ^ 3 ≤ s₃ * lam ^ (-3) * |P₃| ^ 2` with zero fiber loss.
* `Papers.rank2_umans_wang_refutation.sliced_four_way_pair_classification`: four-way classification
  of heavy prime pairs on `Z ×ˢ ([0, L_a) × [0, L_b))` projecting all slices onto the same shrunken
  primitive-direction box.
* `Papers.rank2_umans_wang_refutation.rDim_fullDim_card_mul_coprime_le`: universal `r`-dimensional
  composite-modulus lattice packing bound `|S_m| * m ≤ (2 * r + 1) ^ r * ∏ j, L_j`.
* `Papers.rank2_umans_wang_refutation.ordered_affinelyIndependent_tuples_ge_pow`: universal
  `r`-dimensional affinely-independent `(r + 1)`-tuple bound `q ^ (r + 1) ≤ #{aff. indep. tuples}`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators Matrix

/-! ### 1. Rank-2 Fiber Count and Exact Slice Decomposition -/

/-- Maximum component length `max_{p ∈ G.components} (p.bound + 1)` of a generalized arithmetic
progression `G` (or `1` if `G.components` is empty). -/
@[expose] def gapMaxSide (G : GeneralizedAP) : ℕ :=
  (G.components.map fun p ↦ p.bound + 1).foldr max 1

/-- Rank-2 fiber count `(S.prodSize * T.prodSize) / (gapMaxSide S * gapMaxSide T)` obtained by
retaining a longest component in `S` and a longest component in `T` and slicing over all remaining
components. Equals `1` for every rank-2 pair (`S.dim ≤ 1` and `T.dim ≤ 1`). -/
@[expose] def gapRank2FiberCount (S T : GeneralizedAP) : ℕ :=
  (S.prodSize * T.prodSize) / (gapMaxSide S * gapMaxSide T)

/-- For any GAP of dimension at most `1`, `gapMaxSide G = G.prodSize`. -/
theorem gapMaxSide_eq_prodSize_of_dim_le_one {G : GeneralizedAP} (hG : G.dim ≤ 1) :
    gapMaxSide G = G.prodSize := by
  rcases G with ⟨_ | ⟨p, cs⟩⟩
  · simp [gapMaxSide]
  · have hnil : cs = [] := List.eq_nil_of_length_eq_zero (by
      simp only [GeneralizedAP.dim_eq_length, List.length_cons] at hG; omega)
    subst hnil
    simp [gapMaxSide]

/-- For every pair `(S, T)` with `S.dim ≤ 1` and `T.dim ≤ 1`, `gapRank2FiberCount S T = 1`. -/
theorem gapRank2FiberCount_eq_one_of_dim_le_one {S T : GeneralizedAP}
    (hS : S.dim ≤ 1) (hT : T.dim ≤ 1) :
    gapRank2FiberCount S T = 1 := by
  unfold gapRank2FiberCount
  rw [gapMaxSide_eq_prodSize_of_dim_le_one hS, gapMaxSide_eq_prodSize_of_dim_le_one hT]
  exact Nat.div_self (Nat.mul_pos S.prodSize_pos T.prodSize_pos)

/-- For every nonempty rank-2 pair (`S.dim + T.dim ≤ 2`), `gapRank2FiberCount S T = 1`. -/
theorem gapRank2FiberCount_eq_one_of_rank2 {S T : GeneralizedAP}
    (hSne : S.components ≠ []) (hTne : T.components ≠ []) (hrank : S.dim + T.dim ≤ 2) :
    gapRank2FiberCount S T = 1 := by
  have hS1 : 1 ≤ S.dim := by
    rw [GeneralizedAP.dim_eq_length]; exact List.length_pos_of_ne_nil hSne
  have hT1 : 1 ≤ T.dim := by
    rw [GeneralizedAP.dim_eq_length]; exact List.length_pos_of_ne_nil hTne
  exact gapRank2FiberCount_eq_one_of_dim_le_one (by omega) (by omega)

private theorem list_foldr_max_mem' {l : List ℕ} (hl : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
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

private theorem mem_toFinset_append' {l₁ l₂ : List ArithProg} {x : ℕ} :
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

private theorem exists_remove_component' (g : GeneralizedAP) {p : ArithProg}
    (hp : p ∈ g.components) :
    ∃ g' : GeneralizedAP,
      (p.bound + 1) * g'.prodSize = g.prodSize ∧
      (∀ x ∈ g.toFinset, ∃ y ∈ g'.toFinset, ∃ j ≤ p.bound, x = y + p.start + j * p.step) ∧
      (∀ y ∈ g'.toFinset, ∀ j ≤ p.bound, y + p.start + j * p.step ∈ g.toFinset) := by
  rcases g with ⟨cs⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
  refine ⟨GeneralizedAP.mk (l₁ ++ l₂), ?_, ?_, ?_⟩
  · simp only [GeneralizedAP.prodSize_append, GeneralizedAP.prodSize_cons]; ring
  · intro x hx
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_toFinset_append'.mp hx
    obtain ⟨w, hw, v, hv, rfl⟩ := GeneralizedAP.mem_toFinset_cons.mp hz
    obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hw
    exact ⟨u + v, mem_toFinset_append'.mpr ⟨u, hu, v, hv, rfl⟩, j, hj, by omega⟩
  · intro y hy j hj
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_toFinset_append'.mp hy
    refine mem_toFinset_append'.mpr ⟨u, hu, (p.start + j * p.step) + v, ?_, by omega⟩
    exact GeneralizedAP.mem_toFinset_cons.mpr
      ⟨p.start + j * p.step, ArithProg.mem_toFinset.mpr ⟨j, hj, rfl⟩, v, hv, rfl⟩

/-- Exact rank-2 slice decomposition for arbitrary-rank strong divisor pairs `(S, T)`: extracts a
longest component `p_a ∈ S.components` (`L_a = gapMaxSide S`) and a longest component
`p_b ∈ T.components` (`L_b = gapMaxSide T`), yielding a nonempty finite set `Z ⊆ ℤ` of slice
offsets (`1 ≤ Z.card ≤ gapRank2FiberCount S T`) and identical linear steps `a₁ > 0`, `a₂ < 0`
across every slice `z ∈ Z`. -/
theorem gap_rank2_slice_decomposition {n H : ℕ} {α β δ : ℝ} {S T : GeneralizedAP}
    (hpair : IsStrongDivisorPair n α β δ S T)
    (hH : ∀ s ∈ S.toFinset, s ≤ H)
    (hHstepS : ∀ p ∈ S.components, p.step ≤ H)
    (hHstepT : ∀ p ∈ T.components, p.step ≤ H) :
    ∃ (Z : Finset ℤ) (a₁ a₂ : ℤ),
      1 ≤ Z.card ∧ Z.card ≤ gapRank2FiberCount S T ∧
      gapRank2FiberCount S T * (gapMaxSide S * gapMaxSide T) = S.prodSize * T.prodSize ∧
      1 ≤ gapMaxSide S ∧ gapMaxSide S ≤ S.prodSize ∧
      1 ≤ gapMaxSide T ∧ gapMaxSide T ≤ T.prodSize ∧
      0 < a₁ ∧ a₁.natAbs ≤ H ∧ a₂ < 0 ∧ a₂.natAbs ≤ H ∧
      (∀ z ∈ Z, ∀ u ∈ Finset.range (gapMaxSide S) ×ˢ Finset.range (gapMaxSide T),
        0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
          z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H) ∧
      (∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
        ∃ z ∈ Z, ∃ u ∈ Finset.range (gapMaxSide S) ×ˢ Finset.range (gapMaxSide T),
          (s : ℤ) - (t : ℤ) = z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) := by
  rcases hpair with ⟨hSne, hTne, _, _, hSp, hTp, _, _, _, _, hdiv⟩
  have hSmap_ne : (S.components.map fun p ↦ p.bound + 1) ≠ [] := by simp [hSne]
  have hTmap_ne : (T.components.map fun p ↦ p.bound + 1) ≠ [] := by simp [hTne]
  have hmemS : gapMaxSide S ∈ S.components.map fun p ↦ p.bound + 1 :=
    list_foldr_max_mem' hSmap_ne (fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega)
  have hmemT : gapMaxSide T ∈ T.components.map fun p ↦ p.bound + 1 :=
    list_foldr_max_mem' hTmap_ne (fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega)
  obtain ⟨p_a, hpa_mem, hpa_len⟩ := List.mem_map.mp hmemS
  obtain ⟨p_b, hpb_mem, hpb_len⟩ := List.mem_map.mp hmemT
  obtain ⟨S', hS'_prod, hS'_fwd, hS'_bwd⟩ := exists_remove_component' S hpa_mem
  obtain ⟨T', hT'_prod, hT'_fwd, hT'_bwd⟩ := exists_remove_component' T hpb_mem
  have hLa_pos : 1 ≤ gapMaxSide S := by omega
  have hLb_pos : 1 ≤ gapMaxSide T := by omega
  have hLa_le : gapMaxSide S ≤ S.prodSize := by
    rw [← hpa_len, ← hS'_prod]; exact Nat.le_mul_of_pos_right _ S'.prodSize_pos
  have hLb_le : gapMaxSide T ≤ T.prodSize := by
    rw [← hpb_len, ← hT'_prod]; exact Nat.le_mul_of_pos_right _ T'.prodSize_pos
  have hmul_eq : (gapMaxSide S * gapMaxSide T) * (S'.prodSize * T'.prodSize) =
      S.prodSize * T.prodSize := by
    rw [← hpa_len, ← hpb_len]
    calc (p_a.bound + 1) * (p_b.bound + 1) * (S'.prodSize * T'.prodSize)
        = ((p_a.bound + 1) * S'.prodSize) * ((p_b.bound + 1) * T'.prodSize) := by ring
      _ = S.prodSize * T.prodSize := by rw [hS'_prod, hT'_prod]
  have hfib_eq : S'.prodSize * T'.prodSize = gapRank2FiberCount S T := by
    unfold gapRank2FiberCount
    rw [← hmul_eq, Nat.mul_div_right _ (Nat.mul_pos hLa_pos hLb_pos)]
  have hmul_tot : gapRank2FiberCount S T * (gapMaxSide S * gapMaxSide T) =
      S.prodSize * T.prodSize := by
    rw [← hfib_eq, mul_comm, hmul_eq]
  set Z : Finset ℤ :=
    (S'.toFinset ×ˢ T'.toFinset).image fun st ↦
      (st.1 : ℤ) + (p_a.start : ℤ) - ((st.2 : ℤ) + (p_b.start : ℤ))
  have hZ_ne : Z.Nonempty := (S'.toFinset_nonempty.product T'.toFinset_nonempty).image _
  have hZ_le : Z.card ≤ gapRank2FiberCount S T := by
    rw [← hfib_eq]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul S'.card_toFinset_le_prodSize T'.card_toFinset_le_prodSize
  have hpa_pos : 0 < p_a.step := (hSp p_a hpa_mem).1
  have hpb_pos : 0 < p_b.step := (hTp p_b hpb_mem).1
  refine ⟨Z, (p_a.step : ℤ), -(p_b.step : ℤ), Finset.card_pos.mpr hZ_ne, hZ_le, hmul_tot,
    hLa_pos, hLa_le, hLb_pos, hLb_le, by omega, by simpa using hHstepS p_a hpa_mem,
    by omega, by simpa using hHstepT p_b hpb_mem, ?_, ?_⟩
  · intro z hz u hu
    rcases Finset.mem_image.mp hz with ⟨⟨s', t'⟩, hst', rfl⟩
    rcases Finset.mem_product.mp hst' with ⟨hs', ht'⟩
    rcases Finset.mem_product.mp hu with ⟨hu1, hu2⟩
    have hj1 : u.1 ≤ p_a.bound := by have := Finset.mem_range.mp hu1; omega
    have hj2 : u.2 ≤ p_b.bound := by have := Finset.mem_range.mp hu2; omega
    set s := s' + p_a.start + u.1 * p_a.step
    set t := t' + p_b.start + u.2 * p_b.step
    have hs : s ∈ S.toFinset := hS'_bwd s' hs' u.1 hj1
    have ht : t ∈ T.toFinset := hT'_bwd t' ht' u.2 hj2
    have heq : ((s' : ℤ) + (p_a.start : ℤ) - ((t' : ℤ) + (p_b.start : ℤ))) +
        (p_a.step : ℤ) * (u.1 : ℤ) + -(p_b.step : ℤ) * (u.2 : ℤ) = (s : ℤ) - (t : ℤ) := by
      dsimp only [s, t]; push_cast; ring
    rw [heq]
    exact ⟨hdiv.1 _ ⟨s, hs, t, ht, rfl⟩, by have := hH s hs; omega⟩
  · intro s hs t ht
    obtain ⟨s', hs', j₁, hj₁, rfl⟩ := hS'_fwd s hs
    obtain ⟨t', ht', j₂, hj₂, rfl⟩ := hT'_fwd t ht
    refine ⟨(s' : ℤ) + (p_a.start : ℤ) - ((t' : ℤ) + (p_b.start : ℤ)),
      Finset.mem_image.mpr ⟨(s', t'), Finset.mem_product.mpr ⟨hs', ht'⟩, rfl⟩,
      (j₁, j₂), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      by push_cast; ring⟩

/-! ### 2. Sliced Potential-Drop Iteration (Zero-Loss Holder Trick) and Heavy-Pair Averaging -/

private theorem cube_sum_le_sq_card_mul_sum_cube' {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, g i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, g i ^ 3 := by
  set S₁ := ∑ i ∈ s, g i
  set S₂ := ∑ i ∈ s, g i ^ 2
  set S₃ := ∑ i ∈ s, g i ^ 3
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg hg
  by_cases h0 : S₁ = 0
  · rw [h0, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i hi ↦ pow_nonneg (hg i hi) 3)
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
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hg i hi)]; ring
    rw [hL, hR1, hR2] at h; exact h
  have h4 : S₁ ^ 4 ≤ S₁ * ((s.card : ℝ) ^ 2 * S₃) := by
    calc S₁ ^ 4 = (S₁ ^ 2) ^ 2 := by ring
      _ ≤ ((s.card : ℝ) * S₂) ^ 2 := pow_le_pow_left₀ (sq_nonneg S₁) hcs1 2
      _ = (s.card : ℝ) ^ 2 * S₂ ^ 2 := by ring
      _ ≤ (s.card : ℝ) ^ 2 * (S₁ * S₃) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = S₁ * ((s.card : ℝ) ^ 2 * S₃) := by ring
  rw [show S₁ ^ 4 = S₁ * S₁ ^ 3 by ring] at h4
  exact le_of_mul_le_mul_left h4 hS₁_pos

/-- Sliced Potential-Drop Iteration with the Zero-Loss Holder Trick: on a sliced 2D domain
`Z ×ˢ B₂`, applying `ordered_noncollinear_triples_ge_cube` and cube-power Holder per slice `z ∈ Z`,
taking cube roots, and summing over `z ∈ Z` cancels `∑ z ∈ Z, |U'_z| = |U'|` with ZERO loss from
`Z.card`, yielding `(Δ*) ^ 3 ≤ s₃ * lam ^ (-3) * |P₃| ^ 2` while Branch B deletes at most
`Z.card * |P₃| * C_line` triples per step. -/
theorem sliced_potential_drop_iteration {ι : Type*} [DecidableEq ι]
    {Z : Finset ι} {B₂ : Finset (ℕ × ℕ)} {P₁ P₂ P₃ : Finset ℕ} {f : ι × (ℕ × ℕ) → ℤ}
    {D₃ s₃ C_line T_max : ℕ} {lam : ℝ}
    (hlam₀ : 0 < lam)
    (hcap₃ : ∀ z ∈ Z, ∀ u ∈ B₂, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u)).card ≤ D₃)
    (htriple : ∀ z ∈ Z, ∀ u ∈ B₂, ∀ v ∈ B₂, ∀ w ∈ B₂, det2 u v w ≠ 0 →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u) ∧ (p : ℤ) ∣ f (z, v) ∧
        (p : ℤ) ∣ f (z, w)).card ≤ s₃)
    (hline : ∀ z ∈ Z, ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B₂.filter (onLine ℓ), (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)).card ≤ C_line)
    (hcov₀ : ∀ t ∈ P₁ ×ˢ (P₂ ×ˢ P₃),
      ∃ zu ∈ Z ×ˢ B₂, (t.1 : ℤ) ∣ f zu ∧ (t.2.1 : ℤ) ∣ f zu ∧ (t.2.2 : ℤ) ∣ f zu)
    (hhalt : (((Z ×ˢ B₂).card * D₃ : ℕ) : ℝ) * lam ^ T_max < 1)
    (hsurv : Z.card * P₃.card * C_line * T_max * (Nat.log 2 D₃ + 1) ^ T_max <
      P₁.card * P₂.card * P₃.card) :
    ∃ (U' : Finset (ι × (ℕ × ℕ))) (G' : Finset ((ι × (ℕ × ℕ)) × ℕ))
      (T' : Finset (ℕ × ℕ × ℕ)) (Δ : ℕ),
      U' ⊆ Z ×ˢ B₂ ∧ G' ⊆ U' ×ˢ P₃ ∧ T' ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) ∧
      1 ≤ Δ ∧
      (∀ zu ∈ U', (P₃.filter fun p₃ ↦ (zu, p₃) ∈ G').card < 2 * Δ) ∧
      (∀ x ∈ T', ∃ zu ∈ U', (x.1 : ℤ) ∣ f zu ∧ (x.2.1 : ℤ) ∣ f zu ∧ (zu, x.2.2) ∈ G') ∧
      (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * lam ^ (-3 : ℝ) * (P₃.card : ℝ) ^ 2 ∧
      P₁.card * P₂.card * P₃.card ≤
        (Nat.log 2 D₃ + 1) ^ (T_max + 1) * T'.card +
          Z.card * P₃.card * C_line * T_max * (Nat.log 2 D₃ + 1) ^ T_max := by
  classical
  set B := Z ×ˢ B₂
  set K_b := Nat.log 2 D₃ + 1
  have hKb_pos : 1 ≤ K_b := Nat.succ_pos _
  let Halted : Prop :=
    ∃ (U' : Finset (ι × (ℕ × ℕ))) (G' : Finset ((ι × (ℕ × ℕ)) × ℕ))
      (T' : Finset (ℕ × ℕ × ℕ)) (Δ : ℕ),
      U' ⊆ B ∧ G' ⊆ U' ×ˢ P₃ ∧ T' ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) ∧ 1 ≤ Δ ∧
      (∀ zu ∈ U', (P₃.filter fun p₃ ↦ (zu, p₃) ∈ G').card < 2 * Δ) ∧
      (∀ x ∈ T', ∃ zu ∈ U', (x.1 : ℤ) ∣ f zu ∧ (x.2.1 : ℤ) ∣ f zu ∧ (zu, x.2.2) ∈ G') ∧
      (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * lam ^ (-3 : ℝ) * (P₃.card : ℝ) ^ 2 ∧
      P₁.card * P₂.card * P₃.card ≤
        K_b ^ (T_max + 1) * T'.card + Z.card * P₃.card * C_line * T_max * K_b ^ T_max
  let State : ℕ → Prop := fun t ↦
    ∃ (U : Finset (ι × (ℕ × ℕ))) (G : Finset ((ι × (ℕ × ℕ)) × ℕ)) (T : Finset (ℕ × ℕ × ℕ)),
      U ⊆ B ∧ G ⊆ U ×ˢ P₃ ∧ (∀ e ∈ G, (e.2 : ℤ) ∣ f e.1) ∧ T ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) ∧
      (∀ x ∈ T, ∃ zu ∈ U, (x.1 : ℤ) ∣ f zu ∧ (x.2.1 : ℤ) ∣ f zu ∧ (zu, x.2.2) ∈ G) ∧
      (G.card : ℝ) ≤ ((B.card * D₃ : ℕ) : ℝ) * lam ^ t ∧
      P₁.card * P₂.card * P₃.card ≤ K_b ^ t * T.card + Z.card * P₃.card * C_line * t * K_b ^ t
  have hState0 : State 0 := by
    refine ⟨B, (B ×ˢ P₃).filter fun e ↦ (e.2 : ℤ) ∣ f e.1, P₁ ×ˢ (P₂ ×ˢ P₃),
      Finset.Subset.refl _, Finset.filter_subset _ _, fun e he ↦ (Finset.mem_filter.mp he).2,
      Finset.Subset.refl _, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨zu, hzuB, h1, h2, h3⟩ := hcov₀ x hx
      have hp3 : x.2.2 ∈ P₃ := (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2
      exact ⟨zu, hzuB, h1, h2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzuB, hp3⟩, h3⟩⟩
    · rw [pow_zero, mul_one]
      have hG0 : ((B ×ˢ P₃).filter fun e ↦ (e.2 : ℤ) ∣ f e.1).card ≤ B.card * D₃ := by
        rw [Finset.card_filter, Finset.sum_product]
        calc ∑ zu ∈ B, ∑ p ∈ P₃, (if (p : ℤ) ∣ f zu then 1 else 0)
            = ∑ zu ∈ B, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f zu).card :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
          _ ≤ ∑ _zu ∈ B, D₃ := Finset.sum_le_sum fun zu hzu ↦ by
                rcases Finset.mem_product.mp hzu with ⟨hz, hu⟩; exact hcap₃ zu.1 hz zu.2 hu
          _ = B.card * D₃ := by rw [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hG0
    · simp only [pow_zero, one_mul, mul_zero, zero_mul, add_zero, Finset.card_product]
      linarith [mul_assoc P₁.card P₂.card P₃.card]
  have hStep : ∀ t < T_max, State t → Halted ∨ State (t + 1) := by
    intro t ht ⟨U, G, T, hUB, hGsub, hGdvd, hTsub, hTwit, hGpot, hTlb⟩
    have hT_pos : 0 < T.card := by
      have hmono : Z.card * P₃.card * C_line * t * K_b ^ t ≤
          Z.card * P₃.card * C_line * T_max * K_b ^ T_max :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (Nat.pow_le_pow_right hKb_pos ht.le)
      exact Nat.pos_of_mul_pos_left (by omega : 0 < K_b ^ t * T.card)
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hT_pos
    obtain ⟨zu₀, _, _, _, _⟩ := hTwit x₀ hx₀
    let wit : ℕ × ℕ × ℕ → ι × (ℕ × ℕ) := fun x ↦
      if hx : x ∈ T then Classical.choose (hTwit x hx) else zu₀
    have hwit : ∀ x ∈ T, wit x ∈ U ∧ (x.1 : ℤ) ∣ f (wit x) ∧ (x.2.1 : ℤ) ∣ f (wit x) ∧
        (wit x, x.2.2) ∈ G := fun x hx ↦ by
      dsimp only [wit]; split_ifs; exact Classical.choose_spec (hTwit x hx)
    let degG : ι × (ℕ × ℕ) → ℕ := fun zu ↦ (P₃.filter fun p₃ ↦ (zu, p₃) ∈ G).card
    have hdeg_le : ∀ zu ∈ U, degG zu ≤ D₃ := fun zu hzu ↦ by
      rcases Finset.mem_product.mp (hUB hzu) with ⟨hz, hu⟩
      exact (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, hGdvd _ (Finset.mem_filter.mp hp).2⟩).trans
        (hcap₃ zu.1 hz zu.2 hu)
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
    set Δ := 2 ^ k; set U' := U.filter fun zu ↦ Δ ≤ degG zu ∧ degG zu < 2 * Δ; set T' := buck k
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
    have hdeg_eq : ∀ zu ∈ U', (P₃.filter fun p₃ ↦ (zu, p₃) ∈ G').card = degG zu := fun zu hzu ↦ by
      congr 1; ext p₃; simp only [G', Finset.mem_filter, hzu, and_true]
    have hG'_card_ge : Δ * U'.card ≤ G'.card := by
      have hG'_eq : G'.card = ∑ zu ∈ U', (P₃.filter fun p₃ ↦ (zu, p₃) ∈ G').card := by
        have hsub' : G' = (U' ×ˢ P₃).filter fun e ↦ e ∈ G' := by
          ext e; simp only [Finset.mem_filter, iff_and_self]; exact fun h ↦ hG'_sub h
        conv_lhs => rw [hsub', Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      rw [hG'_eq]
      calc Δ * U'.card = ∑ _zu ∈ U', Δ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ zu ∈ U', (P₃.filter fun p₃ ↦ (zu, p₃) ∈ G').card := Finset.sum_le_sum fun zu hzu ↦ by
              rw [hdeg_eq zu hzu]; exact (Finset.mem_filter.mp hzu).2.1
    let Uz : ι → Finset (ℕ × ℕ) := fun z ↦ B₂.filter fun u ↦ (z, u) ∈ U'
    have hU'_sum_slices : ∑ z ∈ Z, (Uz z).card = U'.card := by
      have hsub' : U' = Z.biUnion fun z ↦ (Uz z).image fun u ↦ (z, u) := by
        ext ⟨z, u⟩
        simp only [Uz, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro h
          rcases Finset.mem_product.mp (hUB (Finset.mem_filter.mp h).1) with ⟨hz, hu⟩
          exact ⟨z, hz, u, ⟨hu, h⟩, rfl⟩
        · rintro ⟨z', _, u', ⟨_, hu'⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hu'
      conv_rhs => rw [hsub']
      rw [Finset.card_biUnion]
      · exact (Finset.sum_congr rfl fun z _ ↦
          Finset.card_image_of_injective _ fun u₁ u₂ h ↦ congrArg Prod.snd h).symm
      · intro z₁ _ z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro zu h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    let N : ι → ℕ → Finset (ℕ × ℕ) := fun z p₃ ↦ (Uz z).filter fun u ↦ ((z, u), p₃) ∈ G'
    let ℓ : ι → ℕ → (ℤ × ℤ) × ℤ := fun z p₃ ↦
      Classical.choose (ordered_noncollinear_triples_ge_cube (N z p₃))
    have hℓ_spec : ∀ z p₃, IsPrimDir (ℓ z p₃).1 ∧
        (N z p₃ \ (N z p₃).filter (onLine (ℓ z p₃))).card ^ 3 ≤
          ((N z p₃ ×ˢ (N z p₃ ×ˢ N z p₃)).filter fun q ↦ det2 q.1 q.2.1 q.2.2 ≠ 0).card :=
      fun z p₃ ↦ Classical.choose_spec (ordered_noncollinear_triples_ge_cube (N z p₃))
    let R : ι → ℕ → Finset (ℕ × ℕ) := fun z p₃ ↦ N z p₃ \ (N z p₃).filter (onLine (ℓ z p₃))
    by_cases hbranch : lam * (G'.card : ℝ) ≤ ∑ z ∈ Z, ∑ p₃ ∈ P₃, ((R z p₃).card : ℝ)
    · left
      refine ⟨U', G', T', Δ, (Finset.filter_subset _ U).trans hUB, hG'_sub,
        (Finset.filter_subset _ T).trans hTsub, Nat.one_le_pow k 2 (by decide),
        fun zu hzu ↦ (hdeg_eq zu hzu).symm ▸ (Finset.mem_filter.mp hzu).2.2,
        fun x hx ↦ ⟨wit x, hT'_wit x hx, (hwit x (Finset.mem_filter.mp hx).1).2.1,
          (hwit x (Finset.mem_filter.mp hx).1).2.2.1,
          Finset.mem_filter.mpr ⟨(hwit x (Finset.mem_filter.mp hx).1).2.2.2, hT'_wit x hx⟩⟩,
        ?_, ?_⟩
      · set C_h : ℝ := ((s₃ : ℝ) * (P₃.card : ℝ) ^ 2) ^ ((1 : ℝ) / 3)
        have hCh_nn : 0 ≤ C_h := by positivity
        have hCh_cube : C_h ^ 3 = (s₃ : ℝ) * (P₃.card : ℝ) ^ 2 := by
          dsimp only [C_h]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        have hslice_bound : ∀ z ∈ Z,
            ∑ p₃ ∈ P₃, ((R z p₃).card : ℝ) ≤ C_h * ((Uz z).card : ℝ) := fun z hz ↦ by
          have hsum_cube_nat : ∑ p₃ ∈ P₃, (R z p₃).card ^ 3 ≤ s₃ * (Uz z).card ^ 3 := by
            set TriZ := (Uz z ×ˢ (Uz z ×ˢ Uz z)).filter fun q ↦ det2 q.1 q.2.1 q.2.2 ≠ 0
            calc ∑ p₃ ∈ P₃, (R z p₃).card ^ 3
                ≤ ∑ p₃ ∈ P₃, ((N z p₃ ×ˢ (N z p₃ ×ˢ N z p₃)).filter fun q ↦
                    det2 q.1 q.2.1 q.2.2 ≠ 0).card :=
                      Finset.sum_le_sum fun p₃ _ ↦ (hℓ_spec z p₃).2
              _ = ∑ p₃ ∈ P₃, ∑ q ∈ TriZ,
                    if ((z, q.1), p₃) ∈ G' ∧ ((z, q.2.1), p₃) ∈ G' ∧ ((z, q.2.2), p₃) ∈ G'
                    then 1 else 0 := by
                    refine Finset.sum_congr rfl fun p₃ _ ↦ ?_
                    rw [← Finset.card_filter]; congr 1; ext q
                    simp only [TriZ, N, Finset.mem_filter, Finset.mem_product]; tauto
              _ = ∑ q ∈ TriZ, (P₃.filter fun p₃ ↦
                    ((z, q.1), p₃) ∈ G' ∧ ((z, q.2.1), p₃) ∈ G' ∧ ((z, q.2.2), p₃) ∈ G').card := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
              _ ≤ ∑ _q ∈ TriZ, s₃ := Finset.sum_le_sum fun q hq ↦ by
                    rcases Finset.mem_filter.mp hq with ⟨hqU, hdet⟩
                    rcases Finset.mem_product.mp hqU with ⟨hq1, hq23⟩
                    rcases Finset.mem_product.mp hq23 with ⟨hq2, hq3⟩
                    have hsub : (P₃.filter fun p₃ ↦
                        ((z, q.1), p₃) ∈ G' ∧ ((z, q.2.1), p₃) ∈ G' ∧ ((z, q.2.2), p₃) ∈ G') ⊆
                        P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, q.1) ∧ (p : ℤ) ∣ f (z, q.2.1) ∧
                          (p : ℤ) ∣ f (z, q.2.2) := fun p hp ↦ by
                      rcases Finset.mem_filter.mp hp with ⟨hpP, h1, h2, h3⟩
                      exact Finset.mem_filter.mpr ⟨hpP, hGdvd _ (Finset.mem_filter.mp h1).1,
                        hGdvd _ (Finset.mem_filter.mp h2).1, hGdvd _ (Finset.mem_filter.mp h3).1⟩
                    exact (Finset.card_le_card hsub).trans (htriple z hz q.1
                      (Finset.mem_filter.mp hq1).1 q.2.1 (Finset.mem_filter.mp hq2).1 q.2.2
                      (Finset.mem_filter.mp hq3).1 hdet)
              _ = TriZ.card * s₃ := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ (Uz z ×ˢ (Uz z ×ˢ Uz z)).card * s₃ :=
                    Nat.mul_le_mul_right s₃ (Finset.card_le_card (Finset.filter_subset _ _))
              _ = s₃ * (Uz z).card ^ 3 := by simp only [Finset.card_product]; ring
          have hsum_cube : ∑ p₃ ∈ P₃, ((R z p₃).card : ℝ) ^ 3 ≤
              (s₃ : ℝ) * ((Uz z).card : ℝ) ^ 3 := by exact_mod_cast hsum_cube_nat
          have hpow3 : (∑ p₃ ∈ P₃, ((R z p₃).card : ℝ)) ^ 3 ≤ (C_h * ((Uz z).card : ℝ)) ^ 3 := by
            calc (∑ p₃ ∈ P₃, ((R z p₃).card : ℝ)) ^ 3
                ≤ (P₃.card : ℝ) ^ 2 * ∑ p₃ ∈ P₃, ((R z p₃).card : ℝ) ^ 3 :=
                    cube_sum_le_sq_card_mul_sum_cube' P₃ (fun p₃ ↦ ((R z p₃).card : ℝ))
                      (fun _ _ ↦ Nat.cast_nonneg _)
              _ ≤ (P₃.card : ℝ) ^ 2 * ((s₃ : ℝ) * ((Uz z).card : ℝ) ^ 3) :=
                    mul_le_mul_of_nonneg_left hsum_cube (sq_nonneg _)
              _ = (C_h * ((Uz z).card : ℝ)) ^ 3 := by rw [mul_pow, hCh_cube]; ring
          exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow3
        have htot_le : ∑ z ∈ Z, ∑ p₃ ∈ P₃, ((R z p₃).card : ℝ) ≤ C_h * (U'.card : ℝ) := by
          calc ∑ z ∈ Z, ∑ p₃ ∈ P₃, ((R z p₃).card : ℝ)
              ≤ ∑ z ∈ Z, C_h * ((Uz z).card : ℝ) := Finset.sum_le_sum hslice_bound
            _ = C_h * ∑ z ∈ Z, ((Uz z).card : ℝ) := (Finset.mul_sum ..).symm
            _ = C_h * (U'.card : ℝ) := by rw [← Nat.cast_sum, hU'_sum_slices]
        have hΔU_le : lam * (Δ : ℝ) * (U'.card : ℝ) ≤ C_h * (U'.card : ℝ) := by
          have hG'_real : (Δ : ℝ) * (U'.card : ℝ) ≤ (G'.card : ℝ) := by exact_mod_cast hG'_card_ge
          linarith [mul_le_mul_of_nonneg_left hG'_real hlam₀.le]
        have hlamΔ_le : lam * (Δ : ℝ) ≤ C_h :=
          le_of_mul_le_mul_right hΔU_le (by exact_mod_cast hU'_pos)
        have hlam3 : lam ^ 3 * (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * (P₃.card : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hlamΔ_le 3
          rw [mul_pow, hCh_cube] at h1; exact h1
        have hneg3 : lam ^ (-3 : ℝ) = (lam ^ 3)⁻¹ := by
          rw [Real.rpow_neg hlam₀.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hneg3, show (s₃ : ℝ) * (lam ^ 3)⁻¹ * (P₃.card : ℝ) ^ 2 =
          ((s₃ : ℝ) * (P₃.card : ℝ) ^ 2) / lam ^ 3 by ring]
        exact (le_div_iff₀ (pow_pos hlam₀ 3)).mpr (by linarith)
      · have hp1 : K_b ^ (t + 1) ≤ K_b ^ (T_max + 1) := Nat.pow_le_pow_right hKb_pos (by omega)
        have hp2 : Z.card * P₃.card * C_line * t * K_b ^ t ≤
            Z.card * P₃.card * C_line * T_max * K_b ^ T_max :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (Nat.pow_le_pow_right hKb_pos ht.le)
        calc P₁.card * P₂.card * P₃.card
            ≤ K_b ^ t * T.card + Z.card * P₃.card * C_line * t * K_b ^ t := hTlb
          _ ≤ K_b ^ t * (K_b * T'.card) + Z.card * P₃.card * C_line * T_max * K_b ^ T_max :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hT'_ge) hp2
          _ = K_b ^ (t + 1) * T'.card + Z.card * P₃.card * C_line * T_max * K_b ^ T_max := by
              rw [pow_succ]; ring
          _ ≤ K_b ^ (T_max + 1) * T'.card + Z.card * P₃.card * C_line * T_max * K_b ^ T_max :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hp1) _
    · right
      set G_next := G'.filter fun e ↦ e.1.2 ∈ R e.1.1 e.2
      set T_next := T'.filter fun x ↦ (wit x).2 ∈ R (wit x).1 x.2.2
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
      · have hGn_eq : G_next.card = ∑ z ∈ Z, ∑ p₃ ∈ P₃, (R z p₃).card := by
          have hsub' : G_next = Z.biUnion fun z ↦
              P₃.biUnion fun p₃ ↦ (R z p₃).image fun u ↦ ((z, u), p₃) := by
            ext ⟨⟨z, u⟩, p₃⟩
            simp only [G_next, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
            constructor
            · intro ⟨heG', huR⟩
              have hmem := hG'_sub heG'
              have hz := (Finset.mem_product.mp (hUB (Finset.mem_filter.mp
                (Finset.mem_product.mp hmem).1).1)).1
              exact ⟨z, hz, p₃, (Finset.mem_product.mp hmem).2, u, huR, rfl⟩
            · rintro ⟨z', _, p₃', _, u', huR, heq⟩
              rcases Prod.mk.inj heq with ⟨hzu, rfl⟩
              rcases Prod.mk.inj hzu with ⟨rfl, rfl⟩
              exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp huR).1).2, huR⟩
          rw [hsub', Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.card_biUnion]
            · exact Finset.sum_congr rfl fun p₃ _ ↦
                Finset.card_image_of_injective _ fun u₁ u₂ h ↦ congrArg (Prod.snd ∘ Prod.fst) h
            · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro e h1 h2
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
              exact hne (congrArg Prod.snd h).symm
          · intro z₁ _ z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro e h1 h2
            rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
            rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
            rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2' with ⟨_, _, h⟩
            exact hne (congrArg (Prod.fst ∘ Prod.fst) h).symm
        have hGn_lt : (G_next.card : ℝ) < lam * (G'.card : ℝ) := by
          rw [hGn_eq]; push_cast; linarith
        have hG'_le : (G'.card : ℝ) ≤ (G.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ G)
        calc (G_next.card : ℝ) ≤ lam * (G'.card : ℝ) := hGn_lt.le
          _ ≤ lam * (G.card : ℝ) := mul_le_mul_of_nonneg_left hG'_le hlam₀.le
          _ ≤ lam * (((B.card * D₃ : ℕ) : ℝ) * lam ^ t) :=
              mul_le_mul_of_nonneg_left hGpot hlam₀.le
          _ = ((B.card * D₃ : ℕ) : ℝ) * lam ^ (t + 1) := by rw [pow_succ]; ring
      · set T_lost := T' \ T_next
        have hlost_le : T_lost.card ≤ Z.card * P₃.card * C_line := by
          have hsub' : T_lost ⊆ Z.biUnion fun z ↦ P₃.biUnion fun p₃ ↦
              (((P₁ ×ˢ P₂).filter fun pq ↦
                  ∃ u ∈ B₂.filter (onLine (ℓ z p₃)),
                    (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)).image
                fun pq ↦ (pq.1, (pq.2, p₃))) := fun x hx ↦ by
            rcases Finset.mem_sdiff.mp hx with ⟨hxT', hnot⟩
            have hxT := (Finset.mem_filter.mp hxT').1
            rcases Finset.mem_product.mp (hTsub hxT) with ⟨hp1, hp23⟩
            rcases Finset.mem_product.mp hp23 with ⟨hp2, hp3⟩
            have hwx := hwit x hxT
            rcases Finset.mem_product.mp (hUB hwx.1) with ⟨hz, huB₂⟩
            have huUz : (wit x).2 ∈ Uz (wit x).1 := Finset.mem_filter.mpr ⟨huB₂, hT'_wit x hxT'⟩
            have huN : (wit x).2 ∈ N (wit x).1 x.2.2 := Finset.mem_filter.mpr
              ⟨huUz, Finset.mem_filter.mpr ⟨hwx.2.2.2, hT'_wit x hxT'⟩⟩
            have hu_onLine : onLine (ℓ (wit x).1 x.2.2) (wit x).2 := by
              by_contra hno
              exact hnot (Finset.mem_filter.mpr ⟨hxT',
                Finset.mem_sdiff.mpr ⟨huN, fun h ↦ hno (Finset.mem_filter.mp h).2⟩⟩)
            exact Finset.mem_biUnion.mpr ⟨(wit x).1, hz, Finset.mem_biUnion.mpr ⟨x.2.2, hp3,
              Finset.mem_image.mpr ⟨(x.1, x.2.1), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, (wit x).2,
                  Finset.mem_filter.mpr ⟨huB₂, hu_onLine⟩, hwx.2.1, hwx.2.2.1⟩, rfl⟩⟩⟩
          calc T_lost.card
              ≤ (Z.biUnion fun z ↦ P₃.biUnion fun p₃ ↦ (((P₁ ×ˢ P₂).filter fun pq ↦
                  ∃ u ∈ B₂.filter (onLine (ℓ z p₃)),
                    (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)).image
                fun pq ↦ (pq.1, (pq.2, p₃)))).card := Finset.card_le_card hsub'
            _ ≤ ∑ z ∈ Z, (P₃.biUnion fun p₃ ↦ (((P₁ ×ˢ P₂).filter fun pq ↦
                  ∃ u ∈ B₂.filter (onLine (ℓ z p₃)),
                    (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)).image
                fun pq ↦ (pq.1, (pq.2, p₃)))).card := Finset.card_biUnion_le
            _ ≤ ∑ z ∈ Z, ∑ p₃ ∈ P₃, (((P₁ ×ˢ P₂).filter fun pq ↦
                  ∃ u ∈ B₂.filter (onLine (ℓ z p₃)),
                    (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)).image
                fun pq ↦ (pq.1, (pq.2, p₃))).card :=
                  Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
            _ ≤ ∑ _z ∈ Z, ∑ _p₃ ∈ P₃, C_line := Finset.sum_le_sum fun z hz ↦
                  Finset.sum_le_sum fun p₃ _ ↦
                    Finset.card_image_le.trans (hline z hz (ℓ z p₃) (hℓ_spec z p₃).1)
            _ = Z.card * P₃.card * C_line := by
                  simp only [Finset.sum_const, smul_eq_mul]; ring
        have hT'_split : T'.card ≤ T_next.card + Z.card * P₃.card * C_line := by
          have hcard_eq : (T' \ T_next).card + T_next.card = T'.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T')
          change T_lost.card + T_next.card = T'.card at hcard_eq; omega
        have hK_mono : K_b ^ t ≤ K_b ^ (t + 1) := Nat.pow_le_pow_right hKb_pos (Nat.le_succ t)
        calc P₁.card * P₂.card * P₃.card
            ≤ K_b ^ t * T.card + Z.card * P₃.card * C_line * t * K_b ^ t := hTlb
          _ ≤ K_b ^ t * (K_b * T'.card) + Z.card * P₃.card * C_line * t * K_b ^ (t + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hT'_ge) (Nat.mul_le_mul_left _ hK_mono)
          _ = K_b ^ (t + 1) * T'.card + Z.card * P₃.card * C_line * t * K_b ^ (t + 1) := by
              rw [pow_succ]; ring
          _ ≤ K_b ^ (t + 1) * (T_next.card + Z.card * P₃.card * C_line) +
                Z.card * P₃.card * C_line * t * K_b ^ (t + 1) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hT'_split) _
          _ = K_b ^ (t + 1) * T_next.card +
                Z.card * P₃.card * C_line * (t + 1) * K_b ^ (t + 1) := by ring
  have hInd : ∀ t ≤ T_max, Halted ∨ State t := by
    intro t ht
    induction t with
    | zero => exact Or.inr hState0
    | succ m ih =>
      rcases ih (by omega) with hH | hSm
      · exact Or.inl hH
      · exact hStep m (by omega) hSm
  rcases hInd T_max le_rfl with hH | ⟨_, G, T, _, _, _, _, hTwit, hGpot, hTlb⟩
  · exact hH
  · exfalso
    have hT_pos : 0 < T.card := Nat.pos_of_mul_pos_left (by omega : 0 < K_b ^ T_max * T.card)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hT_pos
    obtain ⟨zu, _, _, _, hzuG⟩ := hTwit x hx
    have hG_ge1 : (1 : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨(zu, x.2.2), hzuG⟩
    linarith

/-! ### 3. Sliced Four-Way Pair Classification -/

/-- Pure finite four-way pair classification on a sliced 2D box `Z ×ˢ ([0, L_a) × [0, L_b))`
with common linear steps `(a₁, a₂)` across all slices `z ∈ Z`: every heavy pair `pq ∈ M` with at
least `V ≥ 2 * |Z|` solutions pigeonholes onto a slice with at least
`V_slice = (V + |Z| - 1) / |Z|` solutions in `[0, L_a) × [0, L_b)`, triggering `M_2` (where `|Z|`
cancels), `M_{1d}`, `M_{1b0}`, or projecting ALL slices onto the single shrunken primitive
direction box `nonAxisPrimDirs (L_a / (V_slice - 1)) (L_b / (V_slice - 1))`. -/
theorem sliced_four_way_pair_classification
    {L_a L_b H D₁ D₂ p₁_min p₂_min V : ℕ} {Z : Finset ℤ} {a₁ a₂ : ℤ}
    {P₁ P₂ : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hLa : 1 ≤ L_a) (hLb : 1 ≤ L_b) (hZ : 1 ≤ Z.card) (hV : 2 * Z.card ≤ V)
    (hp₁_min : 1 ≤ p₁_min) (hp₂_min : 1 ≤ p₂_min)
    (ha₁_pos : 0 < a₁) (ha₂_neg : a₂ < 0)
    (hdisj : Disjoint P₁ P₂)
    (hP₁_prime : ∀ p ∈ P₁, Nat.Prime p) (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p)
    (hP₁_ge : ∀ p ∈ P₁, p₁_min ≤ p) (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hP₁_ndvd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_ndvd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hB_val : ∀ z ∈ Z, ∀ u ∈ Finset.range L_a ×ˢ Finset.range L_b,
      0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hM_sub : M ⊆ P₁ ×ˢ P₂)
    (hM_sol : ∀ pq ∈ M,
      V ≤ ((Z ×ˢ (Finset.range L_a ×ˢ Finset.range L_b)).filter fun zu ↦
        (pq.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
        (pq.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)).card) :
    let B₂ := Finset.range L_a ×ˢ Finset.range L_b
    let f : ℤ × (ℕ × ℕ) → ℤ := fun zu ↦ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
    let V_slice := (V + Z.card - 1) / Z.card
    let V₁ := V_slice - 1
    let D' := (nonAxisPrimDirs (L_a / V₁) (L_b / V₁)).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
    V * (p₁_min * p₂_min) ≤ 25 * (Z.card * (L_a * L_b)) ∨
      ((Z ×ˢ B₂).image f).card * V₁ ≤ 2 * (Z.card * (L_a * L_b)) ∨
      V₁ * (p₁_min * p₂_min) < max L_a L_b ∨
      M.card ≤
        (2 + 2 * (L_a / (V₁ * p₁_min)) * (L_b / (V₁ * p₁_min))) * (P₁.card * D₂) +
        (2 + 2 * (L_a / (V₁ * p₂_min)) * (L_b / (V₁ * p₂_min))) * (D₁ * P₂.card) +
        2 * (D₁ * D₂) +
        ∑ d ∈ D',
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
  classical
  dsimp only
  set B₂ := Finset.range L_a ×ˢ Finset.range L_b
  let f : ℤ × (ℕ × ℕ) → ℤ := fun zu ↦ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  set V_slice := (V + Z.card - 1) / Z.card
  have hV_le_mul : V ≤ V_slice * Z.card := by
    have hdm := Nat.div_add_mod (V + Z.card - 1) Z.card
    change Z.card * V_slice + (V + Z.card - 1) % Z.card = V + Z.card - 1 at hdm
    have hml := Nat.mod_lt (V + Z.card - 1) (by omega : 0 < Z.card)
    rw [mul_comm] at hdm; omega
  have hV_slice_ge2 : 2 ≤ V_slice := by
    by_contra hlt; have : V_slice ≤ 1 := by omega
    have := Nat.mul_le_mul_right Z.card this; omega
  set V₁ := V_slice - 1
  have hV₁ : 1 ≤ V₁ := by omega
  have hV₁_mul_lt : Z.card * V₁ < V := by
    have hdm := Nat.div_add_mod (V + Z.card - 1) Z.card
    change Z.card * V_slice + (V + Z.card - 1) % Z.card = V + Z.card - 1 at hdm
    have h1 : Z.card * V_slice ≤ V + Z.card - 1 := by omega
    have h2 : Z.card * V_slice = Z.card * V₁ + Z.card := by
      rw [show V_slice = V₁ + 1 by omega, mul_add, mul_one]
    omega
  let S_sl : ℤ → ℕ × ℕ → Finset (ℕ × ℕ) := fun z pq ↦
    B₂.filter fun u ↦ (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)
  have hex_slice : ∀ pq ∈ M, ∃ z ∈ Z, V_slice ≤ (S_sl z pq).card := by
    intro pq hpq
    have hsum_eq : ((Z ×ˢ B₂).filter fun zu ↦ (pq.1 : ℤ) ∣ f zu ∧ (pq.2 : ℤ) ∣ f zu).card =
        ∑ z ∈ Z, (S_sl z pq).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun z _ ↦ (Finset.card_filter _ _).symm
    by_contra hall; push Not at hall
    have hle : ∑ z ∈ Z, (S_sl z pq).card ≤ Z.card * V₁ :=
      (Finset.sum_le_sum fun z hz ↦
        (Nat.le_sub_one_of_lt (hall z hz) : (S_sl z pq).card ≤ V₁)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    have hms := hM_sol pq hpq
    change V ≤ ((Z ×ˢ B₂).filter fun zu ↦ (pq.1 : ℤ) ∣ f zu ∧ (pq.2 : ℤ) ∣ f zu).card at hms
    rw [hsum_eq] at hms; omega
  have hS_eq_prod : ∀ z ∈ Z, ∀ pq ∈ M,
      S_sl z pq = B₂.filter fun u ↦ ((pq.1 * pq.2 : ℕ) : ℤ) ∣ f (z, u) := by
    intro z _ pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hne : pq.1 ≠ pq.2 := fun heq ↦ Finset.disjoint_left.mp hdisj hp1 (heq ▸ hp2)
    have hcop : IsCoprime (pq.1 : ℤ) (pq.2 : ℤ) :=
      (Nat.coprime_primes (hP₁_prime _ hp1) (hP₂_prime _ hp2)).mpr hne |>.isCoprime
    ext u; simp only [S_sl, Finset.mem_filter, Nat.cast_mul]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2,
       fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
  by_cases hM2 : ∃ pq ∈ M, ∃ z ∈ Z, V_slice ≤ (S_sl z pq).card ∧ IsNonCollinear (S_sl z pq)
  · left
    obtain ⟨pq, hpq, z, hz, hcard_z, hnc⟩ := hM2
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hc1 : IsCoprime (pq.1 : ℤ) a₁ :=
      (Nat.prime_iff_prime_int.mp (hP₁_prime _ hp1)).irreducible.coprime_iff_not_dvd.mpr
        (hP₁_ndvd _ hp1)
    have hc2 : IsCoprime (pq.2 : ℤ) a₁ :=
      (Nat.prime_iff_prime_int.mp (hP₂_prime _ hp2)).irreducible.coprime_iff_not_dvd.mpr
        (hP₂_ndvd _ hp2)
    have hcop : IsCoprime ((pq.1 * pq.2 : ℕ) : ℤ) a₁ := by
      rw [Nat.cast_mul]; exact hc1.mul_left hc2
    have hpack := noncollinear_card_mul_coprime_le hLa hLb
      (Nat.mul_pos (hP₁_prime _ hp1).pos (hP₂_prime _ hp2).pos) hcop (hS_eq_prod z hz pq hpq ▸ hnc)
    rw [← hS_eq_prod z hz pq hpq] at hpack
    have h1 : V_slice * (p₁_min * p₂_min) ≤ 25 * (L_a * L_b) :=
      (Nat.mul_le_mul hcard_z (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₂_ge _ hp2))).trans hpack
    calc V * (p₁_min * p₂_min)
        ≤ (V_slice * Z.card) * (p₁_min * p₂_min) := Nat.mul_le_mul_right _ hV_le_mul
      _ = Z.card * (V_slice * (p₁_min * p₂_min)) := by ring
      _ ≤ Z.card * (25 * (L_a * L_b)) := Nat.mul_le_mul_left _ h1
      _ = 25 * (Z.card * (L_a * L_b)) := by ring
  have hex_line : ∀ pq ∈ M, ∃ d : ℤ × ℤ, IsPrimDir d ∧
      V₁ * d.1.natAbs < L_a ∧ V₁ * d.2.natAbs < L_b ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H ∧
      (¬ (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * pq.1 * d.1.natAbs < L_a ∧ V₁ * pq.1 * d.2.natAbs < L_b) ∧
      (¬ (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * pq.2 * d.1.natAbs < L_a ∧ V₁ * pq.2 * d.2.natAbs < L_b) ∧
      (¬ (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 → ¬ (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * (pq.1 * pq.2) < max L_a L_b) := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    obtain ⟨z, hz, hcard_z⟩ := hex_slice pq hpq
    have hcard2 : 2 ≤ (S_sl z pq).card := hV_slice_ge2.trans hcard_z
    obtain ⟨ℓ, hprim, hon⟩ := exists_collinear_line hcard2 fun h ↦ hM2 ⟨pq, hpq, z, hz, hcard_z, h⟩
    have hSpq_sub : S_sl z pq ⊆ B₂.filter (onLine ℓ) := fun u hu ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hon u hu⟩
    have hPts_ge2 : 2 ≤ (B₂.filter (onLine ℓ)).card :=
      hcard2.trans (Finset.card_le_card hSpq_sub)
    obtain ⟨u_min, hu_min, k_max, hPts_le, hbd1, hbd2, _, hparam, hstep⟩ :=
      line_box_geometry hLa hLb hprim (show 1 ≤ (B₂.filter (onLine ℓ)).card by omega)
    change (B₂.filter (onLine ℓ)).card ≤ k_max + 1 at hPts_le
    have hV1_le : V₁ ≤ k_max := by
      have := hcard_z.trans (Finset.card_le_card hSpq_sub); omega
    obtain ⟨u_step, hu_step_B, hst1, hst2⟩ := hstep (by omega)
    set b' := a₁ * ℓ.1.1 + a₂ * ℓ.1.2
    have hb'_leH : b'.natAbs ≤ H := by
      have h1 := hB_val z hz u_step hu_step_B
      have h2 := hB_val z hz u_min (Finset.mem_filter.mp hu_min).1
      have : b' = f (z, u_step) - f (z, u_min) := by dsimp only [b', f]; rw [hst1, hst2]; ring
      dsimp only [f] at this; omega
    let kOf : ℕ × ℕ → ℕ := fun u ↦
      if hu : u ∈ B₂.filter (onLine ℓ) then Classical.choose (hparam u hu) else 0
    have hkOf : ∀ u ∈ B₂.filter (onLine ℓ), kOf u ≤ k_max ∧
        (u.1 : ℤ) = u_min.1 + (kOf u : ℤ) * ℓ.1.1 ∧
        (u.2 : ℤ) = u_min.2 + (kOf u : ℤ) * ℓ.1.2 := fun u hu ↦ by
      dsimp only [kOf]; split_ifs; exact Classical.choose_spec (hparam u hu)
    have hk_step : ∀ m : ℕ, 1 ≤ m →
        (∀ u₁ ∈ S_sl z pq, ∀ u₂ ∈ S_sl z pq, (m : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂)) →
        V₁ * m ≤ k_max := fun m hm hmod_all ↦ by
      let qMap : ℕ × ℕ → ℕ := fun u ↦ kOf u / m
      have hsub : (S_sl z pq).image qMap ⊆ Finset.range (k_max / m + 1) := fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (hkOf u (hSpq_sub hu)).1))
      have hinj : Set.InjOn qMap ((S_sl z pq : Finset _) : Set _) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
        have h1 := hkOf u₁ (hSpq_sub hu₁); have h2 := hkOf u₂ (hSpq_sub hu₂)
        have hmod : kOf u₁ % m = kOf u₂ % m := by
          exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
            (Int.emod_eq_zero_of_dvd (hmod_all u₁ hu₁ u₂ hu₂))
        have hk_eq : kOf u₁ = kOf u₂ := by
          have d1 := Nat.div_add_mod (kOf u₁) m; have d2 := Nat.div_add_mod (kOf u₂) m
          have hdiv : kOf u₁ / m = kOf u₂ / m := heq; rw [hdiv, hmod] at d1; omega
        rw [hk_eq] at h1; exact Prod.ext (by omega) (by omega)
      have hle : V_slice ≤ k_max / m + 1 := hcard_z.trans
        ((Finset.card_image_of_injOn hinj).symm.trans_le
          ((Finset.card_le_card hsub).trans_eq (Finset.card_range _)))
      exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.sub_le_of_le_add hle)
    have hdiff_eq : ∀ u₁ ∈ S_sl z pq, ∀ u₂ ∈ S_sl z pq,
        ((kOf u₁ : ℤ) - kOf u₂) * b' = f (z, u₁) - f (z, u₂) := fun u₁ hu₁ u₂ hu₂ ↦ by
      have h1 := hkOf u₁ (hSpq_sub hu₁); have h2 := hkOf u₂ (hSpq_sub hu₂)
      dsimp only [f, b']; rw [h1.2.1, h1.2.2, h2.2.1, h2.2.2]; ring
    have hdiv1 : ¬ (pq.1 : ℤ) ∣ b' → ∀ u₁ ∈ S_sl z pq, ∀ u₂ ∈ S_sl z pq,
        (pq.1 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ := fun hnd u₁ hu₁ u₂ hu₂ ↦
      ((Nat.prime_iff_prime_int.mp (hP₁_prime _ hp1)).dvd_or_dvd
        (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.1
          (Finset.mem_filter.mp hu₂).2.1)).resolve_right hnd
    have hdiv2 : ¬ (pq.2 : ℤ) ∣ b' → ∀ u₁ ∈ S_sl z pq, ∀ u₂ ∈ S_sl z pq,
        (pq.2 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ := fun hnd u₁ hu₁ u₂ hu₂ ↦
      ((Nat.prime_iff_prime_int.mp (hP₂_prime _ hp2)).dvd_or_dvd
        (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.2
          (Finset.mem_filter.mp hu₂).2.2)).resolve_right hnd
    refine ⟨ℓ.1, hprim,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hbd1,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hbd2, hb'_leH, ?_, ?_, ?_⟩
    · intro hnd1
      have hle := hk_step pq.1 (hP₁_prime _ hp1).pos (hdiv1 hnd1)
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd2⟩
    · intro hnd2
      have hle := hk_step pq.2 (hP₂_prime _ hp2).pos (hdiv2 hnd2)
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
      have hk_lt : k_max < max L_a L_b := by
        rcases hprim.2 with _ | ⟨_, _⟩
        · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]) (le_max_left _ _)
        · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]) (le_max_right _ _)
      exact lt_of_le_of_lt hle hk_lt
  by_cases hM1d : ∃ d : ℤ × ℤ, IsPrimDir d ∧ V₁ * d.1.natAbs < L_a ∧ V₁ * d.2.natAbs < L_b ∧
      a₁ * d.1 + a₂ * d.2 = 0
  · right; left
    obtain ⟨d, hprim, hb1, hb2, hker⟩ := hM1d
    have hdx_pos : 0 < d.1 := by
      rcases hprim.2 with h1 | ⟨h1, _⟩
      · exact h1
      · rw [h1, mul_zero, zero_add] at hker; nlinarith
    have hdy_pos : 0 < d.2 := by nlinarith
    have hker_nat : a₁ * (d.1.natAbs : ℤ) + a₂ * (d.2.natAbs : ℤ) = 0 := by
      rw [Int.natAbs_of_nonneg hdx_pos.le, Int.natAbs_of_nonneg hdy_pos.le]; exact hker
    have himg_sub : (Z ×ˢ B₂).image f ⊆ Z.biUnion fun z ↦
        B₂.image fun u ↦ z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨⟨z, u⟩, hzu, rfl⟩
      rcases Finset.mem_product.mp hzu with ⟨hz, hu⟩
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
    have himg : ((Z ×ˢ B₂).image f).card ≤ Z.card * (d.1.natAbs * L_b + L_a * d.2.natAbs) := by
      calc ((Z ×ˢ B₂).image f).card
          ≤ (Z.biUnion fun z ↦ B₂.image fun u ↦ z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card :=
              Finset.card_le_card himg_sub
        _ ≤ ∑ z ∈ Z, (B₂.image fun u ↦ z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Z, (d.1.natAbs * L_b + L_a * d.2.natAbs) := Finset.sum_le_sum fun z _ ↦
              card_image_le_of_kernel_vec (c := z) (L₁ := L_a) (L₂ := L_b)
                (Int.natAbs_pos.mpr hdx_pos.ne') (Int.natAbs_pos.mpr hdy_pos.ne') hker_nat
        _ = Z.card * (d.1.natAbs * L_b + L_a * d.2.natAbs) := by
              rw [Finset.sum_const, smul_eq_mul]
    calc ((Z ×ˢ B₂).image f).card * V₁
        ≤ Z.card * (d.1.natAbs * L_b + L_a * d.2.natAbs) * V₁ := Nat.mul_le_mul_right V₁ himg
      _ = Z.card * ((V₁ * d.1.natAbs) * L_b + L_a * (V₁ * d.2.natAbs)) := by ring
      _ ≤ Z.card * (L_a * L_b + L_a * L_b) := Nat.mul_le_mul_left _ (Nat.add_le_add
            (Nat.mul_le_mul_right L_b hb1.le) (Nat.mul_le_mul_left L_a hb2.le))
      _ = 2 * (Z.card * (L_a * L_b)) := by ring
  push Not at hM1d
  by_cases hM1b0 : V₁ * (p₁_min * p₂_min) < max L_a L_b
  · right; right; left; exact hM1b0
  right; right; right
  set S₁ := V₁ * p₁_min; set S₂ := V₁ * p₂_min
  set Dir₁ := (primDirsInBox (L_a / S₁) (L_b / S₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set Dir₂ := (primDirsInBox (L_a / S₂) (L_b / S₂)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_ax := ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D' := (nonAxisPrimDirs (L_a / V₁) (L_b / V₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  let B₁ := Dir₁.biUnion fun d ↦ P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let B₂_set := Dir₂.biUnion fun d ↦ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₂
  let Bax := D_ax.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let Bna := D'.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  have hM_cov : M ⊆ B₁ ∪ B₂_set ∪ Bax ∪ Bna := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    obtain ⟨d, hprim, hb1, hb2, hble, hnd1, hnd2, hnd12⟩ := hex_line pq hpq
    have hb_pos : 0 < (a₁ * d.1 + a₂ * d.2).natAbs := Int.natAbs_pos.mpr (hM1d d hprim hb1 hb2)
    by_cases h1 : (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
    · by_cases h2 : (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
      · by_cases hax : d.1 = 0 ∨ d.2 = 0
        · apply Finset.mem_union_left; apply Finset.mem_union_right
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
          apply Finset.mem_union_right
          have hd1_le : d.1.natAbs ≤ L_a / V₁ :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hb1.le)
          have hd2_le : d.2.natAbs ≤ L_b / V₁ :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hb2.le)
          have hx_pos : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
          have hd_na : d ∈ nonAxisPrimDirs (L_a / V₁) (L_b / V₁) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hprim⟩
            by_cases hy_pos : 0 < d.2
            · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_na, hb_pos, hble⟩,
            Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        obtain ⟨h21, h22⟩ := hnd2 h2
        have hS2_pos : 0 < S₂ := Nat.mul_pos hV₁ hp₂_min
        have h21' : S₂ * d.1.natAbs < L_a :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₂_ge _ hp2))) h21
        have h22' : S₂ * d.2.natAbs < L_b :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₂_ge _ hp2))) h22
        have hd_in : d ∈ Dir₂ := Finset.mem_filter.mpr
          ⟨mem_primDirsInBox_of_bounds hprim
            ((Nat.le_div_iff_mul_le hS2_pos).mpr (by rw [mul_comm]; exact h21'.le))
            ((Nat.le_div_iff_mul_le hS2_pos).mpr (by rw [mul_comm]; exact h22'.le)),
           hb_pos, hble⟩
        exact Finset.mem_biUnion.mpr ⟨d, hd_in,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, hp2⟩⟩
    · by_cases h2 : (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        obtain ⟨h11, h12⟩ := hnd1 h1
        have hS1_pos : 0 < S₁ := Nat.mul_pos hV₁ hp₁_min
        have h11' : S₁ * d.1.natAbs < L_a :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₁_ge _ hp1))) h11
        have h12' : S₁ * d.2.natAbs < L_b :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₁_ge _ hp1))) h12
        have hd_in : d ∈ Dir₁ := Finset.mem_filter.mpr
          ⟨mem_primDirsInBox_of_bounds hprim
            ((Nat.le_div_iff_mul_le hS1_pos).mpr (by rw [mul_comm]; exact h11'.le))
            ((Nat.le_div_iff_mul_le hS1_pos).mpr (by rw [mul_comm]; exact h12'.le)),
           hb_pos, hble⟩
        exact Finset.mem_biUnion.mpr ⟨d, hd_in,
          Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩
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
  have hB1 : B₁.card ≤ (2 + 2 * (L_a / S₁) * (L_b / S₁)) * (P₁.card * D₂) := by
    calc B₁.card
        ≤ ∑ d ∈ Dir₁, (P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dir₁, (P₁.card * D₂) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_left _ (hcap2_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = Dir₁.card * (P₁.card * D₂) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 + 2 * (L_a / S₁) * (L_b / S₁)) * (P₁.card * D₂) :=
            Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (card_primDirsInBox_le _ _))
  have hB2 : B₂_set.card ≤ (2 + 2 * (L_a / S₂) * (L_b / S₂)) * (D₁ * P₂.card) := by
    calc B₂_set.card
        ≤ ∑ d ∈ Dir₂, ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₂).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dir₂, (D₁ * P₂.card) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_right _ (hcap1_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = Dir₂.card * (D₁ * P₂.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 + 2 * (L_a / S₂) * (L_b / S₂)) * (D₁ * P₂.card) :=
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
  have hBna : Bna.card ≤ ∑ d ∈ D',
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
    Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _)
  have hunion : M.card ≤ B₁.card + B₂_set.card + Bax.card + Bna.card :=
    (Finset.card_le_card hM_cov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  exact hunion.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hB1 hB2) hBax) hBna)

/-! ### 4. Universal `r`-Dimensional Composite-Modulus Lattice Packing Lemma -/

/-- Universal `r`-dimensional composite-modulus lattice packing lemma: if a modular solution set
`S_m ⊆ ∏ j : Fin r, [0, L j)` for `m ∣ (c + ∑ j, a j * u j)` is full-dimensional (contains `r + 1`
affinely independent points) and some coordinate `j₀ : Fin r` satisfies `IsCoprime (m : ℤ) (a j₀)`,
then `S_m.card * m ≤ (2 * r + 1) ^ r * ∏ j, L j` (matching `25` at `r = 2` and `343` at `r = 3`). -/
theorem rDim_fullDim_card_mul_coprime_le {r m : ℕ} {L : Fin r → ℕ} {c : ℤ} {a : Fin r → ℤ}
    {j₀ : Fin r} (hcop : IsCoprime (m : ℤ) (a j₀))
    (hfull :
      let B := Fintype.piFinset fun j : Fin r ↦ Finset.range (L j)
      let Sm := B.filter fun u ↦ (m : ℤ) ∣ c + ∑ j : Fin r, a j * (u j : ℤ)
      ∃ u₀ ∈ Sm, ∃ u : Fin r → (Fin r → ℕ), (∀ i, u i ∈ Sm) ∧
        (Matrix.of fun j i : Fin r ↦ (u i j : ℤ) - (u₀ j : ℤ)).det ≠ 0) :
    let B := Fintype.piFinset fun j : Fin r ↦ Finset.range (L j)
    let Sm := B.filter fun u ↦ (m : ℤ) ∣ c + ∑ j : Fin r, a j * (u j : ℤ)
    Sm.card * m ≤ (2 * r + 1) ^ r * ∏ j : Fin r, L j := by
  classical
  dsimp only at hfull ⊢
  set B := Fintype.piFinset fun j : Fin r ↦ Finset.range (L j)
  set Sm := B.filter fun u ↦ (m : ℤ) ∣ c + ∑ j : Fin r, a j * (u j : ℤ)
  obtain ⟨u₀, hu₀, u, hu_mem, hdet0⟩ := hfull
  have hL_pos : ∀ j : Fin r, 1 ≤ L j := fun j ↦ by
    have := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu₀).1 j); omega
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ Fin.elim0 (hr0 ▸ j₀)
  set M₀ : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun j i : Fin r ↦ (u i j : ℤ) - (u₀ j : ℤ)
  set s : ℤ := if 0 < M₀.det then 1 else -1
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  set M : Matrix (Fin r) (Fin r) ℤ := M₀ * Matrix.diagonal fun i : Fin r ↦ if i = j₀ then s else 1
  have hM_entry : ∀ j i : Fin r, M j i = (if i = j₀ then s else 1) * M₀ j i := fun j i ↦ by
    simp only [M, Matrix.mul_diagonal]; ring
  have hM_det_pos : 0 < M.det := by
    have hdiag : (Matrix.diagonal fun i : Fin r ↦ if i = j₀ then s else (1 : ℤ)).det = s := by
      rw [Matrix.det_diagonal]
      simp
    rw [Matrix.det_mul, hdiag]
    dsimp only [s]; split_ifs with hpos
    · linarith
    · have : M₀.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet0
      linarith
  set D : ℤ := M.det
  have hM_col_lat : ∀ i : Fin r, (m : ℤ) ∣ ∑ j : Fin r, a j * M j i := fun i ↦ by
    have hcol0 : (m : ℤ) ∣ ∑ j : Fin r, a j * M₀ j i := by
      have hsub : ∑ j : Fin r, a j * M₀ j i =
          (c + ∑ j : Fin r, a j * (u i j : ℤ)) - (c + ∑ j : Fin r, a j * (u₀ j : ℤ)) := by
        simp only [M₀, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]; ring
      rw [hsub]
      exact dvd_sub (Finset.mem_filter.mp (hu_mem i)).2 (Finset.mem_filter.mp hu₀).2
    have heq : ∑ j : Fin r, a j * M j i =
        (if i = j₀ then s else 1) * ∑ j : Fin r, a j * M₀ j i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hM_entry]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hcol0 _
  have hM_bound : ∀ j i : Fin r, |M j i| ≤ (L j : ℤ) := fun j i ↦ by
    rw [hM_entry, abs_mul]
    have hs1 : |if i = j₀ then s else (1 : ℤ)| = 1 := by split_ifs <;> simp [hs_abs]
    rw [hs1, one_mul]
    have h1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hu_mem i)).1 j)
    have h0 := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu₀).1 j)
    exact abs_le.mpr (by simp only [M₀, Matrix.of_apply]; omega)
  let red : (Fin r → ℤ) → (Fin r → ℤ) := fun z ↦
    z - M *ᵥ (fun i ↦ (M.adjugate *ᵥ z) i / D)
  have hred_lat : ∀ z : Fin r → ℤ, (m : ℤ) ∣ ∑ j : Fin r, a j * (z j - red z j) := fun z ↦ by
    set q : Fin r → ℤ := fun i ↦ (M.adjugate *ᵥ z) i / D
    have hsub : ∀ j : Fin r, z j - red z j = (M *ᵥ q) j := fun j ↦ by
      simp only [red, Pi.sub_apply, sub_sub_cancel, q]
    simp_rw [hsub, Matrix.mulVec, dotProduct]
    have hrew : ∑ j : Fin r, a j * ∑ i : Fin r, M j i * q i =
        ∑ i : Fin r, q i * ∑ j : Fin r, a j * M j i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hM_col_lat i) _
  have hred_box : ∀ z : Fin r → ℤ, ∀ j : Fin r,
      -((r : ℤ) * (L j : ℤ)) ≤ red z j ∧ red z j < (r : ℤ) * (L j : ℤ) := by
    intro z j
    set q : Fin r → ℤ := fun i ↦ (M.adjugate *ᵥ z) i / D
    have hadj : ∀ i : Fin r, (M.adjugate *ᵥ red z) i = (M.adjugate *ᵥ z) i % D := fun i ↦ by
      have h1 : M.adjugate *ᵥ red z = M.adjugate *ᵥ z - D • q := by
        dsimp only [red, q]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      rw [h1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [Int.mul_ediv_add_emod ((M.adjugate *ᵥ z) i) D]
    have hcram : D * red z j = ∑ i : Fin r, M j i * ((M.adjugate *ᵥ red z) i) := by
      have h1 : D • red z = M *ᵥ (M.adjugate *ᵥ red z) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      simpa only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] using congrFun h1 j
    have habs : D * |red z j| < (r : ℤ) * (L j : ℤ) * D := by
      have h1 : D * |red z j| = |D * red z j| := by
        rw [abs_mul, abs_of_pos hM_det_pos]
      rw [h1, hcram]
      calc |∑ i : Fin r, M j i * ((M.adjugate *ᵥ red z) i)|
          ≤ ∑ i : Fin r, |M j i * ((M.adjugate *ᵥ red z) i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin r, (L j : ℤ) * (D - 1) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              have hlo : 0 ≤ (M.adjugate *ᵥ red z) i := hadj i ▸ Int.emod_nonneg _ (by omega)
              have hhi : (M.adjugate *ᵥ red z) i < D := hadj i ▸ Int.emod_lt_of_pos _ hM_det_pos
              rw [abs_of_nonneg hlo]
              exact mul_le_mul (hM_bound j i) (by omega) hlo (by positivity)
        _ = (r : ℤ) * ((L j : ℤ) * (D - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < (r : ℤ) * (L j : ℤ) * D := by
              have hLposZ : (0 : ℤ) < (L j : ℤ) := by exact_mod_cast hL_pos j
              have hrposZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr_pos
              nlinarith
    have hlt : |red z j| < (r : ℤ) * (L j : ℤ) := by nlinarith
    have := abs_lt.mp hlt
    exact ⟨by omega, this.2⟩
  let eVec : ℕ → (Fin r → ℤ) := fun k ↦ Pi.single j₀ (k : ℤ)
  let φ : ℕ → (Fin r → ℤ) := fun k ↦ red (eVec k)
  have hφ_incong : ∀ k₁ ∈ Finset.range m, ∀ k₂ ∈ Finset.range m,
      (m : ℤ) ∣ ∑ j : Fin r, a j * (φ k₁ j - φ k₂ j) → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ hdvd
    have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂
    have hlat1 := hred_lat (eVec k₁)
    have hlat2 := hred_lat (eVec k₂)
    have hdvd_e : (m : ℤ) ∣ ∑ j : Fin r, a j * (eVec k₁ j - eVec k₂ j) := by
      have hid : ∑ j : Fin r, a j * (eVec k₁ j - eVec k₂ j) =
          (∑ j : Fin r, a j * (eVec k₁ j - φ k₁ j)) -
          (∑ j : Fin r, a j * (eVec k₂ j - φ k₂ j)) +
          ∑ j : Fin r, a j * (φ k₁ j - φ k₂ j) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hid]; exact dvd_add (dvd_sub hlat1 hlat2) hdvd
    have hsum_eq : ∑ j : Fin r, a j * (eVec k₁ j - eVec k₂ j) =
        a j₀ * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      rw [Finset.sum_eq_single j₀]
      · simp [eVec]
      · intro j _ hne; simp [eVec, Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    rw [hsum_eq] at hdvd_e
    rcases hcop.dvd_of_dvd_mul_left hdvd_e with ⟨q, hq⟩
    have : q = 0 := by nlinarith
    rw [this, mul_zero] at hq; omega
  set F : Finset (Fin r → ℤ) := (Finset.range m).image φ
  have hφ_inj : Set.InjOn φ (Finset.range m : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦
    hφ_incong k₁ hk₁ k₂ hk₂ (by simp [heq])
  have hF_card : F.card = m := (Finset.card_image_of_injOn hφ_inj).trans (Finset.card_range m)
  set Target : Finset (Fin r → ℤ) := Fintype.piFinset fun j : Fin r ↦
    Finset.Ico (-((r : ℤ) * (L j : ℤ))) (((r + 1 : ℕ) : ℤ) * (L j : ℤ))
  let pack : (Fin r → ℕ) × (Fin r → ℤ) → (Fin r → ℤ) := fun xy j ↦ (xy.1 j : ℤ) + xy.2 j
  have hpack_mem : (Sm ×ˢ F).image pack ⊆ Target := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    refine Fintype.mem_piFinset.mpr fun j ↦ ?_
    have hxj := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 j)
    have hyj := hred_box (eVec k) j
    refine Finset.mem_Ico.mpr ⟨by dsimp only [pack, φ]; omega, ?_⟩
    dsimp only [pack, φ]; push_cast; linarith
  have hpack_inj : Set.InjOn pack ((Sm ×ˢ F : Finset _) : Set _) := by
    rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp h2 with ⟨hx₂, hy₂⟩
    rcases Finset.mem_image.mp hy₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨k₂, hk₂, rfl⟩
    have hdiff : ∀ j : Fin r, φ k₁ j - φ k₂ j = (x₂ j : ℤ) - (x₁ j : ℤ) := fun j ↦ by
      have := congrFun heq j; dsimp only [pack] at this; linarith
    have hdvd : (m : ℤ) ∣ ∑ j : Fin r, a j * (φ k₁ j - φ k₂ j) := by
      simp_rw [hdiff]
      have hid : ∑ j : Fin r, a j * ((x₂ j : ℤ) - (x₁ j : ℤ)) =
          (c + ∑ j : Fin r, a j * (x₂ j : ℤ)) - (c + ∑ j : Fin r, a j * (x₁ j : ℤ)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hid]
      exact dvd_sub (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2
    have hk_eq : k₁ = k₂ := hφ_incong k₁ hk₁ k₂ hk₂ hdvd
    subst hk_eq
    have hx_eq : x₁ = x₂ := funext fun j ↦ by
      have := hdiff j; omega
    exact Prod.ext hx_eq rfl
  have hTarget_card : Target.card = (2 * r + 1) ^ r * ∏ j : Fin r, L j := by
    rw [Fintype.card_piFinset]
    have hterm : ∀ j : Fin r,
        (Finset.Ico (-((r : ℤ) * (L j : ℤ))) (((r + 1 : ℕ) : ℤ) * (L j : ℤ))).card =
          (2 * r + 1) * L j := fun j ↦ by
      rw [Int.card_Ico]
      have : ((r + 1 : ℕ) : ℤ) * (L j : ℤ) - -((r : ℤ) * (L j : ℤ)) =
          (((2 * r + 1) * L j : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc Sm.card * m = Sm.card * F.card := by rw [hF_card]
    _ = ((Sm ×ˢ F).image pack).card := by
        rw [Finset.card_image_of_injOn hpack_inj, Finset.card_product]
    _ ≤ Target.card := Finset.card_le_card hpack_mem
    _ = (2 * r + 1) ^ r * ∏ j : Fin r, L j := hTarget_card

/-! ### 5. Universal `r`-Dimensional Affinely-Independent Tuple Bound -/

private theorem exists_int_ortho_of_lt {r m : ℕ} (hm : m < r) (v : Fin m → (Fin r → ℤ)) :
    ∃ n : Fin r → ℤ, n ≠ 0 ∧ ∀ i : Fin m, ∑ j : Fin r, n j * v i j = 0 := by
  let L : (Fin r → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun x i ↦ ∑ j : Fin r, x j * (v i j : ℚ)
      map_add' := fun x y ↦ funext fun i ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℚ (Fin r → ℚ) = r := Module.finrank_fin_fun ℚ
    have hcod : Module.finrank ℚ (Fin m → ℚ) = m := Module.finrank_fin_fun ℚ
    have hrng : Module.finrank ℚ (LinearMap.range L) ≤ m :=
      (Submodule.finrank_le (LinearMap.range L)).trans_eq hcod
    omega
  have hker_nt : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨x, hx_ker⟩, hx_ne0⟩ := exists_ne (0 : LinearMap.ker L)
  have hx_ne : x ≠ 0 := fun h ↦ hx_ne0 (Subtype.ext h)
  set D : ℕ := ∏ j : Fin r, (x j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (x j).pos
  let n : Fin r → ℤ := fun j ↦ (x j).num * ((D / (x j).den : ℕ) : ℤ)
  have hn_cast : ∀ j : Fin r, (n j : ℚ) = (D : ℚ) * x j := fun j ↦ by
    have hdvd : (x j).den ∣ D := Finset.dvd_prod_of_mem (fun k ↦ (x k).den) (Finset.mem_univ j)
    have hmul : ((D / (x j).den : ℕ) : ℚ) * ((x j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((x j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x j).pos.ne'
    simp only [n, Int.cast_mul, Int.cast_natCast]
    rw [show ((x j).num : ℚ) * ((D / (x j).den : ℕ) : ℚ) =
        ((D / (x j).den : ℕ) : ℚ) * ((x j).den : ℚ) * (((x j).num : ℚ) / ((x j).den : ℚ)) by
          field_simp [hden_ne],
      hmul, Rat.num_div_den]
  have hn_ne : n ≠ 0 := by
    intro hn0
    apply hx_ne
    funext j
    have h0 : (n j : ℚ) = 0 := by rw [congrFun hn0 j]; simp
    rw [hn_cast j] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  refine ⟨n, hn_ne, fun i ↦ ?_⟩
  have hQ : ((∑ j : Fin r, n j * v i j : ℤ) : ℚ) = 0 := by
    push_cast
    simp_rw [hn_cast, mul_assoc, ← Finset.mul_sum]
    have hLi : ∑ j : Fin r, x j * (v i j : ℚ) = 0 := congrFun (LinearMap.mem_ker.mp hx_ker) i
    rw [hLi, mul_zero]
  exact_mod_cast hQ

/-- Universal `r`-dimensional affinely-independent `(r + 1)`-tuple bound: for every `r ≥ 1` and
every finite set `N ⊆ ℤ^r`, there exists a maximally populated affine hyperplane
`H = {w | ∑ j, n j * w j = d}` (`n ≠ 0`) whose complement `q = |N \ H|` satisfies
`q ^ (r + 1) ≤ #{ordered affinely independent (r + 1)-tuples in N ^ (r + 1)}`. -/
theorem ordered_affinelyIndependent_tuples_ge_pow {r : ℕ} (hr : 1 ≤ r)
    (N : Finset (Fin r → ℤ)) :
    ∃ (n : Fin r → ℤ) (d : ℤ), n ≠ 0 ∧
      (∀ (n' : Fin r → ℤ) (d' : ℤ), n' ≠ 0 →
        (N.filter fun w ↦ ∑ j : Fin r, n' j * w j = d').card ≤
          (N.filter fun w ↦ ∑ j : Fin r, n j * w j = d).card) ∧
      (N \ N.filter fun w ↦ ∑ j : Fin r, n j * w j = d).card ^ (r + 1) ≤
        ((Fintype.piFinset fun _ : Fin (r + 1) ↦ N).filter fun u ↦
          (Matrix.of fun i j : Fin r ↦ u i.succ j - u 0 j).det ≠ 0).card := by
  classical
  set j₀ : Fin r := ⟨0, hr⟩
  set Cands : Finset ℕ := (Finset.range (N.card + 1)).filter fun m ↦
    ∃ (n : Fin r → ℤ) (d : ℤ), n ≠ 0 ∧ (N.filter fun w ↦ ∑ j : Fin r, n j * w j = d).card = m
  have hCands_ne : Cands.Nonempty := by
    let n₁ : Fin r → ℤ := Pi.single j₀ 1
    have hn₁ : n₁ ≠ 0 := fun h ↦ by
      have := congrFun h j₀; simp [n₁] at this
    refine ⟨(N.filter fun w ↦ ∑ j : Fin r, n₁ j * w j = 0).card, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), n₁, 0, hn₁, rfl⟩⟩
  set M_max := Cands.max' hCands_ne
  obtain ⟨n₀, d₀, hn₀_ne, hM_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem Cands hCands_ne)).2
  have hmax : ∀ (n' : Fin r → ℤ) (d' : ℤ), n' ≠ 0 →
      (N.filter fun w ↦ ∑ j : Fin r, n' j * w j = d').card ≤
        (N.filter fun w ↦ ∑ j : Fin r, n₀ j * w j = d₀).card := fun n' d' hn' ↦ by
    rw [hM_eq]
    exact Finset.le_max' Cands _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), n', d', hn', rfl⟩)
  set q := (N \ N.filter fun w ↦ ∑ j : Fin r, n₀ j * w j = d₀).card
  have hq_le_N : q ≤ N.card := Finset.card_le_card Finset.sdiff_subset
  have hq_le_off : ∀ (n' : Fin r → ℤ) (d' : ℤ), n' ≠ 0 →
      q ≤ (N.filter fun w ↦ ∑ j : Fin r, n' j * w j ≠ d').card := fun n' d' hn' ↦ by
    have h1 := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun w ↦ ∑ j : Fin r, n₀ j * w j = d₀) N)
    have h2 := Finset.card_filter_add_card_filter_not (s := N)
      (p := fun w ↦ ∑ j : Fin r, n' j * w j = d')
    simp only [← ne_eq] at h2
    have hle := hmax n' d' hn'
    dsimp only [q]; omega
  refine ⟨n₀, d₀, hn₀_ne, hmax, ?_⟩
  let AffIndep : ∀ k : ℕ, (Fin (k + 1) → (Fin r → ℤ)) → Prop := fun k u ↦
    LinearIndependent ℚ (fun (i : Fin k) (j : Fin r) ↦ ((u i.succ j - u 0 j : ℤ) : ℚ))
  let Good : ∀ k : ℕ, Finset (Fin (k + 1) → (Fin r → ℤ)) := fun k ↦
    (Fintype.piFinset fun _ : Fin (k + 1) ↦ N).filter (AffIndep k)
  have hInd : ∀ k ≤ r, q ^ (k + 1) ≤ (Good k).card := by
    intro k hk
    induction k with
    | zero =>
      rw [pow_one]
      have hcard : (Good 0).card = N.card := by
        have heq : Good 0 = Fintype.piFinset fun _ : Fin 1 ↦ N := by
          ext u; simp only [Good, Finset.mem_filter, and_iff_left_iff_imp]
          intro _
          exact linearIndependent_empty_type
        rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          pow_one]
      rw [hcard]; exact hq_le_N
    | succ m ih =>
      have hm_lt : m < r := by omega
      have hstep : (Good m).card * q ≤ (Good (m + 1)).card := by
        let ortho : (Fin (m + 1) → (Fin r → ℤ)) → Fin r → ℤ := fun u ↦
          Classical.choose (exists_int_ortho_of_lt hm_lt fun (i : Fin m) j ↦ u i.succ j - u 0 j)
        have hortho_spec : ∀ u : Fin (m + 1) → (Fin r → ℤ),
            ortho u ≠ 0 ∧ ∀ i : Fin m, ∑ j : Fin r, ortho u j * (u i.succ j - u 0 j) = 0 :=
          fun u ↦ Classical.choose_spec
            (exists_int_ortho_of_lt hm_lt fun (i : Fin m) j ↦ u i.succ j - u 0 j)
        let extSet : (Fin (m + 1) → (Fin r → ℤ)) → Finset (Fin (m + 2) → (Fin r → ℤ)) :=
          fun u ↦ (N.filter fun w ↦
            ∑ j : Fin r, ortho u j * w j ≠ ∑ j : Fin r, ortho u j * u 0 j).image (Fin.snoc u)
        have hdisj : ((Good m : Finset _) : Set _).PairwiseDisjoint extSet := by
          intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          rcases Finset.mem_image.mp ht₁ with ⟨w₁, _, rfl⟩
          rcases Finset.mem_image.mp ht₂ with ⟨w₂, _, heq⟩
          apply hne
          have := congrArg Fin.init heq
          simpa only [Fin.init_snoc] using this.symm
        have hsub : (Good m).biUnion extSet ⊆ Good (m + 1) := by
          intro t ht
          rcases Finset.mem_biUnion.mp ht with ⟨u, hu, ht'⟩
          rcases Finset.mem_image.mp ht' with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hu with ⟨huN, huLI⟩
          rcases Finset.mem_filter.mp hw with ⟨hwN, hw_ne⟩
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
            · simpa only [Fin.snoc_last] using hwN
            · simpa only [Fin.snoc_castSucc] using Fintype.mem_piFinset.mp huN i'
          · dsimp only [AffIndep]
            rw [Fintype.linearIndependent_iff]
            intro g hg
            set uw : Fin (m + 2) → (Fin r → ℤ) := Fin.snoc u w
            have h0_eq : uw 0 = u 0 := by
              rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl]
              simp only [uw, Fin.snoc_castSucc]
            have hdot : ∑ j : Fin r, (ortho u j : ℚ) *
                (∑ i : Fin (m + 1), g i * ((uw i.succ j - uw 0 j : ℤ) : ℚ)) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hj := congrFun hg j
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
              rw [hj, mul_zero]
            have hswap : ∑ i : Fin (m + 1), g i *
                ∑ j : Fin r, (ortho u j : ℚ) * ((uw i.succ j - uw 0 j : ℤ) : ℚ) = 0 := by
              rw [← hdot]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            have hterm_zero : ∀ i : Fin m,
                ∑ j : Fin r, (ortho u j : ℚ) * ((uw i.castSucc.succ j - uw 0 j : ℤ) : ℚ) = 0 := by
              intro i
              have hi_eq : uw i.castSucc.succ = u i.succ := by
                rw [show i.castSucc.succ = i.succ.castSucc from rfl]
                simp only [uw, Fin.snoc_castSucc]
              rw [hi_eq, h0_eq]
              have hz : ((∑ j : Fin r, ortho u j * (u i.succ j - u 0 j) : ℤ) : ℚ) = 0 := by
                rw [(hortho_spec u).2 i]; simp
              simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub] using hz
            rw [Fin.sum_univ_castSucc] at hswap
            have hsum0 : ∑ i : Fin m, g i.castSucc *
                ∑ j : Fin r, (ortho u j : ℚ) * ((uw i.castSucc.succ j - uw 0 j : ℤ) : ℚ) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by rw [hterm_zero i, mul_zero]
            rw [hsum0, zero_add] at hswap
            have hlast_ne : ∑ j : Fin r, (ortho u j : ℚ) *
                ((uw (Fin.last m).succ j - uw 0 j : ℤ) : ℚ) ≠ 0 := by
              have hls : uw (Fin.last m).succ = w := by
                rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl]
                simp only [uw, Fin.snoc_last]
              rw [hls, h0_eq]
              intro h0
              have hZ : ∑ j : Fin r, ortho u j * (w j - u 0 j) = 0 := by
                have hQ : ((∑ j : Fin r, ortho u j * (w j - u 0 j) : ℤ) : ℚ) = 0 := by
                  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub] using h0
                exact_mod_cast hQ
              simp only [mul_sub, Finset.sum_sub_distrib] at hZ
              exact hw_ne (by linarith)
            have hglast : g (Fin.last m) = 0 := (mul_eq_zero.mp hswap).resolve_right hlast_ne
            have hinit_zero : ∑ i : Fin m, g i.castSucc •
                (fun j : Fin r ↦ ((u i.succ j - u 0 j : ℤ) : ℚ)) = 0 := by
              funext j
              have hj := congrFun hg j
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
              rw [Fin.sum_univ_castSucc, hglast, zero_mul, add_zero] at hj
              rw [← hj]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hi_eq : uw i.castSucc.succ = u i.succ := by
                rw [show i.castSucc.succ = i.succ.castSucc from rfl]
                simp only [uw, Fin.snoc_castSucc]
              rw [hi_eq, h0_eq]
            have hginit := Fintype.linearIndependent_iff.mp huLI (fun i ↦ g i.castSucc) hinit_zero
            intro i
            exact Fin.lastCases hglast hginit i
        calc (Good m).card * q
            = ∑ _u ∈ Good m, q := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ Good m, (extSet u).card := Finset.sum_le_sum fun u _ ↦ by
                dsimp only [extSet]
                rw [Finset.card_image_of_injective _ fun w₁ w₂ h ↦ by
                  simpa only [Fin.snoc_last] using congrFun h (Fin.last (m + 1))]
                exact hq_le_off (ortho u) (∑ j : Fin r, ortho u j * u 0 j) (hortho_spec u).1
          _ = ((Good m).biUnion extSet).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (Good (m + 1)).card := Finset.card_le_card hsub
      calc q ^ (m + 2) = q ^ (m + 1) * q := by rw [pow_succ]
        _ ≤ (Good m).card * q := Nat.mul_le_mul_right q (ih (by omega))
        _ ≤ (Good (m + 1)).card := hstep
  refine (hInd r le_rfl).trans (Finset.card_le_card fun u hu ↦ ?_)
  rcases Finset.mem_filter.mp hu with ⟨huN, huLI⟩
  refine Finset.mem_filter.mpr ⟨huN, fun hdet0 ↦ ?_⟩
  set M_Z : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j : Fin r ↦ u i.succ j - u 0 j
  set M_Q : Matrix (Fin r) (Fin r) ℚ := (Int.castRingHom ℚ).mapMatrix M_Z
  have hdetQ : M_Qᵀ.det = 0 := by
    rw [Matrix.det_transpose, ← RingHom.map_det (Int.castRingHom ℚ) M_Z, hdet0, map_zero]
  obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  have hlin : ∑ i : Fin r, c i • (fun j : Fin r ↦ ((u i.succ j - u 0 j : ℤ) : ℚ)) = 0 := by
    funext j
    have hj := congrFun hc_zero j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_Q, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom, M_Z, Matrix.of_apply, Pi.zero_apply] at hj
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using hj
  exact hc_ne (funext fun i ↦ Fintype.linearIndependent_iff.mp huLI c hlin i)

end Papers.rank2_umans_wang_refutation

end
