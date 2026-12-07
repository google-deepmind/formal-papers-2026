module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Papers.rank2_umans_wang_refutation.Rank3PlaneGeometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Log

import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedPotential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D Potential-Drop Iteration and Subset-Initialized Sliced Potential Drop

This internal helper module provides the two potential-drop iteration engines used in the
unconditional 4-band nested rank-3 super-Chebyshev refutation:

* `Papers.rank2_umans_wang_refutation.potential_drop_iteration_3d`: 3D potential-drop iteration on
  `B × P₄` covering `(P₁ × P₂ × P₃) × P₄`, using `ordered_affinelyIndependent_tuples_ge_pow` at
  `r = 3` and quartic Holder, halting with either a heavy plane `Π(p₄)` (Branch B) or a halted 3D
  subgraph `(U', G', T', Δ)` with `(Δ : ℝ) ^ 4 ≤ s₄ * lam ^ (-4) * |P₄| ^ 3` (Branch A).
* `Papers.rank2_umans_wang_refutation.heavy_triples_extract_3d`: extracts a dense set of heavy
  prime triples `M ⊆ P₁ × (P₂ × P₃)` from Outcome A of `potential_drop_iteration_3d`.
* `Papers.rank2_umans_wang_refutation.sliced_potential_drop_iteration_subset`: subset-initialized
  sliced potential-drop iteration for an arbitrary dense initial subset `T₀ ⊆ P₁ × (P₂ × P₃)`
  (reused for both Branch B2 at `|Z| = 1` and Branch B4 on the shrunken 3D box).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 1. Quartic Holder and 3D Affinely-Independent Quadruple Bound -/

private theorem pow4_sum_le_cube_card_mul_sum_pow4 {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ i ∈ s, g i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, g i ^ 4 := by
  have h1 : (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ i ∈ s, g i ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h4eq : ∑ i ∈ s, (g i ^ 2) ^ 2 = ∑ i ∈ s, g i ^ 4 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h4eq] at h2
  calc (∑ i ∈ s, g i) ^ 4 = ((∑ i ∈ s, g i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, g i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, g i ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, g i ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, g i ^ 4 := by ring

private theorem quartic_delta_bound {lam Δ U P₄ s₄ S₁ S₄ : ℝ}
    (hlam₀ : 0 < lam) (hΔ : 0 ≤ Δ) (hU : 0 < U) (hP₄ : 0 ≤ P₄)
    (h1 : lam * Δ * U ≤ S₁) (h2 : S₁ ^ 4 ≤ P₄ ^ 3 * S₄) (h3 : S₄ ≤ s₄ * U ^ 4) :
    Δ ^ 4 ≤ s₄ * lam ^ (-4 : ℝ) * P₄ ^ 3 := by
  have hpow4 : (lam * Δ * U) ^ 4 ≤ P₄ ^ 3 * (s₄ * U ^ 4) :=
    (pow_le_pow_left₀ (by positivity) h1 4).trans
      (h2.trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg hP₄ 3)))
  have hlam4 : lam ^ 4 * Δ ^ 4 ≤ s₄ * P₄ ^ 3 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hU 4)
    calc lam ^ 4 * Δ ^ 4 * U ^ 4 = (lam * Δ * U) ^ 4 := by ring
      _ ≤ P₄ ^ 3 * (s₄ * U ^ 4) := hpow4
      _ = s₄ * P₄ ^ 3 * U ^ 4 := by ring
  have hneg4 : lam ^ (-4 : ℝ) = (lam ^ 4)⁻¹ := by
    rw [Real.rpow_neg hlam₀.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hneg4, show s₄ * (lam ^ 4)⁻¹ * P₄ ^ 3 = (s₄ * P₄ ^ 3) / lam ^ 4 by ring]
  exact (le_div_iff₀ (pow_pos hlam₀ 4)).mpr (by rw [mul_comm]; exact hlam4)

private def pt3ToFin3 (u : ℕ × ℕ × ℕ) : Fin 3 → ℤ :=
  fun i ↦ match i with | ⟨0, _⟩ => (u.1 : ℤ) | ⟨1, _⟩ => (u.2.1 : ℤ) | ⟨2, _⟩ => (u.2.2 : ℤ)

private theorem pt3ToFin3_inj : Function.Injective pt3ToFin3 := by
  intro u v h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  dsimp only [pt3ToFin3] at h0 h1 h2
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private theorem quad_card_transfer (N : Finset (ℕ × ℕ × ℕ)) :
    let Nz : Finset (Fin 3 → ℤ) := N.image pt3ToFin3
    ((Fintype.piFinset fun _ : Fin 4 ↦ Nz).filter fun u ↦
      (Matrix.of fun i j : Fin 3 ↦ u i.succ j - u 0 j).det ≠ 0).card ≤
      ((N ×ˢ (N ×ˢ (N ×ˢ N))).filter fun q ↦ det3 q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0).card := by
  classical
  dsimp only
  set Nz : Finset (Fin 3 → ℤ) := N.image pt3ToFin3
  let dec : (Fin 3 → ℤ) → ℕ × ℕ × ℕ := fun w ↦ ((w 0).toNat, (w 1).toNat, (w 2).toNat)
  have hback : ∀ w ∈ Nz, pt3ToFin3 (dec w) = w := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    funext i; fin_cases i <;> simp [dec, pt3ToFin3]
  have hback_mem : ∀ w ∈ Nz, dec w ∈ N := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    simpa [dec, pt3ToFin3] using hu
  let toQuad : (Fin 4 → (Fin 3 → ℤ)) →
      (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
    fun f ↦ (dec (f 0), dec (f 1), dec (f 2), dec (f 3))
  have hinj : Set.InjOn toQuad
      (((Fintype.piFinset fun _ : Fin 4 ↦ Nz).filter fun u ↦
        (Matrix.of fun i j : Fin 3 ↦ u i.succ j - u 0 j).det ≠ 0 : Finset _) : Set _) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hm1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf₁).1
    have hm2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf₂).1
    have e0 : dec (f₁ 0) = dec (f₂ 0) := congrArg Prod.fst heq
    have e1 : dec (f₁ 1) = dec (f₂ 1) := congrArg (fun p ↦ p.2.1) heq
    have e2 : dec (f₁ 2) = dec (f₂ 2) := congrArg (fun p ↦ p.2.2.1) heq
    have e3 : dec (f₁ 3) = dec (f₂ 3) := congrArg (fun p ↦ p.2.2.2) heq
    funext k
    fin_cases k
    · change f₁ 0 = f₂ 0; rw [← hback _ (hm1 0), ← hback _ (hm2 0), e0]
    · change f₁ 1 = f₂ 1; rw [← hback _ (hm1 1), ← hback _ (hm2 1), e1]
    · change f₁ 2 = f₂ 2; rw [← hback _ (hm1 2), ← hback _ (hm2 2), e2]
    · change f₁ 3 = f₂ 3; rw [← hback _ (hm1 3), ← hback _ (hm2 3), e3]
  have hsub : ((Fintype.piFinset fun _ : Fin 4 ↦ Nz).filter fun u ↦
      (Matrix.of fun i j : Fin 3 ↦ u i.succ j - u 0 j).det ≠ 0).image toQuad ⊆
      (N ×ˢ (N ×ˢ (N ×ˢ N))).filter fun q ↦ det3 q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨f, hf, rfl⟩
    rcases Finset.mem_filter.mp hf with ⟨hfpi, hdet⟩
    have hm := Fintype.mem_piFinset.mp hfpi
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hback_mem _ (hm 0),
      Finset.mem_product.mpr ⟨hback_mem _ (hm 1),
        Finset.mem_product.mpr ⟨hback_mem _ (hm 2), hback_mem _ (hm 3)⟩⟩⟩, ?_⟩
    have hc : ∀ (k : Fin 4) (j : Fin 3), pt3ToFin3 (dec (f k)) j = f k j := fun k j ↦
      congrFun (hback _ (hm k)) j
    have hdet_eq : det3 (dec (f 0)) (dec (f 1)) (dec (f 2)) (dec (f 3)) =
        (Matrix.of fun i j : Fin 3 ↦ f i.succ j - f 0 j).det := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
      have a0 : ((dec (f 0)).1 : ℤ) = f 0 0 := hc 0 0
      have a1 : ((dec (f 0)).2.1 : ℤ) = f 0 1 := hc 0 1
      have a2 : ((dec (f 0)).2.2 : ℤ) = f 0 2 := hc 0 2
      have b0 : ((dec (f 1)).1 : ℤ) = f 1 0 := hc 1 0
      have b1 : ((dec (f 1)).2.1 : ℤ) = f 1 1 := hc 1 1
      have b2 : ((dec (f 1)).2.2 : ℤ) = f 1 2 := hc 1 2
      have c0 : ((dec (f 2)).1 : ℤ) = f 2 0 := hc 2 0
      have c1 : ((dec (f 2)).2.1 : ℤ) = f 2 1 := hc 2 1
      have c2 : ((dec (f 2)).2.2 : ℤ) = f 2 2 := hc 2 2
      have d0 : ((dec (f 3)).1 : ℤ) = f 3 0 := hc 3 0
      have d1 : ((dec (f 3)).2.1 : ℤ) = f 3 1 := hc 3 1
      have d2 : ((dec (f 3)).2.2 : ℤ) = f 3 2 := hc 3 2
      dsimp only [det3, dot3, cross3, diff3]
      rw [a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]; ring
    dsimp only [toQuad]; rw [hdet_eq]; exact hdet
  exact (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)

private theorem ordered_noncoplanar_quads_ge_pow4 (N : Finset (ℕ × ℕ × ℕ)) :
    ∃ (n : ℤ × ℤ × ℤ) (d : ℤ), IsPrimVec3 n ∧
      (N \ N.filter (onPlane3 n d)).card ^ 4 ≤
        ((N ×ˢ (N ×ˢ (N ×ˢ N))).filter fun q ↦ det3 q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0).card := by
  classical
  set Nz : Finset (Fin 3 → ℤ) := N.image pt3ToFin3
  obtain ⟨nv, dv, hnv_ne, _, hpow⟩ := ordered_affinelyIndependent_tuples_ge_pow (r := 3)
    (by decide) Nz
  have hnv_t_ne : (nv 0, nv 1, nv 2) ≠ (0, 0, 0) := fun h0 ↦ by
    apply hnv_ne; funext i
    have h0' : nv 0 = 0 := congrArg Prod.fst h0
    have h1' : nv 1 = 0 := congrArg (fun p ↦ p.2.1) h0
    have h2' : nv 2 = 0 := congrArg (fun p ↦ p.2.2) h0
    fin_cases i
    · exact h0'
    · exact h1'
    · exact h2'
  obtain ⟨n, hprim, s, hs_ne, hs1, hs2, hs3⟩ := exists_primVec3_of_ne_zero hnv_t_ne
  dsimp only at hs1 hs2 hs3
  have hplane_iff : ∀ u : ℕ × ℕ × ℕ,
      (∑ j : Fin 3, nv j * pt3ToFin3 u j = dv) ↔
        s * (n.1 * (u.1 : ℤ) + n.2.1 * (u.2.1 : ℤ) + n.2.2 * (u.2.2 : ℤ)) = dv := fun u ↦ by
    rw [Fin.sum_univ_three]
    dsimp only [pt3ToFin3]; rw [hs1, hs2, hs3]; constructor <;> intro h <;> linarith
  by_cases hsd : s ∣ dv
  · rcases hsd with ⟨d₀, rfl⟩
    refine ⟨n, d₀, hprim, ?_⟩
    have hsdiff_eq : (N \ N.filter (onPlane3 n d₀)).card =
        (Nz \ Nz.filter fun w ↦ ∑ j : Fin 3, nv j * w j = s * d₀).card := by
      have himg : (N \ N.filter (onPlane3 n d₀)).image pt3ToFin3 =
          Nz \ Nz.filter fun w ↦ ∑ j : Fin 3, nv j * w j = s * d₀ := by
        ext w; simp only [Nz, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨huN, huNot⟩, rfl⟩
          refine ⟨⟨u, huN, rfl⟩, fun ⟨_, hsum⟩ ↦ huNot ⟨huN, ?_⟩⟩
          exact mul_left_cancel₀ hs_ne ((hplane_iff u).mp hsum)
        · rintro ⟨⟨u, huN, rfl⟩, hnot⟩
          refine ⟨u, ⟨huN, fun ⟨_, hon⟩ ↦ hnot ⟨⟨u, huN, rfl⟩, ?_⟩⟩, rfl⟩
          exact (hplane_iff u).mpr (by unfold onPlane3 at hon; rw [hon])
      rw [← himg, Finset.card_image_of_injective _ pt3ToFin3_inj]
    rw [hsdiff_eq]
    exact hpow.trans (quad_card_transfer N)
  · refine ⟨n, 0, hprim, ?_⟩
    have hfilt_empty : Nz.filter (fun w ↦ ∑ j : Fin 3, nv j * w j = dv) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      rcases Finset.mem_filter.mp hw with ⟨hwN, hsum⟩
      rcases Finset.mem_image.mp hwN with ⟨u, _, rfl⟩
      exact hsd ⟨_, ((hplane_iff u).mp hsum).symm⟩
    have hle : (N \ N.filter (onPlane3 n 0)).card ≤
        (Nz \ Nz.filter fun w ↦ ∑ j : Fin 3, nv j * w j = dv).card := by
      rw [hfilt_empty, Finset.sdiff_empty, Finset.card_image_of_injective _ pt3ToFin3_inj]
      exact Finset.card_le_card Finset.sdiff_subset
    exact (Nat.pow_le_pow_left hle 4).trans (hpow.trans (quad_card_transfer N))

private theorem sum_pow4_noncoplanar_le
    {B U' : Finset (ℕ × ℕ × ℕ)} {P₄ : Finset ℕ} {G' : Finset ((ℕ × ℕ × ℕ) × ℕ)}
    {f : ℕ × ℕ × ℕ → ℤ} {s₄ : ℕ} {R : ℕ → Finset (ℕ × ℕ × ℕ)}
    (hUB : U' ⊆ B) (hGdvd : ∀ e ∈ G', (e.2 : ℤ) ∣ f e.1)
    (hquad : ∀ u₀ ∈ B, ∀ u₁ ∈ B, ∀ u₂ ∈ B, ∀ u₃ ∈ B, det3 u₀ u₁ u₂ u₃ ≠ 0 →
      (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀ ∧ (p : ℤ) ∣ f u₁ ∧
        (p : ℤ) ∣ f u₂ ∧ (p : ℤ) ∣ f u₃).card ≤ s₄)
    (hR : ∀ p₄ ∈ P₄, (R p₄).card ^ 4 ≤
      (((U'.filter fun u ↦ (u, p₄) ∈ G') ×ˢ
        ((U'.filter fun u ↦ (u, p₄) ∈ G') ×ˢ
          ((U'.filter fun u ↦ (u, p₄) ∈ G') ×ˢ (U'.filter fun u ↦ (u, p₄) ∈ G')))).filter
        fun q ↦ det3 q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0).card) :
    ∑ p₄ ∈ P₄, (R p₄).card ^ 4 ≤ s₄ * U'.card ^ 4 := by
  classical
  set Quads := (U' ×ˢ (U' ×ˢ (U' ×ˢ U'))).filter fun q ↦ det3 q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0
  have hstep1 : ∀ p₄ ∈ P₄,
      (((U'.filter fun u ↦ (u, p₄) ∈ G') ×ˢ
        ((U'.filter fun u ↦ (u, p₄) ∈ G') ×ˢ
          ((U'.filter fun u ↦ (u, p₄) ∈ G') ×ˢ (U'.filter fun u ↦ (u, p₄) ∈ G')))).filter
        fun q ↦ det3 q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0).card =
      (Quads.filter fun q ↦
        (q.1, p₄) ∈ G' ∧ (q.2.1, p₄) ∈ G' ∧ (q.2.2.1, p₄) ∈ G' ∧ (q.2.2.2, p₄) ∈ G').card := by
    intro p₄ _
    congr 1; ext ⟨a, b, c, d⟩
    simp only [Quads, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hga⟩, ⟨hb, hgb⟩, ⟨hc, hgc⟩, ⟨hd, hgd⟩⟩, hdet⟩
      exact ⟨⟨⟨ha, hb, hc, hd⟩, hdet⟩, hga, hgb, hgc, hgd⟩
    · rintro ⟨⟨⟨ha, hb, hc, hd⟩, hdet⟩, hga, hgb, hgc, hgd⟩
      exact ⟨⟨⟨ha, hga⟩, ⟨hb, hgb⟩, ⟨hc, hgc⟩, ⟨hd, hgd⟩⟩, hdet⟩
  calc ∑ p₄ ∈ P₄, (R p₄).card ^ 4
      ≤ ∑ p₄ ∈ P₄, (Quads.filter fun q ↦ (q.1, p₄) ∈ G' ∧ (q.2.1, p₄) ∈ G' ∧
          (q.2.2.1, p₄) ∈ G' ∧ (q.2.2.2, p₄) ∈ G').card :=
            Finset.sum_le_sum fun p₄ hp₄ ↦ (hR p₄ hp₄).trans_eq (hstep1 p₄ hp₄)
    _ = ∑ q ∈ Quads, (P₄.filter fun p₄ ↦ (q.1, p₄) ∈ G' ∧ (q.2.1, p₄) ∈ G' ∧
          (q.2.2.1, p₄) ∈ G' ∧ (q.2.2.2, p₄) ∈ G').card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ _q ∈ Quads, s₄ := Finset.sum_le_sum fun q hq ↦ by
            rcases Finset.mem_filter.mp hq with ⟨hqU, hdet⟩
            rcases Finset.mem_product.mp hqU with ⟨h1, h234⟩
            rcases Finset.mem_product.mp h234 with ⟨h2, h34⟩
            rcases Finset.mem_product.mp h34 with ⟨h3, h4⟩
            have hsub : (P₄.filter fun p₄ ↦ (q.1, p₄) ∈ G' ∧ (q.2.1, p₄) ∈ G' ∧
                (q.2.2.1, p₄) ∈ G' ∧ (q.2.2.2, p₄) ∈ G') ⊆
                P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f q.1 ∧ (p : ℤ) ∣ f q.2.1 ∧
                  (p : ℤ) ∣ f q.2.2.1 ∧ (p : ℤ) ∣ f q.2.2.2 := fun p hp ↦ by
              rcases Finset.mem_filter.mp hp with ⟨hpP, e1, e2, e3, e4⟩
              exact Finset.mem_filter.mpr
                ⟨hpP, hGdvd _ e1, hGdvd _ e2, hGdvd _ e3, hGdvd _ e4⟩
            exact (Finset.card_le_card hsub).trans
              (hquad q.1 (hUB h1) q.2.1 (hUB h2) q.2.2.1 (hUB h3) q.2.2.2 (hUB h4) hdet)
    _ = Quads.card * s₄ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (U' ×ˢ (U' ×ˢ (U' ×ˢ U'))).card * s₄ :=
          Nat.mul_le_mul_right s₄ (Finset.card_le_card (Finset.filter_subset _ _))
    _ = s₄ * U'.card ^ 4 := by simp only [Finset.card_product]; ring

/-! ### 2. 3D Potential-Drop Iteration and Heavy-Triple Averaging -/

/-- **3D Potential-Drop Iteration on `B × P₄`:**
Starting from 4-tuples `(P₁ × P₂ × P₃) × P₄` covered by `B ⊆ ℕ³` under `f`, assuming every
non-coplanar quadruple in `B` is divisible by at most `s₄` primes in `P₄`, after at most `T_max`
steps (`(|B| * D₄) * lam ^ T_max < 1`), the iteration terminates with EITHER:
1. **Heavy Plane (Branch B):** a prime `p₄ ∈ P₄` and primitive plane `Π(n, d)` whose slice
   `{u ∈ B ∩ Π(n, d) | p₄ ∣ f u}` covers a subset `T₄ ⊆ P₁ × (P₂ × P₃)` with
   `P₁.card * P₂.card * P₃.card ≤ 2 * T_max * (Nat.log 2 D₄ + 1) ^ T_max * T₄.card`, OR
2. **Halted 3D Subgraph (Branch A):** `(U', G', T', Δ)` with uniform degree `< 2 * Δ`,
   `(Δ : ℝ) ^ 4 ≤ (s₄ : ℝ) * lam ^ (-4 : ℝ) * (P₄.card : ℝ) ^ 3`, and
   `P₁.card * P₂.card * P₃.card * P₄.card ≤ 2 * (Nat.log 2 D₄ + 1) ^ (T_max + 1) * T'.card`. -/
theorem potential_drop_iteration_3d
    {B : Finset (ℕ × ℕ × ℕ)} {P₁ P₂ P₃ P₄ : Finset ℕ} {f : ℕ × ℕ × ℕ → ℤ}
    {D₄ s₄ T_max : ℕ} {lam : ℝ}
    (hlam₀ : 0 < lam) (hT_pos : 1 ≤ T_max)
    (hP₁_pos : 0 < P₁.card) (hP₂_pos : 0 < P₂.card)
    (hP₃_pos : 0 < P₃.card) (hP₄_pos : 0 < P₄.card)
    (hcap₄ : ∀ u ∈ B, (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₄)
    (hquad : ∀ u₀ ∈ B, ∀ u₁ ∈ B, ∀ u₂ ∈ B, ∀ u₃ ∈ B, det3 u₀ u₁ u₂ u₃ ≠ 0 →
      (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀ ∧ (p : ℤ) ∣ f u₁ ∧
        (p : ℤ) ∣ f u₂ ∧ (p : ℤ) ∣ f u₃).card ≤ s₄)
    (hcov₀ : ∀ q ∈ (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄,
      ∃ u ∈ B, (q.1.1 : ℤ) ∣ f u ∧ (q.1.2.1 : ℤ) ∣ f u ∧
        (q.1.2.2 : ℤ) ∣ f u ∧ (q.2 : ℤ) ∣ f u)
    (hhalt : ((B.card * D₄ : ℕ) : ℝ) * lam ^ T_max < 1) :
    (∃ p₄ ∈ P₄, ∃ (n : ℤ × ℤ × ℤ) (d : ℤ) (T₄ : Finset (ℕ × ℕ × ℕ)),
      IsPrimVec3 n ∧ T₄ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) ∧
      (∀ e ∈ T₄, ∃ u ∈ B.filter fun w ↦ onPlane3 n d w ∧ (p₄ : ℤ) ∣ f w,
        (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u) ∧
      P₁.card * P₂.card * P₃.card ≤ 2 * T_max * (Nat.log 2 D₄ + 1) ^ T_max * T₄.card) ∨
    (∃ (U' : Finset (ℕ × ℕ × ℕ)) (G' : Finset ((ℕ × ℕ × ℕ) × ℕ))
      (T' : Finset ((ℕ × ℕ × ℕ) × ℕ)) (Δ : ℕ),
      U' ⊆ B ∧ G' ⊆ U' ×ˢ P₄ ∧ T' ⊆ (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄ ∧ 1 ≤ Δ ∧
      (∀ u ∈ U', (P₄.filter fun p₄ ↦ (u, p₄) ∈ G').card < 2 * Δ) ∧
      (∀ q ∈ T', ∃ u ∈ U', (q.1.1 : ℤ) ∣ f u ∧ (q.1.2.1 : ℤ) ∣ f u ∧
        (q.1.2.2 : ℤ) ∣ f u ∧ (u, q.2) ∈ G') ∧
      (Δ : ℝ) ^ 4 ≤ (s₄ : ℝ) * lam ^ (-4 : ℝ) * (P₄.card : ℝ) ^ 3 ∧
      P₁.card * P₂.card * P₃.card * P₄.card ≤
        2 * (Nat.log 2 D₄ + 1) ^ (T_max + 1) * T'.card) := by
  classical
  set P₁₂₃ := P₁ ×ˢ (P₂ ×ˢ P₃)
  set K_b := Nat.log 2 D₄ + 1
  have hKb_pos : 1 ≤ K_b := Nat.succ_pos _
  set C_plane : ℕ := (P₁.card * P₂.card * P₃.card) / (2 * T_max * K_b ^ T_max)
  have hC_plane_mul : 2 * (P₄.card * C_plane * T_max * K_b ^ T_max) ≤
      P₁.card * P₂.card * P₃.card * P₄.card := by
    have hdiv := Nat.mul_div_le (P₁.card * P₂.card * P₃.card) (2 * T_max * K_b ^ T_max)
    calc 2 * (P₄.card * C_plane * T_max * K_b ^ T_max)
        = (2 * T_max * K_b ^ T_max * C_plane) * P₄.card := by ring
      _ ≤ (P₁.card * P₂.card * P₃.card) * P₄.card := Nat.mul_le_mul_right _ hdiv
  let HeavyPlane : Prop :=
    ∃ p₄ ∈ P₄, ∃ (n : ℤ × ℤ × ℤ) (d : ℤ) (T₄ : Finset (ℕ × ℕ × ℕ)),
      IsPrimVec3 n ∧ T₄ ⊆ P₁₂₃ ∧
      (∀ e ∈ T₄, ∃ u ∈ B.filter fun w ↦ onPlane3 n d w ∧ (p₄ : ℤ) ∣ f w,
        (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u) ∧
      P₁.card * P₂.card * P₃.card ≤ 2 * T_max * K_b ^ T_max * T₄.card
  let Halted : Prop :=
    ∃ (U' : Finset (ℕ × ℕ × ℕ)) (G' : Finset ((ℕ × ℕ × ℕ) × ℕ))
      (T' : Finset ((ℕ × ℕ × ℕ) × ℕ)) (Δ : ℕ),
      U' ⊆ B ∧ G' ⊆ U' ×ˢ P₄ ∧ T' ⊆ P₁₂₃ ×ˢ P₄ ∧ 1 ≤ Δ ∧
      (∀ u ∈ U', (P₄.filter fun p₄ ↦ (u, p₄) ∈ G').card < 2 * Δ) ∧
      (∀ q ∈ T', ∃ u ∈ U', (q.1.1 : ℤ) ∣ f u ∧ (q.1.2.1 : ℤ) ∣ f u ∧
        (q.1.2.2 : ℤ) ∣ f u ∧ (u, q.2) ∈ G') ∧
      (Δ : ℝ) ^ 4 ≤ (s₄ : ℝ) * lam ^ (-4 : ℝ) * (P₄.card : ℝ) ^ 3 ∧
      P₁.card * P₂.card * P₃.card * P₄.card ≤ 2 * K_b ^ (T_max + 1) * T'.card
  let State : ℕ → Prop := fun t ↦
    ∃ (U : Finset (ℕ × ℕ × ℕ)) (G : Finset ((ℕ × ℕ × ℕ) × ℕ)) (T : Finset ((ℕ × ℕ × ℕ) × ℕ)),
      U ⊆ B ∧ G ⊆ U ×ˢ P₄ ∧ (∀ e ∈ G, (e.2 : ℤ) ∣ f e.1) ∧ T ⊆ P₁₂₃ ×ˢ P₄ ∧
      (∀ q ∈ T, ∃ u ∈ U, (q.1.1 : ℤ) ∣ f u ∧ (q.1.2.1 : ℤ) ∣ f u ∧
        (q.1.2.2 : ℤ) ∣ f u ∧ (u, q.2) ∈ G) ∧
      (G.card : ℝ) ≤ ((B.card * D₄ : ℕ) : ℝ) * lam ^ t ∧
      P₁.card * P₂.card * P₃.card * P₄.card ≤ K_b ^ t * T.card + P₄.card * C_plane * t * K_b ^ t
  have hState0 : State 0 := by
    refine ⟨B, (B ×ˢ P₄).filter fun e ↦ (e.2 : ℤ) ∣ f e.1, P₁₂₃ ×ˢ P₄,
      Finset.Subset.refl _, Finset.filter_subset _ _, fun e he ↦ (Finset.mem_filter.mp he).2,
      Finset.Subset.refl _, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨u, huB, h1, h2, h3, h4⟩ := hcov₀ q hq
      exact ⟨u, huB, h1, h2, h3,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huB, (Finset.mem_product.mp hq).2⟩, h4⟩⟩
    · rw [pow_zero, mul_one]
      have hG0 : ((B ×ˢ P₄).filter fun e ↦ (e.2 : ℤ) ∣ f e.1).card ≤ B.card * D₄ := by
        rw [Finset.card_filter, Finset.sum_product]
        calc ∑ u ∈ B, ∑ p ∈ P₄, (if (p : ℤ) ∣ f u then 1 else 0)
            = ∑ u ∈ B, (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
          _ ≤ ∑ _u ∈ B, D₄ := Finset.sum_le_sum hcap₄
          _ = B.card * D₄ := by rw [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hG0
    · simp only [P₁₂₃, pow_zero, one_mul, mul_zero, zero_mul, add_zero, Finset.card_product]
      linarith [mul_assoc P₁.card P₂.card P₃.card]
  have hStep : ∀ t < T_max, State t → (HeavyPlane ∨ Halted) ∨ State (t + 1) := by
    intro t ht ⟨U, G, T, hUB, hGsub, hGdvd, hTsub, hTwit, hGpot, hTlb⟩
    have hloss_lt : P₄.card * C_plane * t * K_b ^ t < P₁.card * P₂.card * P₃.card * P₄.card := by
      have hmono : P₄.card * C_plane * t * K_b ^ t ≤ P₄.card * C_plane * T_max * K_b ^ T_max :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (Nat.pow_le_pow_right hKb_pos ht.le)
      have hprod_pos : 0 < P₁.card * P₂.card * P₃.card * P₄.card :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP₁_pos hP₂_pos) hP₃_pos) hP₄_pos
      omega
    have hT_pos : 0 < T.card := Nat.pos_of_mul_pos_left (by omega : 0 < K_b ^ t * T.card)
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hT_pos
    obtain ⟨u₀, _, _, _, _, _⟩ := hTwit q₀ hq₀
    let wit : (ℕ × ℕ × ℕ) × ℕ → ℕ × ℕ × ℕ := fun q ↦
      if hq : q ∈ T then Classical.choose (hTwit q hq) else u₀
    have hwit : ∀ q ∈ T, wit q ∈ U ∧ (q.1.1 : ℤ) ∣ f (wit q) ∧ (q.1.2.1 : ℤ) ∣ f (wit q) ∧
        (q.1.2.2 : ℤ) ∣ f (wit q) ∧ (wit q, q.2) ∈ G := fun q hq ↦ by
      dsimp only [wit]; split_ifs; exact Classical.choose_spec (hTwit q hq)
    let degG : ℕ × ℕ × ℕ → ℕ := fun u ↦ (P₄.filter fun p₄ ↦ (u, p₄) ∈ G).card
    have hdeg_le : ∀ u ∈ U, degG u ≤ D₄ := fun u hu ↦
      (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, hGdvd _ (Finset.mem_filter.mp hp).2⟩).trans (hcap₄ u (hUB hu))
    let buck : ℕ → Finset ((ℕ × ℕ × ℕ) × ℕ) := fun k ↦
      T.filter fun q ↦ 2 ^ k ≤ degG (wit q) ∧ degG (wit q) < 2 ^ (k + 1)
    have hT_cov : T ⊆ (Finset.range K_b).biUnion buck := fun q hq ↦ by
      have hwq := hwit q hq
      have hp4 : q.2 ∈ P₄ := (Finset.mem_product.mp (hGsub hwq.2.2.2.2)).2
      have hd_pos : 0 < degG (wit q) :=
        Finset.card_pos.mpr ⟨q.2, Finset.mem_filter.mpr ⟨hp4, hwq.2.2.2.2⟩⟩
      set k := Nat.log 2 (degG (wit q))
      exact Finset.mem_biUnion.mpr ⟨k,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hdeg_le (wit q) hwq.1))),
        Finset.mem_filter.mpr ⟨hq, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (degG (wit q))⟩⟩
    obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image (Finset.range K_b)
      (fun j ↦ (buck j).card) ⟨0, Finset.mem_range.mpr (by omega)⟩
    set Δ := 2 ^ k; set U' := U.filter fun u ↦ Δ ≤ degG u ∧ degG u < 2 * Δ; set T' := buck k
    have hT'_ge : T.card ≤ K_b * T'.card := by
      calc T.card ≤ ((Finset.range K_b).biUnion buck).card := Finset.card_le_card hT_cov
        _ ≤ ∑ j ∈ Finset.range K_b, (buck j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range K_b, T'.card := Finset.sum_le_sum fun j hj ↦ hk_max j hj
        _ = K_b * T'.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hT'_wit : ∀ q ∈ T', wit q ∈ U' := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqT, hlo, hhi⟩
      rw [pow_succ'] at hhi
      exact Finset.mem_filter.mpr ⟨(hwit q hqT).1, hlo, hhi⟩
    have hU'_pos : 0 < U'.card := by
      have hT'_pos : 0 < T'.card := by
        by_contra h0; have : T'.card = 0 := by omega
        rw [this, mul_zero] at hT'_ge; omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hT'_pos
      exact Finset.card_pos.mpr ⟨wit q, hT'_wit q hq⟩
    set G' := G.filter fun e ↦ e.1 ∈ U'
    have hG'_sub : G' ⊆ U' ×ˢ P₄ := fun e he ↦
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2,
        (Finset.mem_product.mp (hGsub (Finset.mem_filter.mp he).1)).2⟩
    have hG'_dvd : ∀ e ∈ G', (e.2 : ℤ) ∣ f e.1 := fun e he ↦ hGdvd e (Finset.mem_filter.mp he).1
    have hdeg_eq : ∀ u ∈ U', (P₄.filter fun p₄ ↦ (u, p₄) ∈ G').card = degG u := fun u hu ↦ by
      congr 1; ext p₄; simp only [G', Finset.mem_filter, hu, and_true]
    have hG'_card_ge : Δ * U'.card ≤ G'.card := by
      have hG'_eq : G'.card = ∑ u ∈ U', (P₄.filter fun p₄ ↦ (u, p₄) ∈ G').card := by
        have hsub' : G' = (U' ×ˢ P₄).filter fun e ↦ e ∈ G' := by
          ext e; simp only [Finset.mem_filter, iff_and_self]; exact fun h ↦ hG'_sub h
        conv_lhs => rw [hsub', Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      rw [hG'_eq]
      calc Δ * U'.card = ∑ _u ∈ U', Δ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ U', (P₄.filter fun p₄ ↦ (u, p₄) ∈ G').card := Finset.sum_le_sum fun u hu ↦ by
              rw [hdeg_eq u hu]; exact (Finset.mem_filter.mp hu).2.1
    let N : ℕ → Finset (ℕ × ℕ × ℕ) := fun p₄ ↦ U'.filter fun u ↦ (u, p₄) ∈ G'
    let pl : ℕ → (ℤ × ℤ × ℤ) × ℤ := fun p₄ ↦
      (Classical.choose (ordered_noncoplanar_quads_ge_pow4 (N p₄)),
        Classical.choose (Classical.choose_spec (ordered_noncoplanar_quads_ge_pow4 (N p₄))))
    have hpl_spec : ∀ p₄, IsPrimVec3 (pl p₄).1 ∧
        (N p₄ \ (N p₄).filter (onPlane3 (pl p₄).1 (pl p₄).2)).card ^ 4 ≤
          ((N p₄ ×ˢ (N p₄ ×ˢ (N p₄ ×ˢ N p₄))).filter
            fun q ↦ det3 q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0).card := fun p₄ ↦
      Classical.choose_spec (Classical.choose_spec (ordered_noncoplanar_quads_ge_pow4 (N p₄)))
    let R : ℕ → Finset (ℕ × ℕ × ℕ) := fun p₄ ↦ N p₄ \ (N p₄).filter (onPlane3 (pl p₄).1 (pl p₄).2)
    by_cases hbranch : lam * (G'.card : ℝ) ≤ ∑ p₄ ∈ P₄, ((R p₄).card : ℝ)
    · left; right
      refine ⟨U', G', T', Δ, (Finset.filter_subset _ U).trans hUB, hG'_sub,
        (Finset.filter_subset _ T).trans hTsub, Nat.one_le_pow k 2 (by decide),
        fun u hu ↦ (hdeg_eq u hu).symm ▸ (Finset.mem_filter.mp hu).2.2,
        fun q hq ↦ ⟨wit q, hT'_wit q hq, (hwit q (Finset.mem_filter.mp hq).1).2.1,
          (hwit q (Finset.mem_filter.mp hq).1).2.2.1,
          (hwit q (Finset.mem_filter.mp hq).1).2.2.2.1,
          Finset.mem_filter.mpr ⟨(hwit q (Finset.mem_filter.mp hq).1).2.2.2.2, hT'_wit q hq⟩⟩,
        ?_, ?_⟩
      · have hsum_pow4_nat : ∑ p₄ ∈ P₄, (R p₄).card ^ 4 ≤ s₄ * U'.card ^ 4 :=
          sum_pow4_noncoplanar_le ((Finset.filter_subset _ U).trans hUB) hG'_dvd hquad
            fun p₄ _ ↦ (hpl_spec p₄).2
        have hsum_pow4 : ∑ p₄ ∈ P₄, ((R p₄).card : ℝ) ^ 4 ≤ (s₄ : ℝ) * (U'.card : ℝ) ^ 4 := by
          exact_mod_cast hsum_pow4_nat
        have hG'_real : (Δ : ℝ) * (U'.card : ℝ) ≤ (G'.card : ℝ) := by exact_mod_cast hG'_card_ge
        have hlam_le : lam * (Δ : ℝ) * (U'.card : ℝ) ≤ ∑ p₄ ∈ P₄, ((R p₄).card : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hG'_real hlam₀.le
          rw [← mul_assoc] at h1
          exact h1.trans hbranch
        exact quartic_delta_bound hlam₀ (Nat.cast_nonneg _) (by exact_mod_cast hU'_pos)
          (Nat.cast_nonneg _) hlam_le
          (pow4_sum_le_cube_card_mul_sum_pow4 P₄ fun p₄ ↦ ((R p₄).card : ℝ)) hsum_pow4
      · have hp1 : K_b ^ (t + 1) ≤ K_b ^ (T_max + 1) := Nat.pow_le_pow_right hKb_pos (by omega)
        have hp2 : P₄.card * C_plane * t * K_b ^ t ≤ P₄.card * C_plane * T_max * K_b ^ T_max :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (Nat.pow_le_pow_right hKb_pos ht.le)
        have hstep1 : P₁.card * P₂.card * P₃.card * P₄.card ≤
            K_b ^ (T_max + 1) * T'.card + P₄.card * C_plane * T_max * K_b ^ T_max := by
          calc P₁.card * P₂.card * P₃.card * P₄.card
              ≤ K_b ^ t * T.card + P₄.card * C_plane * t * K_b ^ t := hTlb
            _ ≤ K_b ^ t * (K_b * T'.card) + P₄.card * C_plane * T_max * K_b ^ T_max :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hT'_ge) hp2
            _ = K_b ^ (t + 1) * T'.card + P₄.card * C_plane * T_max * K_b ^ T_max := by
                rw [pow_succ]; ring
            _ ≤ K_b ^ (T_max + 1) * T'.card + P₄.card * C_plane * T_max * K_b ^ T_max :=
                Nat.add_le_add_right (Nat.mul_le_mul_right _ hp1) _
        linarith only [hstep1, hC_plane_mul,
          show 2 * K_b ^ (T_max + 1) * T'.card = 2 * (K_b ^ (T_max + 1) * T'.card) by ring]
    · let CovP : ℕ → Finset (ℕ × ℕ × ℕ) := fun p₄ ↦
        P₁₂₃.filter fun e ↦
          ∃ u ∈ B.filter fun w ↦ onPlane3 (pl p₄).1 (pl p₄).2 w ∧ (p₄ : ℤ) ∣ f w,
            (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u
      by_cases hheavy : ∃ p₄ ∈ P₄, C_plane < (CovP p₄).card
      · left; left
        obtain ⟨p₄, hp₄, hgt⟩ := hheavy
        refine ⟨p₄, hp₄, (pl p₄).1, (pl p₄).2, CovP p₄, (hpl_spec p₄).1,
          Finset.filter_subset _ _, fun e he ↦ (Finset.mem_filter.mp he).2, ?_⟩
        have hdm := Nat.div_add_mod (P₁.card * P₂.card * P₃.card) (2 * T_max * K_b ^ T_max)
        have hpos_d : 0 < 2 * T_max * K_b ^ T_max :=
          Nat.mul_pos (Nat.mul_pos (by decide) (by omega : 0 < T_max)) (Nat.pow_pos hKb_pos)
        have hml := Nat.mod_lt (P₁.card * P₂.card * P₃.card) hpos_d
        have hge : C_plane + 1 ≤ (CovP p₄).card := hgt
        have hmul := Nat.mul_le_mul_left (2 * T_max * K_b ^ T_max) hge
        change 2 * T_max * K_b ^ T_max * C_plane + _ = _ at hdm
        linarith only [hdm, hml, hmul,
          show 2 * T_max * K_b ^ T_max * (C_plane + 1) =
            2 * T_max * K_b ^ T_max * C_plane + 2 * T_max * K_b ^ T_max by ring]
      · push Not at hheavy
        right
        set G_next := G'.filter fun e ↦ e.1 ∈ R e.2
        set T_next := T'.filter fun q ↦ wit q ∈ R q.2
        refine ⟨U', G_next, T_next, (Finset.filter_subset _ U).trans hUB,
          (Finset.filter_subset _ G').trans hG'_sub,
          fun e he ↦ hGdvd e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
          (Finset.filter_subset _ T').trans ((Finset.filter_subset _ T).trans hTsub),
          fun q hq ↦ ?_, ?_, ?_⟩
        · have hqT' := (Finset.mem_filter.mp hq).1
          have hqT := (Finset.mem_filter.mp hqT').1
          have hw := hwit q hqT
          exact ⟨wit q, hT'_wit q hqT', hw.2.1, hw.2.2.1, hw.2.2.2.1,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw.2.2.2.2, hT'_wit q hqT'⟩,
              (Finset.mem_filter.mp hq).2⟩⟩
        · have hGn_eq : G_next.card = ∑ p₄ ∈ P₄, (R p₄).card := by
            have hsub' : G_next = P₄.biUnion fun p₄ ↦ (R p₄).image fun u ↦ (u, p₄) := by
              ext ⟨u, p₄⟩
              simp only [G_next, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
              constructor
              · intro ⟨heG', huR⟩
                exact ⟨p₄, (Finset.mem_product.mp (hG'_sub heG')).2, u, huR, rfl⟩
              · rintro ⟨p₄', _, u', huR, heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp huR).1).2, huR⟩
            rw [hsub', Finset.card_biUnion]
            · exact Finset.sum_congr rfl fun _ _ ↦
                Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h
            · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro e h1 h2
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
              exact hne (congrArg Prod.snd h).symm
          have hGn_lt : (G_next.card : ℝ) < lam * (G'.card : ℝ) := by
            rw [hGn_eq]; push_cast; exact lt_of_not_ge hbranch
          have hG'_le : (G'.card : ℝ) ≤ (G.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ G)
          calc (G_next.card : ℝ) ≤ lam * (G'.card : ℝ) := hGn_lt.le
            _ ≤ lam * (G.card : ℝ) := mul_le_mul_of_nonneg_left hG'_le hlam₀.le
            _ ≤ lam * (((B.card * D₄ : ℕ) : ℝ) * lam ^ t) :=
                mul_le_mul_of_nonneg_left hGpot hlam₀.le
            _ = ((B.card * D₄ : ℕ) : ℝ) * lam ^ (t + 1) := by rw [pow_succ]; ring
        · set T_lost := T' \ T_next
          have hlost_le : T_lost.card ≤ P₄.card * C_plane := by
            have hsub' : T_lost ⊆ P₄.biUnion fun p₄ ↦ (CovP p₄).image fun e ↦ (e, p₄) := by
              intro q hq
              rcases Finset.mem_sdiff.mp hq with ⟨hqT', hnot⟩
              have hqT := (Finset.mem_filter.mp hqT').1
              rcases Finset.mem_product.mp (hTsub hqT) with ⟨heP, hp4⟩
              have hw := hwit q hqT
              have huU' : wit q ∈ U' := hT'_wit q hqT'
              have huN : wit q ∈ N q.2 := Finset.mem_filter.mpr
                ⟨huU', Finset.mem_filter.mpr ⟨hw.2.2.2.2, huU'⟩⟩
              have huOn : onPlane3 (pl q.2).1 (pl q.2).2 (wit q) := by
                by_contra hno
                exact hnot (Finset.mem_filter.mpr ⟨hqT',
                  Finset.mem_sdiff.mpr ⟨huN, fun h ↦ hno (Finset.mem_filter.mp h).2⟩⟩)
              exact Finset.mem_biUnion.mpr ⟨q.2, hp4, Finset.mem_image.mpr ⟨q.1,
                Finset.mem_filter.mpr ⟨heP, wit q, Finset.mem_filter.mpr
                  ⟨hUB hw.1, huOn, hGdvd _ hw.2.2.2.2⟩, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩, rfl⟩⟩
            calc T_lost.card
                ≤ (P₄.biUnion fun p₄ ↦ (CovP p₄).image fun e ↦ (e, p₄)).card :=
                    Finset.card_le_card hsub'
              _ ≤ ∑ p₄ ∈ P₄, ((CovP p₄).image fun e ↦ (e, p₄)).card := Finset.card_biUnion_le
              _ ≤ ∑ _p₄ ∈ P₄, C_plane := Finset.sum_le_sum fun p₄ hp₄ ↦
                    Finset.card_image_le.trans (hheavy p₄ hp₄)
              _ = P₄.card * C_plane := by rw [Finset.sum_const, smul_eq_mul]
          have hT'_split : T'.card ≤ T_next.card + P₄.card * C_plane := by
            have hcard_eq : (T' \ T_next).card + T_next.card = T'.card :=
              Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T')
            change T_lost.card + T_next.card = T'.card at hcard_eq; omega
          have hK_mono : K_b ^ t ≤ K_b ^ (t + 1) := Nat.pow_le_pow_right hKb_pos (Nat.le_succ t)
          calc P₁.card * P₂.card * P₃.card * P₄.card
              ≤ K_b ^ t * T.card + P₄.card * C_plane * t * K_b ^ t := hTlb
            _ ≤ K_b ^ t * (K_b * T'.card) + P₄.card * C_plane * t * K_b ^ (t + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hT'_ge) (Nat.mul_le_mul_left _ hK_mono)
            _ = K_b ^ (t + 1) * T'.card + P₄.card * C_plane * t * K_b ^ (t + 1) := by
                rw [pow_succ]; ring
            _ ≤ K_b ^ (t + 1) * (T_next.card + P₄.card * C_plane) +
                  P₄.card * C_plane * t * K_b ^ (t + 1) :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hT'_split) _
            _ = K_b ^ (t + 1) * T_next.card +
                  P₄.card * C_plane * (t + 1) * K_b ^ (t + 1) := by ring
  have hInd : ∀ t ≤ T_max, (HeavyPlane ∨ Halted) ∨ State t := by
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
    have hprod_pos : 0 < P₁.card * P₂.card * P₃.card * P₄.card :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP₁_pos hP₂_pos) hP₃_pos) hP₄_pos
    have hT_pos : 0 < T.card := Nat.pos_of_mul_pos_left (by omega : 0 < K_b ^ T_max * T.card)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hT_pos
    obtain ⟨u, _, _, _, _, huG⟩ := hTwit q hq
    have hG_ge1 : (1 : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨(u, q.2), huG⟩
    linarith

/-- Heavy-triple averaging from Outcome A of `potential_drop_iteration_3d`: extracts
`M ⊆ P₁ ×ˢ (P₂ ×ˢ P₃)` with `T'.card ≤ 2 * P₄.card * M.card` and large solution multiplicity
for every `e ∈ M`. -/
theorem heavy_triples_extract_3d {α : Type*} [DecidableEq α]
    {P₁ P₂ P₃ P₄ : Finset ℕ} {U : Finset α} {G : Finset (α × ℕ)}
    {T : Finset ((ℕ × ℕ × ℕ) × ℕ)} {f : α → ℤ} {Δ : ℕ}
    (hTsub : T ⊆ (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄)
    (hdeg : ∀ u ∈ U, (P₄.filter fun p₄ ↦ (u, p₄) ∈ G).card < 2 * Δ)
    (hwit : ∀ q ∈ T, ∃ u ∈ U, (q.1.1 : ℤ) ∣ f u ∧ (q.1.2.1 : ℤ) ∣ f u ∧
      (q.1.2.2 : ℤ) ∣ f u ∧ (u, q.2) ∈ G) :
    let P₁₂₃ := P₁ ×ˢ (P₂ ×ˢ P₃)
    let m : ℕ × ℕ × ℕ → ℕ := fun e ↦ (P₄.filter fun p₄ ↦ (e, p₄) ∈ T).card
    let M := P₁₂₃.filter fun e ↦ T.card ≤ 2 * P₁₂₃.card * m e
    T.card ≤ 2 * P₄.card * M.card ∧
      ∀ e ∈ M, T.card ≤ 4 * (P₁.card * P₂.card * P₃.card) * Δ *
        (U.filter fun u ↦ (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u).card := by
  classical
  dsimp only
  set P₁₂₃ := P₁ ×ˢ (P₂ ×ˢ P₃)
  have hP₁₂₃_card : P₁₂₃.card = P₁.card * P₂.card * P₃.card := by
    simp only [P₁₂₃, Finset.card_product]; ring
  let m : ℕ × ℕ × ℕ → ℕ := fun e ↦ (P₄.filter fun p₄ ↦ (e, p₄) ∈ T).card
  set M := P₁₂₃.filter fun e ↦ T.card ≤ 2 * P₁₂₃.card * m e
  have hT_eq : T.card = ∑ e ∈ P₁₂₃, m e := by
    have hsub : T = P₁₂₃.biUnion fun e ↦
        (P₄.filter fun p₄ ↦ (e, p₄) ∈ T).image fun p₄ ↦ (e, p₄) := by
      ext ⟨e, p₄⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro h
        rcases Finset.mem_product.mp (hTsub h) with ⟨he, hp⟩
        exact ⟨e, he, p₄, ⟨hp, h⟩, rfl⟩
      · rintro ⟨e', _, p', ⟨_, h⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h
    rw [hsub, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h
    · intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  have hlow : 2 * P₁₂₃.card * ∑ e ∈ P₁₂₃ \ M, m e ≤ P₁₂₃.card * T.card := by
    rw [Finset.mul_sum]
    calc ∑ e ∈ P₁₂₃ \ M, 2 * P₁₂₃.card * m e
        ≤ ∑ _e ∈ P₁₂₃ \ M, T.card := Finset.sum_le_sum fun e he ↦ by
            have hnot : ¬ T.card ≤ 2 * P₁₂₃.card * m e := fun h ↦
              (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, h⟩)
            omega
      _ = (P₁₂₃ \ M).card * T.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ P₁₂₃.card * T.card := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
  have hsplit : ∑ e ∈ M, m e + ∑ e ∈ P₁₂₃ \ M, m e = T.card := by
    rw [hT_eq, add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
  have hM_sum : T.card ≤ 2 * ∑ e ∈ M, m e := by
    by_cases hP0 : P₁₂₃.card = 0
    · have hE : P₁₂₃ = ∅ := Finset.card_eq_zero.mp hP0
      have : T.card = 0 := by rw [hT_eq, hE, Finset.sum_empty]
      omega
    · have hlow' : 2 * ∑ e ∈ P₁₂₃ \ M, m e ≤ T.card :=
        Nat.le_of_mul_le_mul_left (by linarith :
          P₁₂₃.card * (2 * ∑ e ∈ P₁₂₃ \ M, m e) ≤ P₁₂₃.card * T.card) (by omega)
      omega
  have hM_card : T.card ≤ 2 * P₄.card * M.card := by
    have hle : ∑ e ∈ M, m e ≤ M.card * P₄.card :=
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    nlinarith
  refine ⟨hM_card, fun e he ↦ ?_⟩
  set Se := U.filter fun u ↦ (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u
  have hm_le : m e ≤ 2 * Δ * Se.card := by
    have hsub : P₄.filter (fun p₄ ↦ (e, p₄) ∈ T) ⊆
        Se.biUnion fun u ↦ P₄.filter fun p₄ ↦ (u, p₄) ∈ G := fun p₄ hp₄ ↦ by
      rcases Finset.mem_filter.mp hp₄ with ⟨hp4P, hqT⟩
      obtain ⟨u, huU, h1, h2, h3, huG⟩ := hwit (e, p₄) hqT
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, h1, h2, h3⟩,
        Finset.mem_filter.mpr ⟨hp4P, huG⟩⟩
    calc m e ≤ (Se.biUnion fun u ↦ P₄.filter fun p₄ ↦ (u, p₄) ∈ G).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Se, (P₄.filter fun p₄ ↦ (u, p₄) ∈ G).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Se, (2 * Δ) := Finset.sum_le_sum fun u hu ↦
            (hdeg u (Finset.mem_filter.mp hu).1).le
      _ = 2 * Δ * Se.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hM_mem := (Finset.mem_filter.mp he).2
  calc T.card ≤ 2 * P₁₂₃.card * m e := hM_mem
    _ ≤ 2 * P₁₂₃.card * (2 * Δ * Se.card) := Nat.mul_le_mul_left _ hm_le
    _ = 4 * (P₁.card * P₂.card * P₃.card) * Δ * Se.card := by rw [hP₁₂₃_card]; ring

/-! ### 3. Subset-Initialized Sliced Potential-Drop Iteration -/

private theorem cube_sum_le_sq_card_mul_sum_cube'' {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, g i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, g i ^ 3 := by
  set S₁ := ∑ i ∈ s, g i; set S₂ := ∑ i ∈ s, g i ^ 2; set S₃ := ∑ i ∈ s, g i ^ 3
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

/-- Subset-initialized sliced potential-drop iteration: identical to
`sliced_potential_drop_iteration` except that the initial surviving triple set is an arbitrary
subset `T₀ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃)` covered by `Z ×ˢ B₂` (reused for both Branch B2 at `|Z| = 1` and
Branch B4 on the shrunken 3D box `Z_sh ×ˢ B₂^{sh}`). -/
theorem sliced_potential_drop_iteration_subset {ι : Type*} [DecidableEq ι]
    {Z : Finset ι} {B₂ : Finset (ℕ × ℕ)} {P₁ P₂ P₃ : Finset ℕ} {T₀ : Finset (ℕ × ℕ × ℕ)}
    {f : ι × (ℕ × ℕ) → ℤ} {D₃ s₃ C_line T_max : ℕ} {lam : ℝ}
    (hlam₀ : 0 < lam) (hT₀_sub : T₀ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃))
    (hcap₃ : ∀ z ∈ Z, ∀ u ∈ B₂, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u)).card ≤ D₃)
    (htriple : ∀ z ∈ Z, ∀ u ∈ B₂, ∀ v ∈ B₂, ∀ w ∈ B₂, det2 u v w ≠ 0 →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u) ∧ (p : ℤ) ∣ f (z, v) ∧
        (p : ℤ) ∣ f (z, w)).card ≤ s₃)
    (hline : ∀ z ∈ Z, ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B₂.filter (onLine ℓ), (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)).card ≤ C_line)
    (hcov₀ : ∀ t ∈ T₀,
      ∃ zu ∈ Z ×ˢ B₂, (t.1 : ℤ) ∣ f zu ∧ (t.2.1 : ℤ) ∣ f zu ∧ (t.2.2 : ℤ) ∣ f zu)
    (hhalt : (((Z ×ˢ B₂).card * D₃ : ℕ) : ℝ) * lam ^ T_max < 1)
    (hsurv : Z.card * P₃.card * C_line * T_max * (Nat.log 2 D₃ + 1) ^ T_max < T₀.card) :
    ∃ (U' : Finset (ι × (ℕ × ℕ))) (G' : Finset ((ι × (ℕ × ℕ)) × ℕ))
      (T' : Finset (ℕ × ℕ × ℕ)) (Δ : ℕ),
      U' ⊆ Z ×ˢ B₂ ∧ G' ⊆ U' ×ˢ P₃ ∧ T' ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) ∧ 1 ≤ Δ ∧
      (∀ zu ∈ U', (P₃.filter fun p₃ ↦ (zu, p₃) ∈ G').card < 2 * Δ) ∧
      (∀ x ∈ T', ∃ zu ∈ U', (x.1 : ℤ) ∣ f zu ∧ (x.2.1 : ℤ) ∣ f zu ∧ (zu, x.2.2) ∈ G') ∧
      (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * lam ^ (-3 : ℝ) * (P₃.card : ℝ) ^ 2 ∧
      T₀.card ≤ (Nat.log 2 D₃ + 1) ^ (T_max + 1) * T'.card +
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
      T₀.card ≤ K_b ^ (T_max + 1) * T'.card + Z.card * P₃.card * C_line * T_max * K_b ^ T_max
  let State : ℕ → Prop := fun t ↦
    ∃ (U : Finset (ι × (ℕ × ℕ))) (G : Finset ((ι × (ℕ × ℕ)) × ℕ)) (T : Finset (ℕ × ℕ × ℕ)),
      U ⊆ B ∧ G ⊆ U ×ˢ P₃ ∧ (∀ e ∈ G, (e.2 : ℤ) ∣ f e.1) ∧ T ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) ∧
      (∀ x ∈ T, ∃ zu ∈ U, (x.1 : ℤ) ∣ f zu ∧ (x.2.1 : ℤ) ∣ f zu ∧ (zu, x.2.2) ∈ G) ∧
      (G.card : ℝ) ≤ ((B.card * D₃ : ℕ) : ℝ) * lam ^ t ∧
      T₀.card ≤ K_b ^ t * T.card + Z.card * P₃.card * C_line * t * K_b ^ t
  have hState0 : State 0 := by
    refine ⟨B, (B ×ˢ P₃).filter fun e ↦ (e.2 : ℤ) ∣ f e.1, T₀,
      Finset.Subset.refl _, Finset.filter_subset _ _, fun e he ↦ (Finset.mem_filter.mp he).2,
      hT₀_sub, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨zu, hzuB, h1, h2, h3⟩ := hcov₀ x hx
      have hp3 : x.2.2 ∈ P₃ := (Finset.mem_product.mp (Finset.mem_product.mp (hT₀_sub hx)).2).2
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
    · simp only [pow_zero, one_mul, mul_zero, zero_mul, add_zero, le_refl]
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
      · exact (Finset.sum_congr rfl fun _ _ ↦
          Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h).symm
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
                    cube_sum_le_sq_card_mul_sum_cube'' P₃ (fun p₃ ↦ ((R z p₃).card : ℝ))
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
          have h1 := mul_le_mul_of_nonneg_left hG'_real hlam₀.le
          rw [← mul_assoc] at h1
          exact (h1.trans hbranch).trans htot_le
        have hlamΔ_le : lam * (Δ : ℝ) ≤ C_h :=
          le_of_mul_le_mul_right hΔU_le (by exact_mod_cast hU'_pos)
        have hlam3 : lam ^ 3 * (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * (P₃.card : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hlamΔ_le 3
          rw [mul_pow, hCh_cube] at h1; exact h1
        have hneg3 : lam ^ (-3 : ℝ) = (lam ^ 3)⁻¹ := by
          rw [Real.rpow_neg hlam₀.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hneg3, show (s₃ : ℝ) * (lam ^ 3)⁻¹ * (P₃.card : ℝ) ^ 2 =
          ((s₃ : ℝ) * (P₃.card : ℝ) ^ 2) / lam ^ 3 by ring]
        exact (le_div_iff₀ (pow_pos hlam₀ 3)).mpr (by rw [mul_comm]; exact hlam3)
      · have hp1 : K_b ^ (t + 1) ≤ K_b ^ (T_max + 1) := Nat.pow_le_pow_right hKb_pos (by omega)
        have hp2 : Z.card * P₃.card * C_line * t * K_b ^ t ≤
            Z.card * P₃.card * C_line * T_max * K_b ^ T_max :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (Nat.pow_le_pow_right hKb_pos ht.le)
        calc T₀.card ≤ K_b ^ t * T.card + Z.card * P₃.card * C_line * t * K_b ^ t := hTlb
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
            · exact Finset.sum_congr rfl fun _ _ ↦
                Finset.card_image_of_injective _ fun _ _ h ↦ congrArg (Prod.snd ∘ Prod.fst) h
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
          rw [hGn_eq]; push_cast; exact lt_of_not_ge hbranch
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
            _ = Z.card * P₃.card * C_line := by simp only [Finset.sum_const, smul_eq_mul]; ring
        have hT'_split : T'.card ≤ T_next.card + Z.card * P₃.card * C_line := by
          have hcard_eq : (T' \ T_next).card + T_next.card = T'.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T')
          change T_lost.card + T_next.card = T'.card at hcard_eq; omega
        have hK_mono : K_b ^ t ≤ K_b ^ (t + 1) := Nat.pow_le_pow_right hKb_pos (Nat.le_succ t)
        calc T₀.card ≤ K_b ^ t * T.card + Z.card * P₃.card * C_line * t * K_b ^ t := hTlb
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

end Papers.rank2_umans_wang_refutation

end
