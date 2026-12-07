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
public import Mathlib.Data.Nat.Prime.Basic

import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedPotential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sliced 2D Potential-Drop Engines (4-Band & Subset-Initialized) and 3-Prime Line Capacity

This internal helper module provides the zero-loss sliced 2D potential-drop engines and the
3-prime 1D line capacity reduction used in the unconditional `τ < (2/3) * α - O(α^2)` rank-3
and unbounded-rank (`r ≥ 4`) super-Chebyshev refutations:

* `Papers.rank2_umans_wang_refutation.line_triple_capacity_bound`: reduces the number of prime
  triples `(p₁, p₂, p₃) ∈ P₁ × P₂ × P₃` hitting a primitive line `ℓ` in `[0, L₁) × [0, L₂)` when
  `max L₁ L₂ < p₂_min` to `D₁ * D₂ * D₃ + |P₁| * D₂ * |P₃| + D₃ * C_line^(2)(P₁, P₂)`.
* `Papers.rank2_umans_wang_refutation.sliced_potential_drop_iteration_fourBand`: zero-loss sliced
  2D potential-drop iteration on `(Z ×ˢ B₂) × P₄` covering `(P₁ × P₂ × P₃) × P₄`, achieving
  `(Δ : ℝ) ^ 3 ≤ s₄ * lam ^ (-3) * |P₄| ^ 2` (`v₄ = θ₄ / 3`) with zero Branch B (`C_plane`).
* `Papers.rank2_umans_wang_refutation.heavy_triples_extract_3d`: extracts a dense set of heavy
  prime triples `M ⊆ P₁ × (P₂ × P₃)` from a halted 4-band subgraph.
* `Papers.rank2_umans_wang_refutation.sliced_potential_drop_iteration_subset`: subset-initialized
  sliced potential-drop iteration for an arbitrary dense initial subset `T₀ ⊆ P₁ × (P₂ × P₃)`
  (used inside `M₁_3D` on the shrunken 3D box).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 1. Cube-Power Holder Helper -/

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

/-! ### 2. Three-Prime 1D Line Capacity Reduction (`max L₁ L₂ < p₂_min`) -/

/-- **Two-Line `C_line^(3)` Reduction:** On any primitive line `ℓ` in `B = [0, L₁) × [0, L₂)`
where `max L₁ L₂ < p₂_min` (so every prime `p₂ ∈ P₂` not dividing the line step `d` has at most
ONE divisibility point on `B ∩ ℓ`), the number of prime triples `(p₁, p₂, p₃) ∈ P₁ × (P₂ × P₃)`
simultaneously dividing `f(u)` at some `u ∈ B ∩ ℓ` is at most
`D₁ * D₂ * D₃ + |P₁| * D₂ * |P₃| + D₃ * C_line^(2)(P₁, P₂)`. -/
theorem line_triple_capacity_bound
    {L₁ L₂ H D₁ D₂ D₃ p₂_min r₁ : ℕ} {c a₁ a₂ : ℤ} {P₁ P₂ P₃ : Finset ℕ}
    {ℓ : (ℤ × ℤ) × ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hp₂_min : 1 ≤ p₂_min) (hmax_lt : max L₁ L₂ < p₂_min)
    (hprim : IsPrimDir ℓ.1)
    (hP₁_prime : ∀ p ∈ P₁, Nat.Prime p) (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p)
    (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hB_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hcap₃ : ∀ m : ℕ, 0 < m → m ≤ H → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃)
    (hr₁ : ∀ t : ℕ, 0 < t → t < max L₁ L₂ → (P₁.filter fun p ↦ p ∣ t).card ≤ r₁) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
    (((P₁ ×ˢ (P₂ ×ˢ P₃)).filter fun e ↦
        ∃ u ∈ B.filter (onLine ℓ),
          (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u).card : ℝ) ≤
      (D₁ : ℝ) * (D₂ : ℝ) * (D₃ : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) * (P₃.card : ℝ) +
        (D₃ : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ) + (D₁ : ℝ) * (P₂.card : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) +
          ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
            (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
              2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
                ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))))) := by
  classical
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set I := B.filter (onLine ℓ)
  set Cov₃ := (P₁ ×ˢ (P₂ ×ˢ P₃)).filter fun e ↦
    ∃ u ∈ I, (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u
  set Cov₂ := (P₁ ×ˢ P₂).filter fun pq ↦
    ∃ u ∈ I, (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u
  have hcap_u : ∀ u ∈ B,
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₁ ∧
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₂ ∧
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₃ := fun u hu ↦ by
    have hv := hB_val u hu
    have hpos : 0 < (f u).natAbs := by dsimp only [f]; omega
    have hle : (f u).natAbs ≤ H := by dsimp only [f]; omega
    have eq1 : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = P₁.filter fun p ↦ p ∣ (f u).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    have eq2 : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = P₂.filter fun p ↦ p ∣ (f u).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    have eq3 : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = P₃.filter fun p ↦ p ∣ (f u).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [eq1, eq2, eq3]
    exact ⟨hcap₁ _ hpos hle, hcap₂ _ hpos hle, hcap₃ _ hpos hle⟩
  have hCov₂_le := line_pair_capacity_bound hL₁ hL₂ hp₂_min hprim hP₁_prime hP₂_prime hP₂_ge
    hB_val hcap₁ hcap₂ hr₁
  have hCov₃_nat : Cov₃.card ≤ D₁ * D₂ * D₃ + P₁.card * D₂ * P₃.card + D₃ * Cov₂.card := by
    have hconst : ∀ u₀ ∈ B, (∀ u ∈ I, f u = f u₀) → Cov₃.card ≤ D₁ * D₂ * D₃ := fun u₀ hu₀ hc ↦ by
      have hsub : Cov₃ ⊆ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀) ×ˢ
          ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀) ×ˢ
            (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀)) := fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨hmem, u, huI, h1, h2, h3⟩
        rcases Finset.mem_product.mp hmem with ⟨hp1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨hp2, hp3⟩
        rw [hc u huI] at h1 h2 h3
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp2, h2⟩, Finset.mem_filter.mpr ⟨hp3, h3⟩⟩⟩
      have hcu := hcap_u u₀ hu₀
      calc Cov₃.card ≤ ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀) ×ˢ
            ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀) ×ˢ
              (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀))).card := Finset.card_le_card hsub
        _ = (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀).card *
            ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀).card *
              (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀).card) := by simp [Finset.card_product]
        _ ≤ D₁ * (D₂ * D₃) := Nat.mul_le_mul hcu.1 (Nat.mul_le_mul hcu.2.1 hcu.2.2)
        _ = D₁ * D₂ * D₃ := by ring
    by_cases hI0 : I.card = 0
    · have hE : Cov₃ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        rcases (Finset.mem_filter.mp he).2 with ⟨u, huI, _⟩
        exact absurd (Finset.card_pos.mpr ⟨u, huI⟩) (by omega)
      rw [hE, Finset.card_empty]; omega
    by_cases hI1 : I.card = 1
    · obtain ⟨u₀, hu₀I⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      have hall : ∀ u ∈ I, f u = f u₀ := fun u hu ↦ by
        have hsub : ({u, u₀} : Finset (ℕ × ℕ)) ⊆ I := Finset.insert_subset_iff.mpr ⟨hu, by simpa⟩
        have hle : ({u, u₀} : Finset (ℕ × ℕ)).card ≤ 1 :=
          (Finset.card_le_card hsub).trans hI1.le
        have heq : u = u₀ := by
          by_contra hne; rw [Finset.card_pair hne] at hle; omega
        rw [heq]
      exact (hconst u₀ (Finset.mem_filter.mp hu₀I).1 hall).trans (by omega)
    have hI_ge2 : 2 ≤ I.card := by omega
    obtain ⟨u_min, hu_min, k_max, hPts_le, hbd1, hbd2, _, hparam, hstep⟩ :=
      line_box_geometry hL₁ hL₂ hprim (by omega : 1 ≤ I.card)
    change I.card ≤ k_max + 1 at hPts_le
    have hk_pos : 1 ≤ k_max := by omega
    have hk_lt_max : k_max < max L₁ L₂ := by
      rcases hprim.2 with h1 | ⟨_, h2⟩
      · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]) (le_max_left _ _)
      · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]) (le_max_right _ _)
    obtain ⟨u_step, hu_step_B, hst1, hst2⟩ := hstep hk_pos
    set d : ℤ := a₁ * ℓ.1.1 + a₂ * ℓ.1.2
    have hd_leH : d.natAbs ≤ H := by
      have h1 := hB_val u_step hu_step_B
      have h2 := hB_val u_min (Finset.mem_filter.mp hu_min).1
      have heq : d = f u_step - f u_min := by dsimp only [d, f]; rw [hst1, hst2]; ring
      dsimp only [f] at heq; omega
    by_cases hd0 : d = 0
    · have hall : ∀ u ∈ I, f u = f u_min := fun u hu ↦ by
        obtain ⟨k, _, hk1, hk2⟩ := hparam u hu
        have : f u - f u_min = (k : ℤ) * d := by dsimp only [f, d]; rw [hk1, hk2]; ring
        rw [hd0, mul_zero] at this; linarith
      exact (hconst u_min (Finset.mem_filter.mp hu_min).1 hall).trans (by omega)
    set Cov_dvd := Cov₃.filter fun e ↦ (e.2.1 : ℤ) ∣ d
    set Cov_ndvd := Cov₃.filter fun e ↦ ¬ (e.2.1 : ℤ) ∣ d
    have hsplit : Cov₃.card ≤ Cov_dvd.card + Cov_ndvd.card := by
      have hsub : Cov₃ ⊆ Cov_dvd ∪ Cov_ndvd := fun e he ↦ by
        by_cases h : (e.2.1 : ℤ) ∣ d
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hdvd_le : Cov_dvd.card ≤ P₁.card * D₂ * P₃.card := by
      have hsub : Cov_dvd ⊆ P₁ ×ˢ ((P₂.filter fun p ↦ p ∣ d.natAbs) ×ˢ P₃) := fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heC, hdvd⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp heC).1 with ⟨hp1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨hp2, hp3⟩
        exact Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp2, Int.ofNat_dvd_left.mp hdvd⟩, hp3⟩⟩
      have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
      calc Cov_dvd.card ≤ (P₁ ×ˢ ((P₂.filter fun p ↦ p ∣ d.natAbs) ×ˢ P₃)).card :=
            Finset.card_le_card hsub
        _ = P₁.card * ((P₂.filter fun p ↦ p ∣ d.natAbs).card * P₃.card) := by
            simp [Finset.card_product]
        _ ≤ P₁.card * (D₂ * P₃.card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hcap₂ _ hd_pos hd_leH))
        _ = P₁.card * D₂ * P₃.card := by ring
    have huniq : ∀ p₂ ∈ P₂, ¬ (p₂ : ℤ) ∣ d →
        ∀ u₁ ∈ I, ∀ u₂ ∈ I, (p₂ : ℤ) ∣ f u₁ → (p₂ : ℤ) ∣ f u₂ → u₁ = u₂ := by
      intro p₂ hp₂ hnd u₁ hu₁ u₂ hu₂ h1 h2
      obtain ⟨k₁, hk₁_le, h1x, h1y⟩ := hparam u₁ hu₁
      obtain ⟨k₂, hk₂_le, h2x, h2y⟩ := hparam u₂ hu₂
      have hdiff : ((k₁ : ℤ) - k₂) * d = f u₁ - f u₂ := by
        dsimp only [f, d]; rw [h1x, h1y, h2x, h2y]; ring
      have hpk : (p₂ : ℤ) ∣ (k₁ : ℤ) - k₂ :=
        ((Nat.prime_iff_prime_int.mp (hP₂_prime _ hp₂)).dvd_or_dvd
          (hdiff ▸ dvd_sub h1 h2)).resolve_right hnd
      have hlt : ((k₁ : ℤ) - k₂).natAbs < p₂ := by
        have hp2_ge := hP₂_ge _ hp₂; omega
      have h0 : (k₁ : ℤ) - k₂ = 0 :=
        Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd_left.mp hpk) hlt)
      have hk_eq : k₁ = k₂ := by omega
      rw [hk_eq] at h1x h1y
      exact Prod.ext (by omega) (by omega)
    have hndvd_le : Cov_ndvd.card ≤ D₃ * Cov₂.card := by
      let fib : ℕ × ℕ → Finset (ℕ × ℕ × ℕ) := fun pq ↦
        (P₃.filter fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ Cov_ndvd).image fun p₃ ↦ (pq.1, (pq.2, p₃))
      have hsub : Cov_ndvd ⊆ Cov₂.biUnion fib := fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heC, _⟩
        rcases Finset.mem_filter.mp heC with ⟨hmem, u, huI, h1, h2, _⟩
        rcases Finset.mem_product.mp hmem with ⟨hp1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨hp2, hp3⟩
        exact Finset.mem_biUnion.mpr ⟨(e.1, e.2.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, u, huI, h1, h2⟩,
          Finset.mem_image.mpr ⟨e.2.2, Finset.mem_filter.mpr ⟨hp3, he⟩, rfl⟩⟩
      calc Cov_ndvd.card ≤ ∑ pq ∈ Cov₂, (fib pq).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _pq ∈ Cov₂, D₃ := Finset.sum_le_sum fun pq hpq ↦ by
              refine Finset.card_image_le.trans ?_
              by_cases hne : (P₃.filter fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ Cov_ndvd).Nonempty
              · obtain ⟨p₃₀, hp₃₀⟩ := hne
                have he0 := (Finset.mem_filter.mp hp₃₀).2
                have hnd : ¬ (pq.2 : ℤ) ∣ d := (Finset.mem_filter.mp he0).2
                obtain ⟨u₀, hu₀I, _, h2₀, _⟩ :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp he0).1).2
                have hp2P : pq.2 ∈ P₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
                have hsub3 : (P₃.filter fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ Cov_ndvd) ⊆
                    P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀ := fun p₃ hp₃ ↦ by
                  rcases Finset.mem_filter.mp hp₃ with ⟨hp3P, he⟩
                  obtain ⟨u, huI, _, h2, h3⟩ :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
                  have hu_eq : u = u₀ := huniq pq.2 hp2P hnd u huI u₀ hu₀I h2 h2₀
                  exact Finset.mem_filter.mpr ⟨hp3P, hu_eq ▸ h3⟩
                exact (Finset.card_le_card hsub3).trans
                  (hcap_u u₀ (Finset.mem_filter.mp hu₀I).1).2.2
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
        _ = D₃ * Cov₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hCov₃_r : (Cov₃.card : ℝ) ≤
      (D₁ : ℝ) * (D₂ : ℝ) * (D₃ : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) * (P₃.card : ℝ) +
        (D₃ : ℝ) * (Cov₂.card : ℝ) := by exact_mod_cast hCov₃_nat
  have hm := mul_le_mul_of_nonneg_left hCov₂_le (Nat.cast_nonneg D₃)
  linarith

/-! ### 3. Generic Zero-Loss Sliced 2D Potential-Drop Core Engine -/

private theorem sliced_potential_drop_iteration_core {ι κ : Type*} [DecidableEq ι]
    {Z : Finset ι} {B₂ : Finset (ℕ × ℕ)} {E : Finset κ} {P_drop : Finset ℕ}
    {T₀ : Finset (κ × ℕ)} {f : ι × (ℕ × ℕ) → ℤ} {hit : κ → ι × (ℕ × ℕ) → Prop}
    {D_drop s_drop C_line T_max : ℕ} {lam : ℝ}
    (hlam₀ : 0 < lam) (hT₀_sub : T₀ ⊆ E ×ˢ P_drop)
    (hcap : ∀ z ∈ Z, ∀ u ∈ B₂, (P_drop.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u)).card ≤ D_drop)
    (htriple : ∀ z ∈ Z, ∀ u ∈ B₂, ∀ v ∈ B₂, ∀ w ∈ B₂, det2 u v w ≠ 0 →
      (P_drop.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u) ∧ (p : ℤ) ∣ f (z, v) ∧
        (p : ℤ) ∣ f (z, w)).card ≤ s_drop)
    (hline : ∀ z ∈ Z, ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ∀ S : Finset κ, (∀ e ∈ S, e ∈ E ∧ ∃ u ∈ B₂.filter (onLine ℓ), hit e (z, u)) →
        S.card ≤ C_line)
    (hcov₀ : ∀ q ∈ T₀, ∃ zu ∈ Z ×ˢ B₂, hit q.1 zu ∧ (q.2 : ℤ) ∣ f zu)
    (hhalt : (((Z ×ˢ B₂).card * D_drop : ℕ) : ℝ) * lam ^ T_max < 1)
    (hsurv : Z.card * P_drop.card * C_line * T_max * (Nat.log 2 D_drop + 1) ^ T_max < T₀.card) :
    ∃ (U' : Finset (ι × (ℕ × ℕ))) (G' : Finset ((ι × (ℕ × ℕ)) × ℕ))
      (T' : Finset (κ × ℕ)) (Δ : ℕ),
      U' ⊆ Z ×ˢ B₂ ∧ G' ⊆ U' ×ˢ P_drop ∧ T' ⊆ E ×ˢ P_drop ∧ 1 ≤ Δ ∧
      (∀ zu ∈ U', (P_drop.filter fun p ↦ (zu, p) ∈ G').card < 2 * Δ) ∧
      (∀ q ∈ T', ∃ zu ∈ U', hit q.1 zu ∧ (zu, q.2) ∈ G') ∧
      (Δ : ℝ) ^ 3 ≤ (s_drop : ℝ) * lam ^ (-3 : ℝ) * (P_drop.card : ℝ) ^ 2 ∧
      T₀.card ≤ (Nat.log 2 D_drop + 1) ^ (T_max + 1) * T'.card +
        Z.card * P_drop.card * C_line * T_max * (Nat.log 2 D_drop + 1) ^ T_max := by
  classical
  set B := Z ×ˢ B₂
  set K_b := Nat.log 2 D_drop + 1
  have hKb_pos : 1 ≤ K_b := Nat.succ_pos _
  let Halted : Prop :=
    ∃ (U' : Finset (ι × (ℕ × ℕ))) (G' : Finset ((ι × (ℕ × ℕ)) × ℕ))
      (T' : Finset (κ × ℕ)) (Δ : ℕ),
      U' ⊆ B ∧ G' ⊆ U' ×ˢ P_drop ∧ T' ⊆ E ×ˢ P_drop ∧ 1 ≤ Δ ∧
      (∀ zu ∈ U', (P_drop.filter fun p ↦ (zu, p) ∈ G').card < 2 * Δ) ∧
      (∀ q ∈ T', ∃ zu ∈ U', hit q.1 zu ∧ (zu, q.2) ∈ G') ∧
      (Δ : ℝ) ^ 3 ≤ (s_drop : ℝ) * lam ^ (-3 : ℝ) * (P_drop.card : ℝ) ^ 2 ∧
      T₀.card ≤ K_b ^ (T_max + 1) * T'.card + Z.card * P_drop.card * C_line * T_max * K_b ^ T_max
  let State : ℕ → Prop := fun t ↦
    ∃ (U : Finset (ι × (ℕ × ℕ))) (G : Finset ((ι × (ℕ × ℕ)) × ℕ)) (T : Finset (κ × ℕ)),
      U ⊆ B ∧ G ⊆ U ×ˢ P_drop ∧ (∀ e ∈ G, (e.2 : ℤ) ∣ f e.1) ∧ T ⊆ E ×ˢ P_drop ∧
      (∀ q ∈ T, ∃ zu ∈ U, hit q.1 zu ∧ (zu, q.2) ∈ G) ∧
      (G.card : ℝ) ≤ ((B.card * D_drop : ℕ) : ℝ) * lam ^ t ∧
      T₀.card ≤ K_b ^ t * T.card + Z.card * P_drop.card * C_line * t * K_b ^ t
  have hState0 : State 0 := by
    refine ⟨B, (B ×ˢ P_drop).filter fun e ↦ (e.2 : ℤ) ∣ f e.1, T₀,
      Finset.Subset.refl _, Finset.filter_subset _ _, fun e he ↦ (Finset.mem_filter.mp he).2,
      hT₀_sub, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨zu, hzuB, hhit, hdvd⟩ := hcov₀ q hq
      exact ⟨zu, hzuB, hhit,
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hzuB, (Finset.mem_product.mp (hT₀_sub hq)).2⟩, hdvd⟩⟩
    · rw [pow_zero, mul_one]
      have hG0 : ((B ×ˢ P_drop).filter fun e ↦ (e.2 : ℤ) ∣ f e.1).card ≤ B.card * D_drop := by
        rw [Finset.card_filter, Finset.sum_product]
        calc ∑ zu ∈ B, ∑ p ∈ P_drop, (if (p : ℤ) ∣ f zu then 1 else 0)
            = ∑ zu ∈ B, (P_drop.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f zu).card :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
          _ ≤ ∑ _zu ∈ B, D_drop := Finset.sum_le_sum fun zu hzu ↦ by
                rcases Finset.mem_product.mp hzu with ⟨hz, hu⟩; exact hcap zu.1 hz zu.2 hu
          _ = B.card * D_drop := by rw [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hG0
    · simp only [pow_zero, one_mul, mul_zero, zero_mul, add_zero, le_refl]
  have hStep : ∀ t < T_max, State t → Halted ∨ State (t + 1) := by
    intro t ht ⟨U, G, T, hUB, hGsub, hGdvd, hTsub, hTwit, hGpot, hTlb⟩
    have hT_pos : 0 < T.card := by
      have hmono : Z.card * P_drop.card * C_line * t * K_b ^ t ≤
          Z.card * P_drop.card * C_line * T_max * K_b ^ T_max :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (Nat.pow_le_pow_right hKb_pos ht.le)
      exact Nat.pos_of_mul_pos_left (by omega : 0 < K_b ^ t * T.card)
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hT_pos
    obtain ⟨zu₀, _, _, _⟩ := hTwit q₀ hq₀
    let wit : κ × ℕ → ι × (ℕ × ℕ) := fun q ↦
      if hq : q ∈ T then Classical.choose (hTwit q hq) else zu₀
    have hwit : ∀ q ∈ T, wit q ∈ U ∧ hit q.1 (wit q) ∧ (wit q, q.2) ∈ G := fun q hq ↦ by
      dsimp only [wit]; split_ifs; exact Classical.choose_spec (hTwit q hq)
    let degG : ι × (ℕ × ℕ) → ℕ := fun zu ↦ (P_drop.filter fun p ↦ (zu, p) ∈ G).card
    have hdeg_le : ∀ zu ∈ U, degG zu ≤ D_drop := fun zu hzu ↦ by
      rcases Finset.mem_product.mp (hUB hzu) with ⟨hz, hu⟩
      exact (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, hGdvd _ (Finset.mem_filter.mp hp).2⟩).trans
        (hcap zu.1 hz zu.2 hu)
    let buck : ℕ → Finset (κ × ℕ) := fun k ↦
      T.filter fun q ↦ 2 ^ k ≤ degG (wit q) ∧ degG (wit q) < 2 ^ (k + 1)
    have hT_cov : T ⊆ (Finset.range K_b).biUnion buck := fun q hq ↦ by
      have hwq := hwit q hq
      have hp : q.2 ∈ P_drop := (Finset.mem_product.mp (hGsub hwq.2.2)).2
      have hd_pos : 0 < degG (wit q) :=
        Finset.card_pos.mpr ⟨q.2, Finset.mem_filter.mpr ⟨hp, hwq.2.2⟩⟩
      set k := Nat.log 2 (degG (wit q))
      exact Finset.mem_biUnion.mpr ⟨k,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hdeg_le (wit q) hwq.1))),
        Finset.mem_filter.mpr ⟨hq, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (degG (wit q))⟩⟩
    obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image (Finset.range K_b)
      (fun j ↦ (buck j).card) ⟨0, Finset.mem_range.mpr (by omega)⟩
    set Δ := 2 ^ k; set U' := U.filter fun zu ↦ Δ ≤ degG zu ∧ degG zu < 2 * Δ; set T' := buck k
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
    have hG'_sub : G' ⊆ U' ×ˢ P_drop := fun e he ↦
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2,
        (Finset.mem_product.mp (hGsub (Finset.mem_filter.mp he).1)).2⟩
    have hdeg_eq : ∀ zu ∈ U', (P_drop.filter fun p ↦ (zu, p) ∈ G').card = degG zu := fun zu hzu ↦ by
      congr 1; ext p; simp only [G', Finset.mem_filter, hzu, and_true]
    have hG'_card_ge : Δ * U'.card ≤ G'.card := by
      have hG'_eq : G'.card = ∑ zu ∈ U', (P_drop.filter fun p ↦ (zu, p) ∈ G').card := by
        have hsub' : G' = (U' ×ˢ P_drop).filter fun e ↦ e ∈ G' := by
          ext e; simp only [Finset.mem_filter, iff_and_self]; exact fun h ↦ hG'_sub h
        conv_lhs => rw [hsub', Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      rw [hG'_eq]
      calc Δ * U'.card = ∑ _zu ∈ U', Δ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ zu ∈ U', (P_drop.filter fun p ↦ (zu, p) ∈ G').card :=
            Finset.sum_le_sum fun zu hzu ↦ by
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
    let N : ι → ℕ → Finset (ℕ × ℕ) := fun z p ↦ (Uz z).filter fun u ↦ ((z, u), p) ∈ G'
    let ℓ : ι → ℕ → (ℤ × ℤ) × ℤ := fun z p ↦
      Classical.choose (ordered_noncollinear_triples_ge_cube (N z p))
    have hℓ_spec : ∀ z p, IsPrimDir (ℓ z p).1 ∧
        (N z p \ (N z p).filter (onLine (ℓ z p))).card ^ 3 ≤
          ((N z p ×ˢ (N z p ×ˢ N z p)).filter fun q ↦ det2 q.1 q.2.1 q.2.2 ≠ 0).card :=
      fun z p ↦ Classical.choose_spec (ordered_noncollinear_triples_ge_cube (N z p))
    let R : ι → ℕ → Finset (ℕ × ℕ) := fun z p ↦ N z p \ (N z p).filter (onLine (ℓ z p))
    by_cases hbranch : lam * (G'.card : ℝ) ≤ ∑ z ∈ Z, ∑ p ∈ P_drop, ((R z p).card : ℝ)
    · left
      refine ⟨U', G', T', Δ, (Finset.filter_subset _ U).trans hUB, hG'_sub,
        (Finset.filter_subset _ T).trans hTsub, Nat.one_le_pow k 2 (by decide),
        fun zu hzu ↦ (hdeg_eq zu hzu).symm ▸ (Finset.mem_filter.mp hzu).2.2,
        fun q hq ↦ ⟨wit q, hT'_wit q hq, (hwit q (Finset.mem_filter.mp hq).1).2.1,
          Finset.mem_filter.mpr ⟨(hwit q (Finset.mem_filter.mp hq).1).2.2, hT'_wit q hq⟩⟩,
        ?_, ?_⟩
      · set C_h : ℝ := ((s_drop : ℝ) * (P_drop.card : ℝ) ^ 2) ^ ((1 : ℝ) / 3)
        have hCh_cube : C_h ^ 3 = (s_drop : ℝ) * (P_drop.card : ℝ) ^ 2 := by
          dsimp only [C_h]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        have hslice_bound : ∀ z ∈ Z,
            ∑ p ∈ P_drop, ((R z p).card : ℝ) ≤ C_h * ((Uz z).card : ℝ) := fun z hz ↦ by
          have hsum_cube_nat : ∑ p ∈ P_drop, (R z p).card ^ 3 ≤ s_drop * (Uz z).card ^ 3 := by
            set TriZ := (Uz z ×ˢ (Uz z ×ˢ Uz z)).filter fun q ↦ det2 q.1 q.2.1 q.2.2 ≠ 0
            calc ∑ p ∈ P_drop, (R z p).card ^ 3
                ≤ ∑ p ∈ P_drop, ((N z p ×ˢ (N z p ×ˢ N z p)).filter fun q ↦
                    det2 q.1 q.2.1 q.2.2 ≠ 0).card :=
                      Finset.sum_le_sum fun p _ ↦ (hℓ_spec z p).2
              _ = ∑ p ∈ P_drop, ∑ q ∈ TriZ,
                    if ((z, q.1), p) ∈ G' ∧ ((z, q.2.1), p) ∈ G' ∧ ((z, q.2.2), p) ∈ G'
                    then 1 else 0 := by
                    refine Finset.sum_congr rfl fun p _ ↦ ?_
                    rw [← Finset.card_filter]; congr 1; ext q
                    simp only [TriZ, N, Finset.mem_filter, Finset.mem_product]; tauto
              _ = ∑ q ∈ TriZ, (P_drop.filter fun p ↦
                    ((z, q.1), p) ∈ G' ∧ ((z, q.2.1), p) ∈ G' ∧ ((z, q.2.2), p) ∈ G').card := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
              _ ≤ ∑ _q ∈ TriZ, s_drop := Finset.sum_le_sum fun q hq ↦ by
                    rcases Finset.mem_filter.mp hq with ⟨hqU, hdet⟩
                    rcases Finset.mem_product.mp hqU with ⟨hq1, hq23⟩
                    rcases Finset.mem_product.mp hq23 with ⟨hq2, hq3⟩
                    have hsub : (P_drop.filter fun p ↦
                        ((z, q.1), p) ∈ G' ∧ ((z, q.2.1), p) ∈ G' ∧ ((z, q.2.2), p) ∈ G') ⊆
                        P_drop.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, q.1) ∧ (p : ℤ) ∣ f (z, q.2.1) ∧
                          (p : ℤ) ∣ f (z, q.2.2) := fun p hp ↦ by
                      rcases Finset.mem_filter.mp hp with ⟨hpP, h1, h2, h3⟩
                      exact Finset.mem_filter.mpr ⟨hpP, hGdvd _ (Finset.mem_filter.mp h1).1,
                        hGdvd _ (Finset.mem_filter.mp h2).1, hGdvd _ (Finset.mem_filter.mp h3).1⟩
                    exact (Finset.card_le_card hsub).trans (htriple z hz q.1
                      (Finset.mem_filter.mp hq1).1 q.2.1 (Finset.mem_filter.mp hq2).1 q.2.2
                      (Finset.mem_filter.mp hq3).1 hdet)
              _ = TriZ.card * s_drop := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ (Uz z ×ˢ (Uz z ×ˢ Uz z)).card * s_drop :=
                    Nat.mul_le_mul_right s_drop (Finset.card_le_card (Finset.filter_subset _ _))
              _ = s_drop * (Uz z).card ^ 3 := by simp only [Finset.card_product]; ring
          have hsum_cube : ∑ p ∈ P_drop, ((R z p).card : ℝ) ^ 3 ≤
              (s_drop : ℝ) * ((Uz z).card : ℝ) ^ 3 := by exact_mod_cast hsum_cube_nat
          have hpow3 : (∑ p ∈ P_drop, ((R z p).card : ℝ)) ^ 3 ≤ (C_h * ((Uz z).card : ℝ)) ^ 3 := by
            calc (∑ p ∈ P_drop, ((R z p).card : ℝ)) ^ 3
                ≤ (P_drop.card : ℝ) ^ 2 * ∑ p ∈ P_drop, ((R z p).card : ℝ) ^ 3 :=
                    cube_sum_le_sq_card_mul_sum_cube'' P_drop (fun p ↦ ((R z p).card : ℝ))
                      (fun _ _ ↦ Nat.cast_nonneg _)
              _ ≤ (P_drop.card : ℝ) ^ 2 * ((s_drop : ℝ) * ((Uz z).card : ℝ) ^ 3) :=
                    mul_le_mul_of_nonneg_left hsum_cube (sq_nonneg _)
              _ = (C_h * ((Uz z).card : ℝ)) ^ 3 := by rw [mul_pow, hCh_cube]; ring
          exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow3
        have htot_le : ∑ z ∈ Z, ∑ p ∈ P_drop, ((R z p).card : ℝ) ≤ C_h * (U'.card : ℝ) := by
          calc ∑ z ∈ Z, ∑ p ∈ P_drop, ((R z p).card : ℝ)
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
        have hlam3 : lam ^ 3 * (Δ : ℝ) ^ 3 ≤ (s_drop : ℝ) * (P_drop.card : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hlamΔ_le 3
          rw [mul_pow, hCh_cube] at h1; exact h1
        have hneg3 : lam ^ (-3 : ℝ) = (lam ^ 3)⁻¹ := by
          rw [Real.rpow_neg hlam₀.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hneg3, show (s_drop : ℝ) * (lam ^ 3)⁻¹ * (P_drop.card : ℝ) ^ 2 =
          ((s_drop : ℝ) * (P_drop.card : ℝ) ^ 2) / lam ^ 3 by ring]
        exact (le_div_iff₀ (pow_pos hlam₀ 3)).mpr (by rw [mul_comm]; exact hlam3)
      · have hp1 : K_b ^ (t + 1) ≤ K_b ^ (T_max + 1) := Nat.pow_le_pow_right hKb_pos (by omega)
        have hp2 : Z.card * P_drop.card * C_line * t * K_b ^ t ≤
            Z.card * P_drop.card * C_line * T_max * K_b ^ T_max :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (Nat.pow_le_pow_right hKb_pos ht.le)
        calc T₀.card ≤ K_b ^ t * T.card + Z.card * P_drop.card * C_line * t * K_b ^ t := hTlb
          _ ≤ K_b ^ t * (K_b * T'.card) + Z.card * P_drop.card * C_line * T_max * K_b ^ T_max :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hT'_ge) hp2
          _ = K_b ^ (t + 1) * T'.card + Z.card * P_drop.card * C_line * T_max * K_b ^ T_max := by
              rw [pow_succ]; ring
          _ ≤ K_b ^ (T_max + 1) * T'.card + Z.card * P_drop.card * C_line * T_max * K_b ^ T_max :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hp1) _
    · right
      set G_next := G'.filter fun e ↦ e.1.2 ∈ R e.1.1 e.2
      set T_next := T'.filter fun q ↦ (wit q).2 ∈ R (wit q).1 q.2
      refine ⟨U', G_next, T_next, (Finset.filter_subset _ U).trans hUB,
        (Finset.filter_subset _ G').trans hG'_sub,
        fun e he ↦ hGdvd e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
        (Finset.filter_subset _ T').trans ((Finset.filter_subset _ T).trans hTsub),
        fun q hq ↦ ?_, ?_, ?_⟩
      · have hqT' := (Finset.mem_filter.mp hq).1
        have hqT := (Finset.mem_filter.mp hqT').1
        exact ⟨wit q, hT'_wit q hqT', (hwit q hqT).2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hwit q hqT).2.2, hT'_wit q hqT'⟩,
            (Finset.mem_filter.mp hq).2⟩⟩
      · have hGn_eq : G_next.card = ∑ z ∈ Z, ∑ p ∈ P_drop, (R z p).card := by
          have hsub' : G_next = Z.biUnion fun z ↦
              P_drop.biUnion fun p ↦ (R z p).image fun u ↦ ((z, u), p) := by
            ext ⟨⟨z, u⟩, p⟩
            simp only [G_next, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
            constructor
            · intro ⟨heG', huR⟩
              have hmem := hG'_sub heG'
              have hz := (Finset.mem_product.mp (hUB (Finset.mem_filter.mp
                (Finset.mem_product.mp hmem).1).1)).1
              exact ⟨z, hz, p, (Finset.mem_product.mp hmem).2, u, huR, rfl⟩
            · rintro ⟨z', _, p', _, u', huR, heq⟩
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
          _ ≤ lam * (((B.card * D_drop : ℕ) : ℝ) * lam ^ t) :=
              mul_le_mul_of_nonneg_left hGpot hlam₀.le
          _ = ((B.card * D_drop : ℕ) : ℝ) * lam ^ (t + 1) := by rw [pow_succ]; ring
      · set T_lost := T' \ T_next
        have hlost_le : T_lost.card ≤ Z.card * P_drop.card * C_line := by
          have hsub' : T_lost ⊆ Z.biUnion fun z ↦ P_drop.biUnion fun p ↦
              ((E.filter fun e ↦ ∃ u ∈ B₂.filter (onLine (ℓ z p)), hit e (z, u)).image
                fun e ↦ (e, p)) := fun q hq ↦ by
            rcases Finset.mem_sdiff.mp hq with ⟨hqT', hnot⟩
            have hqT := (Finset.mem_filter.mp hqT').1
            rcases Finset.mem_product.mp (hTsub hqT) with ⟨heE, hp⟩
            have hwq := hwit q hqT
            rcases Finset.mem_product.mp (hUB hwq.1) with ⟨hz, huB₂⟩
            have huUz : (wit q).2 ∈ Uz (wit q).1 := Finset.mem_filter.mpr ⟨huB₂, hT'_wit q hqT'⟩
            have huN : (wit q).2 ∈ N (wit q).1 q.2 := Finset.mem_filter.mpr
              ⟨huUz, Finset.mem_filter.mpr ⟨hwq.2.2, hT'_wit q hqT'⟩⟩
            have hu_onLine : onLine (ℓ (wit q).1 q.2) (wit q).2 := by
              by_contra hno
              exact hnot (Finset.mem_filter.mpr ⟨hqT',
                Finset.mem_sdiff.mpr ⟨huN, fun h ↦ hno (Finset.mem_filter.mp h).2⟩⟩)
            exact Finset.mem_biUnion.mpr ⟨(wit q).1, hz, Finset.mem_biUnion.mpr ⟨q.2, hp,
              Finset.mem_image.mpr ⟨q.1, Finset.mem_filter.mpr
                ⟨heE, (wit q).2, Finset.mem_filter.mpr ⟨huB₂, hu_onLine⟩, hwq.2.1⟩, rfl⟩⟩⟩
          calc T_lost.card
              ≤ (Z.biUnion fun z ↦ P_drop.biUnion fun p ↦ ((E.filter fun e ↦
                  ∃ u ∈ B₂.filter (onLine (ℓ z p)), hit e (z, u)).image
                fun e ↦ (e, p))).card := Finset.card_le_card hsub'
            _ ≤ ∑ z ∈ Z, (P_drop.biUnion fun p ↦ ((E.filter fun e ↦
                  ∃ u ∈ B₂.filter (onLine (ℓ z p)), hit e (z, u)).image
                fun e ↦ (e, p))).card := Finset.card_biUnion_le
            _ ≤ ∑ z ∈ Z, ∑ p ∈ P_drop, ((E.filter fun e ↦
                  ∃ u ∈ B₂.filter (onLine (ℓ z p)), hit e (z, u)).image
                fun e ↦ (e, p)).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
            _ ≤ ∑ _z ∈ Z, ∑ _p ∈ P_drop, C_line := Finset.sum_le_sum fun z hz ↦
                  Finset.sum_le_sum fun p _ ↦
                    Finset.card_image_le.trans
                      (hline z hz (ℓ z p) (hℓ_spec z p).1 _ fun _ he ↦ Finset.mem_filter.mp he)
            _ = Z.card * P_drop.card * C_line := by simp only [Finset.sum_const, smul_eq_mul]; ring
        have hT'_split : T'.card ≤ T_next.card + Z.card * P_drop.card * C_line := by
          have hcard_eq : (T' \ T_next).card + T_next.card = T'.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T')
          change T_lost.card + T_next.card = T'.card at hcard_eq; omega
        have hK_mono : K_b ^ t ≤ K_b ^ (t + 1) := Nat.pow_le_pow_right hKb_pos (Nat.le_succ t)
        calc T₀.card ≤ K_b ^ t * T.card + Z.card * P_drop.card * C_line * t * K_b ^ t := hTlb
          _ ≤ K_b ^ t * (K_b * T'.card) + Z.card * P_drop.card * C_line * t * K_b ^ (t + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hT'_ge) (Nat.mul_le_mul_left _ hK_mono)
          _ = K_b ^ (t + 1) * T'.card + Z.card * P_drop.card * C_line * t * K_b ^ (t + 1) := by
              rw [pow_succ]; ring
          _ ≤ K_b ^ (t + 1) * (T_next.card + Z.card * P_drop.card * C_line) +
                Z.card * P_drop.card * C_line * t * K_b ^ (t + 1) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hT'_split) _
          _ = K_b ^ (t + 1) * T_next.card +
                Z.card * P_drop.card * C_line * (t + 1) * K_b ^ (t + 1) := by ring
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
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hT_pos
    obtain ⟨zu, _, _, hzuG⟩ := hTwit q hq
    have hG_ge1 : (1 : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨(zu, q.2), hzuG⟩
    linarith

/-! ### 4. Four-Band & Subset-Initialized Specializations and Heavy-Triple Extraction -/

/-- **Zero-Loss 4-Band Sliced 2D Potential-Drop Iteration:**
On a sliced 2D domain `Z ×ˢ B₂`, peels the fourth prime band `P₄` via per-slice 2D
non-collinear triples (`ordered_noncollinear_triples_ge_cube`) and cube-power Holder, achieving
`(Δ : ℝ) ^ 3 ≤ s₄ * lam ^ (-3) * |P₄| ^ 2` (`v₄ = θ₄ / 3`, ZERO fiber loss in `|Z|`, and ZERO
Branch B `C_plane`), while deleting at most `Z.card * P₄.card * C_line` 4-tuples per step. -/
theorem sliced_potential_drop_iteration_fourBand {ι : Type*} [DecidableEq ι]
    {Z : Finset ι} {B₂ : Finset (ℕ × ℕ)} {P₁ P₂ P₃ P₄ : Finset ℕ} {f : ι × (ℕ × ℕ) → ℤ}
    {D₄ s₄ C_line T_max : ℕ} {lam : ℝ}
    (hlam₀ : 0 < lam)
    (hcap₄ : ∀ z ∈ Z, ∀ u ∈ B₂, (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u)).card ≤ D₄)
    (htriple : ∀ z ∈ Z, ∀ u ∈ B₂, ∀ v ∈ B₂, ∀ w ∈ B₂, det2 u v w ≠ 0 →
      (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u) ∧ (p : ℤ) ∣ f (z, v) ∧
        (p : ℤ) ∣ f (z, w)).card ≤ s₄)
    (hline : ∀ z ∈ Z, ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ (P₂ ×ˢ P₃)).filter fun e ↦
        ∃ u ∈ B₂.filter (onLine ℓ),
          (e.1 : ℤ) ∣ f (z, u) ∧ (e.2.1 : ℤ) ∣ f (z, u) ∧ (e.2.2 : ℤ) ∣ f (z, u)).card ≤ C_line)
    (hcov₀ : ∀ q ∈ (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄,
      ∃ zu ∈ Z ×ˢ B₂, (q.1.1 : ℤ) ∣ f zu ∧ (q.1.2.1 : ℤ) ∣ f zu ∧
        (q.1.2.2 : ℤ) ∣ f zu ∧ (q.2 : ℤ) ∣ f zu)
    (hhalt : (((Z ×ˢ B₂).card * D₄ : ℕ) : ℝ) * lam ^ T_max < 1)
    (hsurv : Z.card * P₄.card * C_line * T_max * (Nat.log 2 D₄ + 1) ^ T_max <
      P₁.card * P₂.card * P₃.card * P₄.card) :
    ∃ (U' : Finset (ι × (ℕ × ℕ))) (G' : Finset ((ι × (ℕ × ℕ)) × ℕ))
      (T' : Finset ((ℕ × ℕ × ℕ) × ℕ)) (Δ : ℕ),
      U' ⊆ Z ×ˢ B₂ ∧ G' ⊆ U' ×ˢ P₄ ∧ T' ⊆ (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄ ∧
      1 ≤ Δ ∧
      (∀ zu ∈ U', (P₄.filter fun p₄ ↦ (zu, p₄) ∈ G').card < 2 * Δ) ∧
      (∀ q ∈ T', ∃ zu ∈ U', (q.1.1 : ℤ) ∣ f zu ∧ (q.1.2.1 : ℤ) ∣ f zu ∧
        (q.1.2.2 : ℤ) ∣ f zu ∧ (zu, q.2) ∈ G') ∧
      (Δ : ℝ) ^ 3 ≤ (s₄ : ℝ) * lam ^ (-3 : ℝ) * (P₄.card : ℝ) ^ 2 ∧
      P₁.card * P₂.card * P₃.card * P₄.card ≤
        (Nat.log 2 D₄ + 1) ^ (T_max + 1) * T'.card +
          Z.card * P₄.card * C_line * T_max * (Nat.log 2 D₄ + 1) ^ T_max := by
  have hcard : ((P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄).card = P₁.card * P₂.card * P₃.card * P₄.card := by
    simp only [Finset.card_product]; ring
  obtain ⟨U', G', T', Δ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    sliced_potential_drop_iteration_core
      (E := P₁ ×ˢ (P₂ ×ˢ P₃)) (P_drop := P₄) (T₀ := (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄)
      (hit := fun e zu ↦ (e.1 : ℤ) ∣ f zu ∧ (e.2.1 : ℤ) ∣ f zu ∧ (e.2.2 : ℤ) ∣ f zu)
      hlam₀ (Finset.Subset.refl _) hcap₄ htriple
      (fun z hz ℓ hprim S hS ↦
        (Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr (hS e he)).trans
          (hline z hz ℓ hprim))
      (fun q hq ↦ by
        obtain ⟨zu, hzu, a, b, c, d⟩ := hcov₀ q hq
        exact ⟨zu, hzu, ⟨a, b, c⟩, d⟩)
      hhalt (by rw [hcard]; exact hsurv)
  rw [hcard] at h8
  exact ⟨U', G', T', Δ, h1, h2, h3, h4, h5,
    fun q hq ↦ by obtain ⟨zu, hzu, ⟨a, b, c⟩, d⟩ := h6 q hq; exact ⟨zu, hzu, a, b, c, d⟩, h7, h8⟩

/-- Heavy-triple averaging from a halted 4-band subgraph: extracts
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

/-- Subset-initialized sliced potential-drop iteration: identical to
`sliced_potential_drop_iteration` except that the initial surviving triple set is an arbitrary
subset `T₀ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃)` covered by `Z ×ˢ B₂` (used inside `M₁_3D` on the shrunken 3D
box `Z_sh ×ˢ B₂^{sh}`). -/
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
  let assoc : ℕ × ℕ × ℕ → (ℕ × ℕ) × ℕ := fun t ↦ ((t.1, t.2.1), t.2.2)
  let unassoc : (ℕ × ℕ) × ℕ → ℕ × ℕ × ℕ := fun q ↦ (q.1.1, (q.1.2, q.2))
  have hassoc_inj : Function.Injective assoc := fun a b h ↦ by
    rcases Prod.mk.inj h with ⟨h12, h3⟩; rcases Prod.mk.inj h12 with ⟨h1, h2⟩
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hunassoc_inj : Function.Injective unassoc := fun a b h ↦ by
    rcases Prod.mk.inj h with ⟨h1, h23⟩; rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (Prod.ext h1 h2) h3
  set T₀' := T₀.image assoc
  have hT₀'_card : T₀'.card = T₀.card := Finset.card_image_of_injective _ hassoc_inj
  have hT₀'_sub : T₀' ⊆ (P₁ ×ˢ P₂) ×ˢ P₃ := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
    rcases Finset.mem_product.mp (hT₀_sub ht) with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3⟩
  obtain ⟨U', G', T'', Δ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    sliced_potential_drop_iteration_core
      (E := P₁ ×ˢ P₂) (P_drop := P₃) (T₀ := T₀')
      (hit := fun pq zu ↦ (pq.1 : ℤ) ∣ f zu ∧ (pq.2 : ℤ) ∣ f zu)
      hlam₀ hT₀'_sub hcap₃ htriple
      (fun z hz ℓ hprim S hS ↦
        (Finset.card_le_card fun pq hpq ↦ Finset.mem_filter.mpr (hS pq hpq)).trans
          (hline z hz ℓ hprim))
      (fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
        obtain ⟨zu, hzu, a, b, c⟩ := hcov₀ t ht
        exact ⟨zu, hzu, ⟨a, b⟩, c⟩)
      hhalt (by rw [hT₀'_card]; exact hsurv)
  rw [hT₀'_card] at h8
  set T' := T''.image unassoc
  have hT'_card : T'.card = T''.card := Finset.card_image_of_injective _ hunassoc_inj
  refine ⟨U', G', T', Δ, h1, h2, fun x hx ↦ ?_, h4, h5, fun x hx ↦ ?_, h7, ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    rcases Finset.mem_product.mp (h3 hq) with ⟨h12, h3'⟩
    rcases Finset.mem_product.mp h12 with ⟨h1', h2'⟩
    exact Finset.mem_product.mpr ⟨h1', Finset.mem_product.mpr ⟨h2', h3'⟩⟩
  · rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    obtain ⟨zu, hzu, ⟨a, b⟩, c⟩ := h6 q hq
    exact ⟨zu, hzu, a, b, c⟩
  · rw [hT'_card]; exact h8

end Papers.rank2_umans_wang_refutation

end
