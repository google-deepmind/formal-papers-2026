module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.CriticalHeightBarriers
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.GCD

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical `(1 / 3, 1 / 3)` Height, Smooth-Absorption, Parabolic, and Slope Refutations

This module re-exports `CriticalHeightBarriers` (Theorems B-1, Tightened B-2, and B-3) and proves
unconditionally (under standard Lean axioms `[propext, Classical.choice, Quot.sound]`) the
arbitrary-concurrency integer-slope and mixed reciprocal-slope weight bounds:

* **Theorem B-4** (`right_riemann_min_half_le`, `integer_slope_pairwise_weight_bound`): exact
  zero-error right-Riemann sum bound and arbitrary-concurrency integer-slope refutation
  `W ≤ (√3 / 2) * √L + 7 / 4`.
* **Theorem A1-PILWC-MIXED** (`triangle_lattice_linear_identity`,
  `mixed_reciprocal_pairwise_weight_bound`): exact non-concurrent triangle identity
  `|D₂₃| * max(|A₁|, |B₁|) ≤ gcd(D₁₂, D₂₃, D₃₁) * (L - 1)` and arbitrary-concurrency mixed
  reciprocal-slope weight bound `W(L_H ∪ L_V) ≤ (√3 / 2) * √L + 230` for all `L ≥ 10000`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 5. Theorem B-4: Arbitrary-Concurrency Integer-Slope Refutation -/

private theorem sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter_nn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b hb ↦ hf a (Finset.mem_insert_self a s) b (Finset.mem_inter.mp hb).1
      linarith
    exact h1.trans (add_le_add le_rfl
      (ih fun a' ha' b hb ↦ hf a' (Finset.mem_insert_of_mem ha') b hb))

private theorem two_mul_sum_Icc (K N : ℕ) (hKN : K ≤ N) :
    2 * ∑ b ∈ Finset.Icc (K + 1) N, b = (N - K) * (N + K + 1) := by
  induction N with
  | zero =>
    have hK0 : K = 0 := by omega
    subst hK0; simp
  | succ N ih =>
    by_cases hle : K ≤ N
    · have hsplit : Finset.Icc (K + 1) (N + 1) = insert (N + 1) (Finset.Icc (K + 1) N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc (K + 1) N := by simp
      rw [hsplit, Finset.sum_insert hnot, mul_add, ih hle]
      zify [hle, show K ≤ N + 1 by omega]; ring
    · have hKeq : K = N + 1 := by omega
      subst hKeq; simp

/-- **Exact Zero-Error Right-Riemann Sum Bound:**
For EVERY real `R > 0`, `∑ b ∈ Finset.Icc 1 ⌊R⌋₊, min (1 / 2) (1 - b / R) ≤ (3 / 8) * R`. -/
theorem right_riemann_min_half_le {R : ℝ} (hR : 0 < R) :
    ∑ b ∈ Finset.Icc 1 ⌊R⌋₊, min (1 / 2 : ℝ) (1 - (b : ℝ) / R) ≤ (3 / 8) * R := by
  set N := ⌊R⌋₊
  set K := ⌊R / 2⌋₊
  by_cases hN0 : N = 0
  · rw [hN0, Finset.Icc_eq_empty_of_lt (by norm_num), Finset.sum_empty]; positivity
  have hN1 : 1 ≤ N := by omega
  have hKN : K ≤ N := Nat.floor_mono (by linarith)
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart1 : ∑ b ∈ Finset.Icc 1 K, min (1 / 2 : ℝ) (1 - (b : ℝ) / R) ≤ (K : ℝ) / 2 := by
    calc ∑ b ∈ Finset.Icc 1 K, min (1 / 2 : ℝ) (1 - (b : ℝ) / R)
        ≤ ∑ _b ∈ Finset.Icc 1 K, (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
      _ = ((Finset.Icc 1 K).card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (K : ℝ) / 2 := by rw [Nat.card_Icc]; simp; ring
  have hpart2 : ∑ b ∈ Finset.Icc (K + 1) N, min (1 / 2 : ℝ) (1 - (b : ℝ) / R) ≤
      ((N : ℝ) - (K : ℝ)) - ((N : ℝ) - (K : ℝ)) * ((N : ℝ) + (K : ℝ) + 1) / (2 * R) := by
    calc ∑ b ∈ Finset.Icc (K + 1) N, min (1 / 2 : ℝ) (1 - (b : ℝ) / R)
        ≤ ∑ b ∈ Finset.Icc (K + 1) N, (1 - (b : ℝ) / R) :=
          Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = ((Finset.Icc (K + 1) N).card : ℝ) - (∑ b ∈ Finset.Icc (K + 1) N, (b : ℝ)) / R := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
      _ = ((N : ℝ) - (K : ℝ)) - ((N : ℝ) - (K : ℝ)) * ((N : ℝ) + (K : ℝ) + 1) / (2 * R) := by
          have hcard : ((Finset.Icc (K + 1) N).card : ℝ) = (N : ℝ) - (K : ℝ) := by
            rw [Nat.card_Icc, show N + 1 - (K + 1) = N - K by omega, Nat.cast_sub hKN]
          have hsum_nat := two_mul_sum_Icc K N hKN
          have hsum_r : (2 : ℝ) * (∑ b ∈ Finset.Icc (K + 1) N, (b : ℝ)) =
              ((N : ℝ) - (K : ℝ)) * ((N : ℝ) + (K : ℝ) + 1) := by
            have h1 : ((2 * ∑ b ∈ Finset.Icc (K + 1) N, b : ℕ) : ℝ) =
                (((N - K) * (N + K + 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
            push_cast [Nat.cast_sub hKN] at h1
            exact h1
          rw [hcard]
          have hdiv : (∑ b ∈ Finset.Icc (K + 1) N, (b : ℝ)) / R =
              ((N : ℝ) - (K : ℝ)) * ((N : ℝ) + (K : ℝ) + 1) / (2 * R) := by
            field_simp [hR.ne']; linarith
          rw [hdiv]
  have h1_le_R : (1 : ℝ) ≤ R := le_trans (by exact_mod_cast hN1) (Nat.floor_le hR.le)
  have hα0 : 0 ≤ R - (N : ℝ) := sub_nonneg.mpr (Nat.floor_le hR.le)
  have hα1 : R - (N : ℝ) < 1 := by linarith [Nat.lt_floor_add_one R]
  have hβ0 : 0 ≤ R / 2 - (K : ℝ) := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hβ1 : R / 2 - (K : ℝ) < 1 := by linarith [Nat.lt_floor_add_one (R / 2)]
  have hpoly : (3 / 4 : ℝ) * R ^ 2 -
      (R * (2 * (N : ℝ) - (K : ℝ)) - ((N : ℝ) - (K : ℝ)) * ((N : ℝ) + (K : ℝ) + 1)) =
      (1 / 2) * R - 1 / 4 + (R - (N : ℝ) - 1 / 2) ^ 2 +
        (R / 2 - (K : ℝ)) * (1 - (R / 2 - (K : ℝ))) := by ring
  have hge0 : 0 ≤ (3 / 4 : ℝ) * R ^ 2 -
      (R * (2 * (N : ℝ) - (K : ℝ)) - ((N : ℝ) - (K : ℝ)) * ((N : ℝ) + (K : ℝ) + 1)) := by
    rw [hpoly]
    have hsq : 0 ≤ (R - (N : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
    have hpr : 0 ≤ (R / 2 - (K : ℝ)) * (1 - (R / 2 - (K : ℝ))) := mul_nonneg hβ0 (by linarith)
    linarith
  have hcombine : (K : ℝ) / 2 +
      (((N : ℝ) - (K : ℝ)) - ((N : ℝ) - (K : ℝ)) * ((N : ℝ) + (K : ℝ) + 1) / (2 * R)) ≤
      (3 / 8) * R := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * R by positivity)
    have hL : (2 * R) * ((K : ℝ) / 2 + (((N : ℝ) - (K : ℝ)) -
        ((N : ℝ) - (K : ℝ)) * ((N : ℝ) + (K : ℝ) + 1) / (2 * R))) =
        R * (2 * (N : ℝ) - (K : ℝ)) - ((N : ℝ) - (K : ℝ)) * ((N : ℝ) + (K : ℝ) + 1) := by
      field_simp [hR.ne']; ring
    rw [hL]; linarith
  linarith

/-- Incidence of a point `u ∈ ℕ × ℕ` on a horizontal-slope line `y = b * x + c` (`(b, c)`). -/
@[expose] def onHLine (ℓ : ℤ × ℤ) (u : ℕ × ℕ) : Prop :=
  (u.2 : ℤ) = ℓ.1 * (u.1 : ℤ) + ℓ.2

instance (ℓ : ℤ × ℤ) (u : ℕ × ℕ) : Decidable (onHLine ℓ u) :=
  inferInstanceAs (Decidable (_ = _))

/-- Incidence of a point `u ∈ ℕ × ℕ` on a vertical-slope line `x = a * y + d` (`(a, d)`). -/
@[expose] def onVLine (ℓ : ℤ × ℤ) (u : ℕ × ℕ) : Prop :=
  (u.1 : ℤ) = ℓ.1 * (u.2 : ℤ) + ℓ.2

instance (ℓ : ℤ × ℤ) (u : ℕ × ℕ) : Decidable (onVLine ℓ u) :=
  inferInstanceAs (Decidable (_ = _))

private theorem hline_box_card_le {L : ℕ} {ℓ : ℤ × ℤ} (_hb : ℓ.1 ≠ 0) :
    let Bℓ := (Finset.range L ×ˢ Finset.range L).filter (fun u ↦ onHLine ℓ u)
    1 ≤ Bℓ.card → ((Bℓ.card - 1 : ℕ) : ℝ) * (ℓ.1.natAbs : ℝ) ≤ (L - 1 : ℝ) := by
  classical
  intro Bℓ hpos
  have hne : Bℓ.Nonempty := Finset.card_pos.mp hpos
  set Xs : Finset ℕ := Bℓ.image Prod.fst
  have hXs_card : Xs.card = Bℓ.card := by
    refine Finset.card_image_of_injOn fun u hu v hv huv ↦ ?_
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    unfold onHLine at h1 h2
    have hy : u.2 = v.2 := by
      have : (u.2 : ℤ) = (v.2 : ℤ) := by rw [h1, h2, huv]
      exact_mod_cast this
    exact Prod.ext huv hy
  have hXs_ne : Xs.Nonempty := hne.image _
  set xmin := Xs.min' hXs_ne
  set xmax := Xs.max' hXs_ne
  have hsub : Xs ⊆ Finset.Icc xmin xmax := fun x hx ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le Xs x hx, Finset.le_max' Xs x hx⟩
  have hcard_le : Bℓ.card ≤ xmax - xmin + 1 := by
    rw [← hXs_card]
    have := Finset.card_le_card hsub
    rwa [Nat.card_Icc, show xmax + 1 - xmin = xmax - xmin + 1 by
      have := Finset.min'_le Xs xmax (Finset.max'_mem Xs hXs_ne); omega] at this
  obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.min'_mem Xs hXs_ne)
  obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp (Finset.max'_mem Xs hXs_ne)
  have hu_box := (Finset.mem_filter.mp hu).1
  have hv_box := (Finset.mem_filter.mp hv).1
  have hu_on := (Finset.mem_filter.mp hu).2
  have hv_on := (Finset.mem_filter.mp hv).2
  unfold onHLine at hu_on hv_on
  have hu2_lt : u.2 < L := Finset.mem_range.mp (Finset.mem_product.mp hu_box).2
  have hv2_lt : v.2 < L := Finset.mem_range.mp (Finset.mem_product.mp hv_box).2
  have hdiff_y : ((v.2 : ℤ) - (u.2 : ℤ)).natAbs ≤ L - 1 := by omega
  have hdiff_eq : (v.2 : ℤ) - (u.2 : ℤ) = ℓ.1 * ((v.1 : ℤ) - (u.1 : ℤ)) := by
    rw [hv_on, hu_on]; ring
  have hnat_mul : ℓ.1.natAbs * (xmax - xmin) ≤ L - 1 := by
    have hmin_le : xmin ≤ xmax := Finset.min'_le Xs xmax (Finset.max'_mem Xs hXs_ne)
    have hnat_abs : ((v.2 : ℤ) - (u.2 : ℤ)).natAbs = ℓ.1.natAbs * (xmax - xmin) := by
      rw [hdiff_eq, Int.natAbs_mul, hux, hvx]
      congr 1; omega
    omega
  have hnat_fin : (Bℓ.card - 1) * ℓ.1.natAbs ≤ L - 1 := by
    have h1 : Bℓ.card - 1 ≤ xmax - xmin := by omega
    calc (Bℓ.card - 1) * ℓ.1.natAbs ≤ (xmax - xmin) * ℓ.1.natAbs := Nat.mul_le_mul_right _ h1
      _ = ℓ.1.natAbs * (xmax - xmin) := mul_comm _ _
      _ ≤ L - 1 := hnat_mul
  have hL1 : 1 ≤ L := by omega
  have hr : (((Bℓ.card - 1) * ℓ.1.natAbs : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat_fin
  rw [Nat.cast_mul, Nat.cast_sub hL1, Nat.cast_one] at hr
  exact hr

/-- **Theorem B-4 (Arbitrary-Concurrency Integer-Slope Refutation):**
For EVERY `L ≥ 1`, EVERY pairwise-intersecting family `F` of integer-slope lines `y = b * x + c`
in `[0, L)^2` with arbitrary concurrency and point-packing weights `w ℓ ≥ 0`
(`∑_{ℓ ∋ u} w ℓ ≤ 1` for every `u ∈ [0, L)^2`),
`∑ ℓ ∈ F, w ℓ ≤ (√3 / 2) * √L + 7 / 4`. -/
theorem integer_slope_pairwise_weight_bound {L : ℕ} (hL : 1 ≤ L)
    {F : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hw_nn : ∀ ℓ ∈ F, 0 ≤ w ℓ)
    (hpack : ∀ u ∈ Finset.range L ×ˢ Finset.range L,
      ∑ ℓ ∈ F.filter (fun ℓ ↦ onHLine ℓ u), w ℓ ≤ 1)
    (hinter : ∀ ℓ₁ ∈ F, ∀ ℓ₂ ∈ F,
      ∃ u ∈ Finset.range L ×ˢ Finset.range L, onHLine ℓ₁ u ∧ onHLine ℓ₂ u) :
    ∑ ℓ ∈ F, w ℓ ≤ (Real.sqrt 3 / 2) * Real.sqrt (L : ℝ) + 7 / 4 := by
  classical
  -- Step 1: distinct lines in F have distinct slopes.
  have hslope_inj : Set.InjOn Prod.fst (F : Set (ℤ × ℤ)) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hbeq
    obtain ⟨u, _, h1, h2⟩ := hinter ℓ₁ hℓ₁ ℓ₂ hℓ₂
    unfold onHLine at h1 h2
    have hceq : ℓ₁.2 = ℓ₂.2 := by linarith [show ℓ₁.1 * (u.1 : ℤ) = ℓ₂.1 * (u.1 : ℤ) by rw [hbeq]]
    exact Prod.ext hbeq hceq
  -- Step 2: remove at most one line with weight > 1/2 (contributing ≤ 1).
  have hle1_each : ∀ ℓ ∈ F, w ℓ ≤ 1 := by
    intro ℓ hℓ
    obtain ⟨u, hu, hon, _⟩ := hinter ℓ hℓ ℓ hℓ
    have hmem : ℓ ∈ F.filter (fun ℓ' ↦ onHLine ℓ' u) := Finset.mem_filter.mpr ⟨hℓ, hon⟩
    exact (Finset.single_le_sum (fun ℓ' hℓ' ↦ hw_nn ℓ' (Finset.mem_filter.mp hℓ').1) hmem).trans
      (hpack u hu)
  have hat_most_one_heavy : (F.filter fun ℓ ↦ (1 / 2 : ℝ) < w ℓ).card ≤ 1 := by
    by_contra hgt
    obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hne⟩ := Finset.one_lt_card.mp
      (show 1 < (F.filter fun ℓ ↦ (1 / 2 : ℝ) < w ℓ).card by omega)
    have hℓ₁ := Finset.mem_filter.mp h₁
    have hℓ₂ := Finset.mem_filter.mp h₂
    obtain ⟨u, hu, hu1, hu2⟩ := hinter ℓ₁ hℓ₁.1 ℓ₂ hℓ₂.1
    have hpair_sub : ({ℓ₁, ℓ₂} : Finset (ℤ × ℤ)) ⊆ F.filter (fun ℓ ↦ onHLine ℓ u) := by
      intro ℓ hℓ
      rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
      · exact Finset.mem_filter.mpr ⟨hℓ₁.1, hu1⟩
      · rw [Finset.mem_singleton.mp hℓ']; exact Finset.mem_filter.mpr ⟨hℓ₂.1, hu2⟩
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
      (fun ℓ hℓ _ ↦ hw_nn ℓ (Finset.mem_filter.mp hℓ).1)
    rw [Finset.sum_pair hne] at hsum2
    linarith [hpack u hu, hℓ₁.2, hℓ₂.2]
  set F' := F.filter fun ℓ ↦ w ℓ ≤ 1 / 2
  set W' := ∑ ℓ ∈ F', w ℓ
  have hW_le : ∑ ℓ ∈ F, w ℓ ≤ W' + 1 := by
    have hsplit : ∑ ℓ ∈ F, w ℓ = W' + ∑ ℓ ∈ F.filter (fun ℓ ↦ (1 / 2 : ℝ) < w ℓ), w ℓ := by
      have := Finset.sum_filter_add_sum_filter_not F (fun ℓ ↦ w ℓ ≤ 1 / 2) w
      have hnot : (F.filter fun ℓ ↦ ¬ w ℓ ≤ 1 / 2) = F.filter fun ℓ ↦ (1 / 2 : ℝ) < w ℓ := by
        ext ℓ; simp [not_le]
      rw [hnot] at this; linarith
    have hheavy_le : ∑ ℓ ∈ F.filter (fun ℓ ↦ (1 / 2 : ℝ) < w ℓ), w ℓ ≤ 1 := by
      calc ∑ ℓ ∈ F.filter (fun ℓ ↦ (1 / 2 : ℝ) < w ℓ), w ℓ
          ≤ ∑ _ℓ ∈ F.filter (fun ℓ ↦ (1 / 2 : ℝ) < w ℓ), (1 : ℝ) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ hle1_each ℓ (Finset.mem_filter.mp hℓ).1
        _ = ((F.filter fun ℓ ↦ (1 / 2 : ℝ) < w ℓ).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hat_most_one_heavy
    linarith
  -- Small-W' base case: if W' ≤ 3/2, then W ≤ 5/2 < (√3/2)*√L + 7/4 for every L ≥ 1.
  by_cases hW'_sm : W' ≤ 3 / 2
  · have hrt3 : (3 / 4 : ℝ) ≤ Real.sqrt 3 / 2 := by
      have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
      linarith
    have hrtL : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hL)
    nlinarith
  push Not at hW'_sm
  have hW'1_pos : 0 < W' - 1 := by linarith
  -- L ≥ 2 is forced because W' > 3/2 > 1.
  have hL2 : 2 ≤ L := by
    by_contra hlt2
    have hL1 : L = 1 := by omega
    subst hL1
    have hall0 : F'.filter (fun ℓ ↦ onHLine ℓ (0, 0)) = F' := by
      refine Finset.filter_true_of_mem fun ℓ hℓ ↦ ?_
      obtain ⟨u, hu, hon, _⟩ :=
        hinter ℓ (Finset.mem_filter.mp hℓ).1 ℓ (Finset.mem_filter.mp hℓ).1
      rcases Finset.mem_product.mp hu with ⟨h1, h2⟩
      have hu0 : u = (0, 0) := Prod.ext (by have := Finset.mem_range.mp h1; omega)
        (by have := Finset.mem_range.mp h2; omega)
      rwa [← hu0]
    have hle1 : W' ≤ 1 := by
      calc W' = ∑ ℓ ∈ F'.filter (fun ℓ ↦ onHLine ℓ (0, 0)), w ℓ := by rw [hall0]
        _ ≤ ∑ ℓ ∈ F.filter (fun ℓ ↦ onHLine ℓ (0, 0)), w ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
              (fun ℓ hℓ _ ↦ hw_nn ℓ (Finset.mem_filter.mp hℓ).1)
        _ ≤ 1 := hpack (0, 0) (by simp)
    linarith
  set R : ℝ := ((L : ℝ) - 1) / (W' - 1)
  have hR_pos : 0 < R := by
    have : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
    dsimp only [R]; positivity
  -- Step 3: per-line weight bound w ℓ ≤ min(1/2, 1 - |b|/R) for every ℓ ∈ F' with b ≠ 0.
  have hline_w : ∀ ℓ ∈ F', ℓ.1 ≠ 0 →
      w ℓ ≤ min (1 / 2 : ℝ) (1 - (ℓ.1.natAbs : ℝ) / R) ∧ ℓ.1.natAbs ≤ ⌊R⌋₊ := by
    intro ℓ hℓ hb
    have hℓF : ℓ ∈ F := (Finset.mem_filter.mp hℓ).1
    have hw_half : w ℓ ≤ 1 / 2 := (Finset.mem_filter.mp hℓ).2
    set Bℓ := (Finset.range L ×ˢ Finset.range L).filter (fun u ↦ onHLine ℓ u)
    have hBℓ_pos : 1 ≤ Bℓ.card := by
      obtain ⟨u, hu, hon, _⟩ := hinter ℓ hℓF ℓ hℓF
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hon⟩⟩
    have hstep1 : W' - w ℓ ≤ (Bℓ.card : ℝ) * (1 - w ℓ) := by
      have hcov : F'.erase ℓ ⊆ Bℓ.biUnion fun u ↦ (F'.erase ℓ).filter (fun ℓ' ↦ onHLine ℓ' u) := by
        intro ℓ' hℓ'
        obtain ⟨u, hu, h1, h2⟩ := hinter ℓ hℓF ℓ'
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hℓ')).1
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h1⟩,
          Finset.mem_filter.mpr ⟨hℓ', h2⟩⟩
      have h1 : W' - w ℓ = ∑ ℓ' ∈ F'.erase ℓ, w ℓ' := (Finset.sum_erase_eq_sub hℓ).symm
      rw [h1]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcov
        (fun ℓ' hℓ' _ ↦ hw_nn ℓ' (Finset.mem_filter.mp (Finset.mem_of_mem_erase
          (Finset.mem_filter.mp (Finset.mem_biUnion.mp hℓ').choose_spec.2).1)).1)).trans ?_
      refine (sum_biUnion_le_sum
        (fun _ _ ℓ' hℓ' ↦ hw_nn ℓ' (Finset.mem_filter.mp (Finset.mem_of_mem_erase
          (Finset.mem_filter.mp hℓ').1)).1)).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hu_box := (Finset.mem_filter.mp hu).1
      have hu_on := (Finset.mem_filter.mp hu).2
      have hsub : insert ℓ ((F'.erase ℓ).filter fun ℓ' ↦ onHLine ℓ' u) ⊆
          F.filter (fun ℓ' ↦ onHLine ℓ' u) := by
        intro ℓ' hℓ'
        rcases Finset.mem_insert.mp hℓ' with rfl | hℓ''
        · exact Finset.mem_filter.mpr ⟨hℓF, hu_on⟩
        · exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hℓ'').1)).1,
             (Finset.mem_filter.mp hℓ'').2⟩
      have hnot : ℓ ∉ (F'.erase ℓ).filter (fun ℓ' ↦ onHLine ℓ' u) := by simp
      have hsum_ins := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun ℓ' hℓ' _ ↦ hw_nn ℓ' (Finset.mem_filter.mp hℓ').1)
      rw [Finset.sum_insert hnot] at hsum_ins
      linarith [hpack u hu_box]
    have hB_card := hline_box_card_le hb hBℓ_pos
    have hb_pos : (0 : ℝ) < (ℓ.1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
    have hB_le : (Bℓ.card : ℝ) ≤ ((L : ℝ) - 1) / (ℓ.1.natAbs : ℝ) + 1 := by
      have h1 : (Bℓ.card : ℝ) - 1 ≤ ((L : ℝ) - 1) / (ℓ.1.natAbs : ℝ) := by
        rw [le_div_iff₀ hb_pos,
          show (Bℓ.card : ℝ) - 1 = ((Bℓ.card - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hBℓ_pos, Nat.cast_one]]
        exact hB_card
      linarith
    have h1w_nn : 0 ≤ 1 - w ℓ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hB_le h1w_nn
    have hcancel : W' - 1 ≤ (((L : ℝ) - 1) / (ℓ.1.natAbs : ℝ)) * (1 - w ℓ) := by nlinarith
    have hw_bd : w ℓ ≤ 1 - (ℓ.1.natAbs : ℝ) / R := by
      have hR_eq : (ℓ.1.natAbs : ℝ) / R = (ℓ.1.natAbs : ℝ) * (W' - 1) / ((L : ℝ) - 1) := by
        dsimp only [R]; field_simp
      rw [hR_eq]
      have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
        have : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
        linarith
      have h2 : (ℓ.1.natAbs : ℝ) * (W' - 1) ≤ ((L : ℝ) - 1) * (1 - w ℓ) := by
        have := mul_le_mul_of_nonneg_left hcancel hb_pos.le
        field_simp [hb_pos.ne'] at this; linarith
      have h3 : (ℓ.1.natAbs : ℝ) * (W' - 1) / ((L : ℝ) - 1) ≤ 1 - w ℓ :=
        (div_le_iff₀ hL1_pos).mpr (by linarith)
      linarith
    have hb_le_R : (ℓ.1.natAbs : ℝ) ≤ R := by
      have hnn := hw_nn ℓ hℓF
      have h1 : (ℓ.1.natAbs : ℝ) / R ≤ 1 := by linarith
      have := (div_le_iff₀ hR_pos).mp h1; linarith
    exact ⟨le_min hw_half hw_bd, Nat.le_floor hb_le_R⟩
  -- Step 4: sum over b = 0, b > 0, and b < 0 using exact right-Riemann bound.
  set F0 := F'.filter fun ℓ ↦ ℓ.1 = 0
  set Fp := F'.filter fun ℓ ↦ 0 < ℓ.1
  set Fn := F'.filter fun ℓ ↦ ℓ.1 < 0
  have hpart_eq : W' = (∑ ℓ ∈ F0, w ℓ) + (∑ ℓ ∈ Fp, w ℓ) + (∑ ℓ ∈ Fn, w ℓ) := by
    have hdisj1 : Disjoint F0 Fp := Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj2 : Disjoint (F0 ∪ Fp) Fn := Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ by
      have h3 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
    have hunion : F' = (F0 ∪ Fp) ∪ Fn := by
      ext ℓ; simp only [F0, Fp, Fn, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hℓ
        rcases lt_trichotomy ℓ.1 0 with h | h | h
        · exact Or.inr ⟨hℓ, h⟩
        · exact Or.inl (Or.inl ⟨hℓ, h⟩)
        · exact Or.inl (Or.inr ⟨hℓ, h⟩)
      · rintro ((⟨hℓ, _⟩ | ⟨hℓ, _⟩) | ⟨hℓ, _⟩) <;> exact hℓ
    dsimp only [W']
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hF0_le : ∑ ℓ ∈ F0, w ℓ ≤ 1 / 2 := by
    have hcard0 : F0.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun ℓ₁ h₁ ℓ₂ h₂ ↦ hslope_inj
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
        (by rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2])
    calc ∑ ℓ ∈ F0, w ℓ ≤ ∑ _ℓ ∈ F0, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2
      _ = (F0.card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard0) (by norm_num)
      _ = 1 / 2 := one_mul _
  have hhalf_sum : ∀ S : Finset (ℤ × ℤ), S ⊆ F' →
      (∀ ℓ ∈ S, ℓ.1 ≠ 0) →
      (∀ ℓ₁ ∈ S, ∀ ℓ₂ ∈ S, ℓ₁.1.natAbs = ℓ₂.1.natAbs → ℓ₁ = ℓ₂) →
      ∑ ℓ ∈ S, w ℓ ≤ (3 / 8) * R := by
    intro S hSF hne0 hinj
    have hle1 : ∑ ℓ ∈ S, w ℓ ≤ ∑ ℓ ∈ S, min (1 / 2 : ℝ) (1 - (ℓ.1.natAbs : ℝ) / R) :=
      Finset.sum_le_sum fun ℓ hℓ ↦ (hline_w ℓ (hSF hℓ) (hne0 ℓ hℓ)).1
    have hmap : ∑ ℓ ∈ S, min (1 / 2 : ℝ) (1 - (ℓ.1.natAbs : ℝ) / R) =
        ∑ k ∈ S.image (fun ℓ ↦ ℓ.1.natAbs), min (1 / 2 : ℝ) (1 - (k : ℝ) / R) :=
      (Finset.sum_image (f := fun k : ℕ ↦ min (1 / 2 : ℝ) (1 - (k : ℝ) / R))
        (g := fun ℓ : ℤ × ℤ ↦ ℓ.1.natAbs)
        (fun ℓ₁ h₁ ℓ₂ h₂ h ↦ hinj ℓ₁ h₁ ℓ₂ h₂ h)).symm
    have hsub : S.image (fun ℓ ↦ ℓ.1.natAbs) ⊆ Finset.Icc 1 ⌊R⌋₊ := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨ℓ, hℓ, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (hne0 ℓ hℓ),
        (hline_w ℓ (hSF hℓ) (hne0 ℓ hℓ)).2⟩
    have hnonneg : ∀ k ∈ Finset.Icc 1 ⌊R⌋₊, 0 ≤ min (1 / 2 : ℝ) (1 - (k : ℝ) / R) := by
      intro k hk
      refine le_min (by norm_num) ?_
      have hkR : (k : ℝ) ≤ R :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le hR_pos.le)
      have hdiv : (k : ℝ) / R ≤ 1 := (div_le_one hR_pos).mpr hkR
      linarith
    exact (hle1.trans_eq hmap).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hnonneg k hk).trans
        (right_riemann_min_half_le hR_pos))
  have hFp_le : ∑ ℓ ∈ Fp, w ℓ ≤ (3 / 8) * R := hhalf_sum Fp (Finset.filter_subset _ _)
    (fun ℓ hℓ ↦ by have := (Finset.mem_filter.mp hℓ).2; omega)
    (fun ℓ₁ h₁ ℓ₂ h₂ habs ↦ hslope_inj
      (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
      (by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega))
  have hFn_le : ∑ ℓ ∈ Fn, w ℓ ≤ (3 / 8) * R := hhalf_sum Fn (Finset.filter_subset _ _)
    (fun ℓ hℓ ↦ by have := (Finset.mem_filter.mp hℓ).2; omega)
    (fun ℓ₁ h₁ ℓ₂ h₂ habs ↦ hslope_inj
      (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
      (by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega))
  have hW'_ineq : W' ≤ 1 / 2 + (3 / 4) * R := by linarith
  have hquad : (W' - 3 / 4) ^ 2 ≤ (3 / 4) * (L : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hW'_ineq hW'1_pos.le
    have hRmul : (1 / 2 + (3 / 4) * R) * (W' - 1) =
        (1 / 2) * (W' - 1) + (3 / 4) * ((L : ℝ) - 1) := by
      dsimp only [R]; field_simp [hW'1_pos.ne']
    rw [hRmul] at hmul
    nlinarith
  have hrt : W' - 3 / 4 ≤ (Real.sqrt 3 / 2) * Real.sqrt (L : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hquad
    rw [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ W' - 3 / 4),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  linarith

/-! ### 6. Theorem A1-PILWC-MIXED: Arbitrary-Concurrency Mixed Reciprocal Slopes -/

private theorem prim_line_diff_param {A B C : ℤ} (hprim : Int.gcd A B = 1)
    {x₁ y₁ x₂ y₂ : ℤ} (h1 : A * x₁ + B * y₁ = C) (h2 : A * x₂ + B * y₂ = C) :
    ∃ t : ℤ, x₂ - x₁ = t * B ∧ y₂ - y₁ = -t * A := by
  have heq : A * (x₂ - x₁) = -B * (y₂ - y₁) := by linarith
  by_cases hB0 : B = 0
  · subst hB0
    have hA1 : A.natAbs = 1 := by simpa using hprim
    have hA_sq : A * A = 1 := by
      rcases Int.natAbs_eq A with hA | hA <;> [rw [hA, hA1]; rw [hA, hA1]] <;> norm_num
    have hx : x₂ - x₁ = 0 := by
      have : A * (x₂ - x₁) = 0 := by simpa using heq
      exact (mul_eq_zero.mp this).resolve_left (by omega)
    refine ⟨-A * (y₂ - y₁), by simp [hx], ?_⟩
    calc y₂ - y₁ = 1 * (y₂ - y₁) := (one_mul _).symm
      _ = (A * A) * (y₂ - y₁) := by rw [hA_sq]
      _ = -(-A * (y₂ - y₁)) * A := by ring
  · have hcop : IsCoprime A B := Int.isCoprime_iff_gcd_eq_one.mpr hprim
    have hBdvd : B ∣ x₂ - x₁ := by
      have h1 : B ∣ A * (x₂ - x₁) := ⟨-(y₂ - y₁), by linarith⟩
      exact hcop.symm.dvd_of_dvd_mul_left h1
    obtain ⟨t, ht⟩ := hBdvd
    refine ⟨t, by rw [ht, mul_comm], ?_⟩
    have hmul : B * (y₂ - y₁ + t * A) = 0 := by
      have : A * (B * t) = -B * (y₂ - y₁) := by rwa [ht] at heq
      linarith
    have hz := (mul_eq_zero.mp hmul).resolve_left hB0
    linarith

/-- **Exact Triangle Lattice Linear Identity (`Theorem A1-PILWC-MIXED` Core):**
For any three primitive integer lines `Aᵢ x + Bᵢ y = Cᵢ` (`i = 1, 2, 3`, `gcd(Aᵢ, Bᵢ) = 1`) with
nonzero pairwise determinants `Dᵢⱼ = Aᵢ Bⱼ - Aⱼ Bᵢ ≠ 0`, non-concurrent determinant `E ≠ 0`, and
pairwise integer intersection points `P₁₂, P₂₃, P₃₁ ∈ [0, L)^2`,
`|D₂₃| * max(|A₁|, |B₁|) ≤ gcd(D₁₂, D₂₃, D₃₁) * (L - 1)`. -/
theorem triangle_lattice_linear_identity {L : ℕ}
    {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : ℤ} {P₁₂ P₂₃ P₃₁ : ℕ × ℕ}
    (hprim₁ : Int.gcd A₁ B₁ = 1) (hprim₂ : Int.gcd A₂ B₂ = 1) (hprim₃ : Int.gcd A₃ B₃ = 1)
    (hD₁₂ : A₁ * B₂ - A₂ * B₁ ≠ 0)
    (_hD₂₃ : A₂ * B₃ - A₃ * B₂ ≠ 0)
    (hD₃₁ : A₃ * B₁ - A₁ * B₃ ≠ 0)
    (hE : A₁ * (B₂ * C₃ - B₃ * C₂) - B₁ * (A₂ * C₃ - A₃ * C₂) +
      C₁ * (A₂ * B₃ - A₃ * B₂) ≠ 0)
    (hP₁₂_box : P₁₂ ∈ Finset.range L ×ˢ Finset.range L)
    (hP₃₁_box : P₃₁ ∈ Finset.range L ×ˢ Finset.range L)
    (h12_1 : A₁ * (P₁₂.1 : ℤ) + B₁ * (P₁₂.2 : ℤ) = C₁)
    (h12_2 : A₂ * (P₁₂.1 : ℤ) + B₂ * (P₁₂.2 : ℤ) = C₂)
    (h23_2 : A₂ * (P₂₃.1 : ℤ) + B₂ * (P₂₃.2 : ℤ) = C₂)
    (h23_3 : A₃ * (P₂₃.1 : ℤ) + B₃ * (P₂₃.2 : ℤ) = C₃)
    (h31_3 : A₃ * (P₃₁.1 : ℤ) + B₃ * (P₃₁.2 : ℤ) = C₃)
    (h31_1 : A₁ * (P₃₁.1 : ℤ) + B₁ * (P₃₁.2 : ℤ) = C₁) :
    (A₂ * B₃ - A₃ * B₂).natAbs * max A₁.natAbs B₁.natAbs ≤
      Int.gcd (A₁ * B₂ - A₂ * B₁)
        (Int.gcd (A₂ * B₃ - A₃ * B₂) (A₃ * B₁ - A₁ * B₃)) * (L - 1) := by
  set D₁₂ := A₁ * B₂ - A₂ * B₁
  set D₂₃ := A₂ * B₃ - A₃ * B₂
  set D₃₁ := A₃ * B₁ - A₁ * B₃
  set E := A₁ * (B₂ * C₃ - B₃ * C₂) - B₁ * (A₂ * C₃ - A₃ * C₂) + C₁ * (A₂ * B₃ - A₃ * B₂)
  obtain ⟨t₁, ht₁x, ht₁y⟩ := prim_line_diff_param hprim₁ h12_1 h31_1
  obtain ⟨t₂, ht₂x, ht₂y⟩ := prim_line_diff_param hprim₂ h23_2 h12_2
  obtain ⟨t₃, ht₃x, ht₃y⟩ := prim_line_diff_param hprim₃ h31_3 h23_3
  have heq1 : D₁₂ * D₃₁ * t₁ = E := by
    have hD31x : D₃₁ * (P₃₁.1 : ℤ) = B₁ * C₃ - B₃ * C₁ := by
      dsimp only [D₃₁]; linear_combination B₁ * h31_3 - B₃ * h31_1
    have hD31y : D₃₁ * (P₃₁.2 : ℤ) = A₃ * C₁ - A₁ * C₃ := by
      dsimp only [D₃₁]; linear_combination A₃ * h31_1 - A₁ * h31_3
    have hlin : -D₁₂ * t₁ = A₂ * (P₃₁.1 : ℤ) + B₂ * (P₃₁.2 : ℤ) - C₂ := by
      dsimp only [D₁₂]; linear_combination -A₂ * ht₁x - B₂ * ht₁y - h12_2
    dsimp only [E]
    linear_combination -D₃₁ * hlin - A₂ * hD31x - B₂ * hD31y
  have heq2 : D₂₃ * D₁₂ * t₂ = E := by
    have hD12x : D₁₂ * (P₁₂.1 : ℤ) = B₂ * C₁ - B₁ * C₂ := by
      dsimp only [D₁₂]; linear_combination B₂ * h12_1 - B₁ * h12_2
    have hD12y : D₁₂ * (P₁₂.2 : ℤ) = A₁ * C₂ - A₂ * C₁ := by
      dsimp only [D₁₂]; linear_combination A₁ * h12_2 - A₂ * h12_1
    have hlin : -D₂₃ * t₂ = A₃ * (P₁₂.1 : ℤ) + B₃ * (P₁₂.2 : ℤ) - C₃ := by
      dsimp only [D₂₃]; linear_combination -A₃ * ht₂x - B₃ * ht₂y - h23_3
    dsimp only [E]
    linear_combination -D₁₂ * hlin - A₃ * hD12x - B₃ * hD12y
  have heq3 : D₃₁ * D₂₃ * t₃ = E := by
    have hD23x : D₂₃ * (P₂₃.1 : ℤ) = B₃ * C₂ - B₂ * C₃ := by
      dsimp only [D₂₃]; linear_combination B₃ * h23_2 - B₂ * h23_3
    have hD23y : D₂₃ * (P₂₃.2 : ℤ) = A₂ * C₃ - A₃ * C₂ := by
      dsimp only [D₂₃]; linear_combination A₂ * h23_3 - A₃ * h23_2
    have hlin : -D₃₁ * t₃ = A₁ * (P₂₃.1 : ℤ) + B₁ * (P₂₃.2 : ℤ) - C₁ := by
      dsimp only [D₃₁]; linear_combination -A₁ * ht₃x - B₁ * ht₃y - h31_1
    dsimp only [E]
    linear_combination -D₂₃ * hlin - A₁ * hD23x - B₁ * hD23y
  set d₁ := D₁₂.natAbs
  set d₂ := D₂₃.natAbs
  set d₃ := D₃₁.natAbs
  set e := E.natAbs
  have hd₁_pos : 0 < d₁ := Int.natAbs_pos.mpr hD₁₂
  have hd₃_pos : 0 < d₃ := Int.natAbs_pos.mpr hD₃₁
  have he_pos : 0 < e := Int.natAbs_pos.mpr hE
  have hn1 : d₁ * d₃ * t₁.natAbs = e := by
    have := congrArg Int.natAbs heq1; simpa only [Int.natAbs_mul, d₁, d₃, e] using this
  have hn2 : d₂ * d₁ * t₂.natAbs = e := by
    have := congrArg Int.natAbs heq2; simpa only [Int.natAbs_mul, d₂, d₁, e] using this
  have hn3 : d₃ * d₂ * t₃.natAbs = e := by
    have := congrArg Int.natAbs heq3; simpa only [Int.natAbs_mul, d₃, d₂, e] using this
  have ht₁_pos : 0 < t₁.natAbs := by
    by_contra h0; have ht0 : t₁.natAbs = 0 := by omega
    rw [ht0, mul_zero] at hn1; omega
  have hd2_dvd_d3t : d₂ ∣ d₃ * t₁.natAbs := by
    refine ⟨t₂.natAbs, ?_⟩
    have hmul : d₁ * (d₃ * t₁.natAbs) = d₁ * (d₂ * t₂.natAbs) := by
      calc d₁ * (d₃ * t₁.natAbs) = d₁ * d₃ * t₁.natAbs := by ring
        _ = e := hn1
        _ = d₂ * d₁ * t₂.natAbs := hn2.symm
        _ = d₁ * (d₂ * t₂.natAbs) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd₁_pos hmul
  have hd2_dvd_d1t : d₂ ∣ d₁ * t₁.natAbs := by
    refine ⟨t₃.natAbs, ?_⟩
    have hmul : d₃ * (d₁ * t₁.natAbs) = d₃ * (d₂ * t₃.natAbs) := by
      calc d₃ * (d₁ * t₁.natAbs) = d₁ * d₃ * t₁.natAbs := by ring
        _ = e := hn1
        _ = d₃ * d₂ * t₃.natAbs := hn3.symm
        _ = d₃ * (d₂ * t₃.natAbs) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd₃_pos hmul
  have hd2_dvd_g : d₂ ∣ Nat.gcd d₁ (Nat.gcd d₂ d₃) * t₁.natAbs := by
    rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd hd2_dvd_d1t (Nat.dvd_gcd (dvd_mul_right d₂ _) hd2_dvd_d3t)
  have hg_pos : 0 < Nat.gcd d₁ (Nat.gcd d₂ d₃) :=
    Nat.gcd_pos_of_pos_left _ hd₁_pos
  have hd2_le : d₂ ≤ Nat.gcd d₁ (Nat.gcd d₂ d₃) * t₁.natAbs :=
    Nat.le_of_dvd (Nat.mul_pos hg_pos ht₁_pos) hd2_dvd_g
  have hgcd_eq : Int.gcd D₁₂ (Int.gcd D₂₃ D₃₁) = Nat.gcd d₁ (Nat.gcd d₂ d₃) := by
    simp only [Int.gcd, Int.natAbs_natCast, d₁, d₂, d₃]
  rw [hgcd_eq]
  have hx1 := Finset.mem_range.mp (Finset.mem_product.mp hP₁₂_box).1
  have hy1 := Finset.mem_range.mp (Finset.mem_product.mp hP₁₂_box).2
  have hx3 := Finset.mem_range.mp (Finset.mem_product.mp hP₃₁_box).1
  have hy3 := Finset.mem_range.mp (Finset.mem_product.mp hP₃₁_box).2
  have hdx : t₁.natAbs * B₁.natAbs ≤ L - 1 := by
    have h1 : ((P₃₁.1 : ℤ) - (P₁₂.1 : ℤ)).natAbs = t₁.natAbs * B₁.natAbs := by
      rw [ht₁x, Int.natAbs_mul]
    omega
  have hdy : t₁.natAbs * A₁.natAbs ≤ L - 1 := by
    have h1 : ((P₃₁.2 : ℤ) - (P₁₂.2 : ℤ)).natAbs = t₁.natAbs * A₁.natAbs := by
      rw [ht₁y, Int.natAbs_mul, Int.natAbs_neg]
    omega
  have hmax_le : t₁.natAbs * max A₁.natAbs B₁.natAbs ≤ L - 1 := by
    rcases le_total A₁.natAbs B₁.natAbs with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  calc d₂ * max A₁.natAbs B₁.natAbs
      ≤ (Nat.gcd d₁ (Nat.gcd d₂ d₃) * t₁.natAbs) * max A₁.natAbs B₁.natAbs :=
        Nat.mul_le_mul_right _ hd2_le
    _ = Nat.gcd d₁ (Nat.gcd d₂ d₃) * (t₁.natAbs * max A₁.natAbs B₁.natAbs) := by ring
    _ ≤ Nat.gcd d₁ (Nat.gcd d₂ d₃) * (L - 1) := Nat.mul_le_mul_left _ hmax_le

private theorem fin_order_pigeonhole_gap {m : ℕ} (hm : 2 ≤ m) {e : Fin m ↪o ℕ} {G : ℕ}
    (hspan : e ⟨m - 1, by omega⟩ - e ⟨0, by omega⟩ < (G + 1) * (m - 1)) :
    ∃ j : ℕ, ∃ hj : j + 1 < m,
      1 ≤ e ⟨j + 1, hj⟩ - e ⟨j, by omega⟩ ∧ e ⟨j + 1, hj⟩ - e ⟨j, by omega⟩ ≤ G := by
  by_contra hnone
  push Not at hnone
  have hstep : ∀ k : ℕ, (hk : k < m) → e ⟨0, by omega⟩ + (G + 1) * k ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ :=
        e.strictMono (Fin.lt_def.mpr (by dsimp; omega))
      have hge := hnone k hk (by omega)
      have : e ⟨k, by omega⟩ + (G + 1) ≤ e ⟨k + 1, hk⟩ := by omega
      have hmul : (G + 1) * (k + 1) = (G + 1) * k + (G + 1) := by ring
      omega
  have hlast := hstep (m - 1) (by omega)
  omega

/-- Symmetric core of `Theorem A1-PILWC-MIXED`: if `L ≥ 10000`, `L_H` (`y = b x + c`) and `L_V`
(`x = a y + d`, `|a| ≠ 1`) pairwise intersect in `[0, L)^2`, all weights lie in `[0, 1 / 2]`,
`W_H + W_V ≥ (4 / 5) * √L - 1`, and `W_H ≥ (W_H + W_V) / 2`, then `W_V ≤ 226`. -/
private theorem mixed_reciprocal_small_side_le {L : ℕ} (hL : 10000 ≤ L)
    {L_H L_V : Finset (ℤ × ℤ)} {w_H w_V : ℤ × ℤ → ℝ}
    (hwH : ∀ ℓ ∈ L_H, 0 ≤ w_H ℓ ∧ w_H ℓ ≤ 1 / 2)
    (hwV : ∀ ℓ ∈ L_V, 0 ≤ w_V ℓ ∧ w_V ℓ ≤ 1 / 2)
    (hpack : ∀ u ∈ Finset.range L ×ˢ Finset.range L,
      (∑ ℓ ∈ L_H.filter (fun ℓ ↦ onHLine ℓ u), w_H ℓ) +
      (∑ ℓ ∈ L_V.filter (fun ℓ ↦ onVLine ℓ u), w_V ℓ) ≤ 1)
    (hHH : ∀ ℓ₁ ∈ L_H, ∀ ℓ₂ ∈ L_H,
      ∃ u ∈ Finset.range L ×ˢ Finset.range L, onHLine ℓ₁ u ∧ onHLine ℓ₂ u)
    (hVV : ∀ ℓ₁ ∈ L_V, ∀ ℓ₂ ∈ L_V,
      ∃ u ∈ Finset.range L ×ˢ Finset.range L, onVLine ℓ₁ u ∧ onVLine ℓ₂ u)
    (hHV : ∀ ℓ₁ ∈ L_H, ∀ ℓ₂ ∈ L_V,
      ∃ u ∈ Finset.range L ×ˢ Finset.range L, onHLine ℓ₁ u ∧ onVLine ℓ₂ u)
    (hW_tot : (4 / 5 : ℝ) * Real.sqrt (L : ℝ) - 1 ≤ (∑ ℓ ∈ L_H, w_H ℓ) + (∑ ℓ ∈ L_V, w_V ℓ))
    (hH_dom : ((∑ ℓ ∈ L_H, w_H ℓ) + (∑ ℓ ∈ L_V, w_V ℓ)) / 2 ≤ ∑ ℓ ∈ L_H, w_H ℓ) :
    ∑ ℓ ∈ L_V, w_V ℓ ≤ 226 := by
  classical
  set W_H := ∑ ℓ ∈ L_H, w_H ℓ
  set W_V := ∑ ℓ ∈ L_V, w_V ℓ
  set W := W_H + W_V
  have hrtL : (100 : ℝ) ≤ Real.sqrt (L : ℝ) := by
    have : (100 : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast (by omega : 10000 ≤ L)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_le_sqrt this
  have hrtL_pos : 0 < Real.sqrt (L : ℝ) := by linarith
  have hL_eq : (L : ℝ) = Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg L)).symm
  have hW_lo : (4 / 5 : ℝ) * Real.sqrt (L : ℝ) - 1 ≤ W := hW_tot
  have hW1_pos : (39 / 50 : ℝ) * Real.sqrt (L : ℝ) ≤ W - 1 := by linarith
  have hWH_lo : (2 / 5 : ℝ) * Real.sqrt (L : ℝ) - 1 / 2 ≤ W_H := by linarith
  -- Slope injectivity on L_H and L_V.
  have hH_inj : Set.InjOn Prod.fst (L_H : Set (ℤ × ℤ)) := fun ℓ₁ h₁ ℓ₂ h₂ hbeq ↦ by
    obtain ⟨u, _, hu1, hu2⟩ := hHH ℓ₁ h₁ ℓ₂ h₂
    unfold onHLine at hu1 hu2
    exact Prod.ext hbeq (by linarith [show ℓ₁.1 * (u.1 : ℤ) = ℓ₂.1 * (u.1 : ℤ) by rw [hbeq]])
  -- Every ℓ ∈ L_H with ℓ.1 ≠ 0 has |ℓ.1| ≤ R := (L - 1) / (W - 1) ≤ (50 / 39) * √L.
  set R : ℝ := ((L : ℝ) - 1) / (W - 1)
  have hR_le : R ≤ (50 / 39 : ℝ) * Real.sqrt (L : ℝ) := by
    dsimp only [R]
    rw [div_le_iff₀ (by linarith : 0 < W - 1)]
    have h1 : (L : ℝ) - 1 ≤ (L : ℝ) := by linarith
    have h2 : (L : ℝ) ≤
        (50 / 39 : ℝ) * Real.sqrt (L : ℝ) * ((39 / 50 : ℝ) * Real.sqrt (L : ℝ)) := by
      calc (L : ℝ) = Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) := hL_eq
        _ = (50 / 39 : ℝ) * Real.sqrt (L : ℝ) * ((39 / 50 : ℝ) * Real.sqrt (L : ℝ)) := by ring
        _ ≤ _ := le_rfl
    have h3 : (50 / 39 : ℝ) * Real.sqrt (L : ℝ) * ((39 / 50 : ℝ) * Real.sqrt (L : ℝ)) ≤
        (50 / 39 : ℝ) * Real.sqrt (L : ℝ) * (W - 1) :=
      mul_le_mul_of_nonneg_left hW1_pos (by positivity)
    linarith
  have hH_slope_le : ∀ ℓ ∈ L_H, ℓ.1 ≠ 0 → (ℓ.1.natAbs : ℝ) ≤ R := by
    intro ℓ hℓ hb
    set Bℓ := (Finset.range L ×ˢ Finset.range L).filter (fun u ↦ onHLine ℓ u)
    have hBℓ_pos : 1 ≤ Bℓ.card := by
      obtain ⟨u, hu, hon, _⟩ := hHH ℓ hℓ ℓ hℓ
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hon⟩⟩
    have hstep : W - w_H ℓ ≤ (Bℓ.card : ℝ) * (1 - w_H ℓ) := by
      have hcovH : L_H.erase ℓ ⊆
          Bℓ.biUnion fun u ↦ (L_H.erase ℓ).filter (fun ℓ' ↦ onHLine ℓ' u) := by
        intro ℓ' hℓ'
        obtain ⟨u, hu, h1, h2⟩ := hHH ℓ hℓ ℓ' (Finset.mem_of_mem_erase hℓ')
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h1⟩,
          Finset.mem_filter.mpr ⟨hℓ', h2⟩⟩
      have hcovV : L_V ⊆ Bℓ.biUnion fun u ↦ L_V.filter (fun ℓ' ↦ onVLine ℓ' u) := by
        intro ℓ' hℓ'
        obtain ⟨u, hu, h1, h2⟩ := hHV ℓ hℓ ℓ' hℓ'
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h1⟩,
          Finset.mem_filter.mpr ⟨hℓ', h2⟩⟩
      have hHsum : W_H - w_H ℓ ≤
          ∑ u ∈ Bℓ, ∑ ℓ' ∈ (L_H.erase ℓ).filter (fun ℓ' ↦ onHLine ℓ' u), w_H ℓ' := by
        rw [← Finset.sum_erase_eq_sub hℓ]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hcovH fun ℓ' hℓ' _ ↦
          (hwH ℓ' (Finset.mem_of_mem_erase
            (Finset.mem_filter.mp (Finset.mem_biUnion.mp hℓ').choose_spec.2).1)).1).trans
          (sum_biUnion_le_sum fun _ _ ℓ' hℓ' ↦
            (hwH ℓ' (Finset.mem_of_mem_erase (Finset.mem_filter.mp hℓ').1)).1)
      have hVsum : W_V ≤ ∑ u ∈ Bℓ, ∑ ℓ' ∈ L_V.filter (fun ℓ' ↦ onVLine ℓ' u), w_V ℓ' :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcovV fun ℓ' hℓ' _ ↦
          (hwV ℓ' (Finset.mem_filter.mp (Finset.mem_biUnion.mp hℓ').choose_spec.2).1).1).trans
          (sum_biUnion_le_sum fun _ _ ℓ' hℓ' ↦
            (hwV ℓ' (Finset.mem_filter.mp hℓ').1).1)
      have hcomb : W - w_H ℓ ≤ ∑ u ∈ Bℓ,
          ((∑ ℓ' ∈ (L_H.erase ℓ).filter (fun ℓ' ↦ onHLine ℓ' u), w_H ℓ') +
           (∑ ℓ' ∈ L_V.filter (fun ℓ' ↦ onVLine ℓ' u), w_V ℓ')) := by
        rw [Finset.sum_add_distrib]; dsimp only [W]; linarith
      refine hcomb.trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hu_box := (Finset.mem_filter.mp hu).1
      have hu_on := (Finset.mem_filter.mp hu).2
      have hsub : insert ℓ ((L_H.erase ℓ).filter fun ℓ' ↦ onHLine ℓ' u) ⊆
          L_H.filter (fun ℓ' ↦ onHLine ℓ' u) := by
        intro ℓ' hℓ'
        rcases Finset.mem_insert.mp hℓ' with rfl | hℓ''
        · exact Finset.mem_filter.mpr ⟨hℓ, hu_on⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hℓ'').1,
             (Finset.mem_filter.mp hℓ'').2⟩
      have hnot : ℓ ∉ (L_H.erase ℓ).filter (fun ℓ' ↦ onHLine ℓ' u) := by simp
      have hsum_ins := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun ℓ' hℓ' _ ↦ (hwH ℓ' (Finset.mem_filter.mp hℓ').1).1)
      rw [Finset.sum_insert hnot] at hsum_ins
      linarith [hpack u hu_box]
    have hB_card := hline_box_card_le hb hBℓ_pos
    have hb_pos : (0 : ℝ) < (ℓ.1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
    have hB_le : (Bℓ.card : ℝ) ≤ ((L : ℝ) - 1) / (ℓ.1.natAbs : ℝ) + 1 := by
      have h1 : (Bℓ.card : ℝ) - 1 ≤ ((L : ℝ) - 1) / (ℓ.1.natAbs : ℝ) := by
        rw [le_div_iff₀ hb_pos,
          show (Bℓ.card : ℝ) - 1 = ((Bℓ.card - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hBℓ_pos, Nat.cast_one]]
        exact hB_card
      linarith
    have h1w_nn : 0 ≤ 1 - w_H ℓ := by linarith [(hwH ℓ hℓ).2]
    have hmul := mul_le_mul_of_nonneg_right hB_le h1w_nn
    have hcancel : W - 1 ≤ (((L : ℝ) - 1) / (ℓ.1.natAbs : ℝ)) * (1 - w_H ℓ) := by nlinarith
    have hle1 : 1 - w_H ℓ ≤ 1 := by linarith [(hwH ℓ hℓ).1]
    have hbound : W - 1 ≤ ((L : ℝ) - 1) / (ℓ.1.natAbs : ℝ) := by
      have hL1_nn : (0 : ℝ) ≤ (L : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        linarith
      have : (((L : ℝ) - 1) / (ℓ.1.natAbs : ℝ)) * (1 - w_H ℓ) ≤
          (((L : ℝ) - 1) / (ℓ.1.natAbs : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hle1 (div_nonneg hL1_nn hb_pos.le)
      linarith
    dsimp only [R]
    rw [le_div_iff₀ (by linarith : 0 < W - 1)]
    have := (le_div_iff₀ hb_pos).mp hbound; linarith
  -- Drop small-slope lines |b| ≤ T := ⌊W_H / 2⌋₊ - 1 to get S_H with |S_H| ≥ W_H + 1.
  set T : ℕ := ⌊W_H / 2⌋₊ - 1
  have hT_ge18 : 18 ≤ T := by
    have : 19 ≤ ⌊W_H / 2⌋₊ := Nat.le_floor (by linarith)
    omega
  have hT1_lo : (18 / 100 : ℝ) * Real.sqrt (L : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
    have h1 : T + 1 = ⌊W_H / 2⌋₊ := by omega
    rw [h1]
    have h2 : W_H / 2 - 1 < (⌊W_H / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (W_H / 2)]
    linarith
  set S_H := L_H.filter fun ℓ ↦ T + 1 ≤ ℓ.1.natAbs
  have hS_H_card : W_H + 1 ≤ (S_H.card : ℝ) := by
    set S_sm := L_H.filter fun ℓ ↦ ¬ T + 1 ≤ ℓ.1.natAbs
    have hsm_card : S_sm.card ≤ 2 * T + 1 := by
      have hinj_sm : Set.InjOn Prod.fst (S_sm : Set (ℤ × ℤ)) :=
        hH_inj.mono (Finset.filter_subset _ _)
      rw [← Finset.card_image_of_injOn hinj_sm]
      have hsub : S_sm.image Prod.fst ⊆ Finset.Icc (-(T : ℤ)) (T : ℤ) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨ℓ, hℓ, rfl⟩
        have hlt : ℓ.1.natAbs ≤ T := by have := (Finset.mem_filter.mp hℓ).2; omega
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hc := Finset.card_le_card hsub
      rw [Int.card_Icc] at hc; omega
    have hsm_w : ∑ ℓ ∈ S_sm, w_H ℓ ≤ (W_H - 1) / 2 := by
      have h1 : ∑ ℓ ∈ S_sm, w_H ℓ ≤ (S_sm.card : ℝ) * (1 / 2 : ℝ) := by
        calc ∑ ℓ ∈ S_sm, w_H ℓ ≤ ∑ _ℓ ∈ S_sm, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun ℓ hℓ ↦ (hwH ℓ (Finset.mem_filter.mp hℓ).1).2
          _ = (S_sm.card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hT_le : (T : ℝ) ≤ W_H / 2 - 1 := by
        have h1 : (⌊W_H / 2⌋₊ : ℝ) ≤ W_H / 2 := Nat.floor_le (by linarith)
        have h2 : (T : ℝ) = (⌊W_H / 2⌋₊ : ℝ) - 1 := by
          dsimp only [T]; rw [Nat.cast_sub (by omega : 1 ≤ ⌊W_H / 2⌋₊), Nat.cast_one]
        linarith
      have hcard_r : (S_sm.card : ℝ) ≤ 2 * (T : ℝ) + 1 := by exact_mod_cast hsm_card
      linarith
    have hS_H_w : (W_H + 1) / 2 ≤ ∑ ℓ ∈ S_H, w_H ℓ := by
      have hsplit := Finset.sum_filter_add_sum_filter_not L_H (fun ℓ ↦ T + 1 ≤ ℓ.1.natAbs) w_H
      dsimp only [S_H, S_sm, W_H] at *; linarith
    have hS_H_ub : ∑ ℓ ∈ S_H, w_H ℓ ≤ (S_H.card : ℝ) * (1 / 2 : ℝ) := by
      calc ∑ ℓ ∈ S_H, w_H ℓ ≤ ∑ _ℓ ∈ S_H, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ (hwH ℓ (Finset.mem_filter.mp hℓ).1).2
        _ = (S_H.card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  -- Pigeonhole on sign of slope in S_H, then gap ≤ 7.
  set Sp := S_H.filter fun ℓ ↦ 0 < ℓ.1
  set Sn := S_H.filter fun ℓ ↦ ℓ.1 < 0
  have hpn_card : S_H.card = Sp.card + Sn.card := by
    have hdisj : Disjoint Sp Sn := Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : S_H = Sp ∪ Sn := by
      ext ℓ; simp only [Sp, Sn, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hℓ
        have hne : ℓ.1 ≠ 0 := by have := (Finset.mem_filter.mp hℓ).2; omega
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hℓ, h⟩
        · exact Or.inl ⟨hℓ, h⟩
      · rintro (⟨hℓ, _⟩ | ⟨hℓ, _⟩) <;> exact hℓ
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hex_pair : ∃ ℓ₁ ∈ S_H, ∃ ℓ₂ ∈ S_H,
      1 ≤ (ℓ₁.1 - ℓ₂.1).natAbs ∧ (ℓ₁.1 - ℓ₂.1).natAbs ≤ 7 := by
    have hside : ∀ S : Finset (ℤ × ℤ), S ⊆ S_H →
        (∀ ℓ₁ ∈ S, ∀ ℓ₂ ∈ S, ℓ₁.1.natAbs = ℓ₂.1.natAbs → ℓ₁ = ℓ₂) →
        (∀ ℓ₁ ∈ S, ∀ ℓ₂ ∈ S, (ℓ₁.1 - ℓ₂.1).natAbs =
          if ℓ₂.1.natAbs ≤ ℓ₁.1.natAbs then ℓ₁.1.natAbs - ℓ₂.1.natAbs
          else ℓ₂.1.natAbs - ℓ₁.1.natAbs) →
        S_H.card ≤ 2 * S.card →
        ∃ ℓ₁ ∈ S_H, ∃ ℓ₂ ∈ S_H,
          1 ≤ (ℓ₁.1 - ℓ₂.1).natAbs ∧ (ℓ₁.1 - ℓ₂.1).natAbs ≤ 7 := by
      intro S hSS hinj habs_diff hbig
      set A : Finset ℕ := S.image fun ℓ ↦ ℓ.1.natAbs
      have hA_card : A.card = S.card := Finset.card_image_of_injOn fun ℓ₁ h₁ ℓ₂ h₂ h ↦
        hinj ℓ₁ h₁ ℓ₂ h₂ h
      have hS_lo : (W_H + 1) / 2 ≤ (A.card : ℝ) := by
        rw [hA_card]; have : (S_H.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hbig
        linarith
      have hA_ge2 : 2 ≤ A.card := by
        have : (2 : ℝ) ≤ (A.card : ℝ) := by linarith
        exact_mod_cast this
      let e : Fin A.card ↪o ℕ := A.orderEmbOfFin rfl
      have hlast_le : (e ⟨A.card - 1, by omega⟩ : ℝ) ≤ R := by
        have hmem := Finset.orderEmbOfFin_mem A rfl ⟨A.card - 1, by omega⟩
        rcases Finset.mem_image.mp hmem with ⟨ℓ, hℓ, heq⟩
        rw [← heq]
        have hℓS := Finset.mem_filter.mp (hSS hℓ)
        exact hH_slope_le ℓ hℓS.1 (by omega)
      have hspan_lt : e ⟨A.card - 1, by omega⟩ - e ⟨0, by omega⟩ < (7 + 1) * (A.card - 1) := by
        have h1 : (A.card - 1 : ℕ) * (8 : ℝ) > R := by
          rw [Nat.cast_sub (by omega : 1 ≤ A.card), Nat.cast_one]
          nlinarith
        have h2 : ((e ⟨A.card - 1, by omega⟩ - e ⟨0, by omega⟩ : ℕ) : ℝ) <
            (((7 + 1) * (A.card - 1) : ℕ) : ℝ) := by
          have hle_last : ((e ⟨A.card - 1, by omega⟩ - e ⟨0, by omega⟩ : ℕ) : ℝ) ≤
              (e ⟨A.card - 1, by omega⟩ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          have hr : (((7 + 1) * (A.card - 1) : ℕ) : ℝ) = ((A.card - 1 : ℕ) : ℝ) * 8 := by
            push_cast; ring
          rw [hr]; linarith
        exact_mod_cast h2
      obtain ⟨j, hj, hge1, hle7⟩ := fin_order_pigeonhole_gap hA_ge2 (G := 7) hspan_lt
      obtain ⟨ℓ₁, hℓ₁, he₁⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem A rfl ⟨j + 1, hj⟩)
      obtain ⟨ℓ₂, hℓ₂, he₂⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem A rfl ⟨j, by omega⟩)
      have hle_abs : ℓ₂.1.natAbs ≤ ℓ₁.1.natAbs := by
        rw [he₁, he₂]; exact (e.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
      have hd_eq : (ℓ₁.1 - ℓ₂.1).natAbs = e ⟨j + 1, hj⟩ - e ⟨j, by omega⟩ := by
        rw [habs_diff ℓ₁ hℓ₁ ℓ₂ hℓ₂]
        split_ifs
        rw [he₁, he₂]
      exact ⟨ℓ₁, hSS hℓ₁, ℓ₂, hSS hℓ₂, by omega, by omega⟩
    by_cases hcmp : Sn.card ≤ Sp.card
    · exact hside Sp (Finset.filter_subset _ _)
        (fun ℓ₁ h₁ ℓ₂ h₂ habs ↦ hH_inj (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
          (by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega))
        (fun ℓ₁ h₁ ℓ₂ h₂ ↦ by
          have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
          split_ifs <;> omega)
        (by omega)
    · exact hside Sn (Finset.filter_subset _ _)
        (fun ℓ₁ h₁ ℓ₂ h₂ habs ↦ hH_inj (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
          (by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega))
        (fun ℓ₁ h₁ ℓ₂ h₂ ↦ by
          have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
          split_ifs <;> omega)
        (by omega)
  -- Now prove W_V ≤ 226 by contradiction using triangle_lattice_linear_identity.
  by_contra hWV_big
  push Not at hWV_big
  obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hdiff1, hdiff7⟩ := hex_pair
  have hℓ₁H : ℓ₁ ∈ L_H := (Finset.mem_filter.mp hℓ₁).1
  have hℓ₂H : ℓ₂ ∈ L_H := (Finset.mem_filter.mp hℓ₂).1
  have hb₁_lo : (18 / 100 : ℝ) * Real.sqrt (L : ℝ) ≤ (ℓ₁.1.natAbs : ℝ) :=
    hT1_lo.trans (Nat.cast_le.mpr (Finset.mem_filter.mp hℓ₁).2)
  have hb₂_lo : (18 / 100 : ℝ) * Real.sqrt (L : ℝ) ≤ (ℓ₂.1.natAbs : ℝ) :=
    hT1_lo.trans (Nat.cast_le.mpr (Finset.mem_filter.mp hℓ₂).2)
  obtain ⟨P₁₂, hP₁₂_box, hP₁₂_1, hP₁₂_2⟩ := hHH ℓ₁ hℓ₁H ℓ₂ hℓ₂H
  -- Surviving line ℓ₃ ∈ L_V with |a| ≥ 225 and P₁₂ ∉ ℓ₃.
  set V_good := L_V.filter fun ℓ ↦ ¬ onVLine ℓ P₁₂ ∧ 225 ≤ ℓ.1.natAbs
  have hV_inj : Set.InjOn Prod.fst (L_V : Set (ℤ × ℤ)) := fun v₁ hv₁ v₂ hv₂ haeq ↦ by
    obtain ⟨u, _, hu1, hu2⟩ := hVV v₁ hv₁ v₂ hv₂
    unfold onVLine at hu1 hu2
    exact Prod.ext haeq (by linarith [show v₁.1 * (u.2 : ℤ) = v₂.1 * (u.2 : ℤ) by rw [haeq]])
  have hVgood_ne : V_good.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    set V_pt := L_V.filter fun ℓ ↦ onVLine ℓ P₁₂
    set V_sm := L_V.filter fun ℓ ↦ ℓ.1.natAbs < 225
    have hcovV : L_V ⊆ V_pt ∪ V_sm := by
      intro ℓ hℓ
      by_cases hp : onVLine ℓ P₁₂
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hℓ, hp⟩)
      · by_cases hs : ℓ.1.natAbs < 225
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, hs⟩)
        · have hmem : ℓ ∈ V_good := Finset.mem_filter.mpr ⟨hℓ, hp, by omega⟩
          rw [hemp] at hmem; exact (Finset.notMem_empty _ hmem).elim
    have hVpt_w : ∑ ℓ ∈ V_pt, w_V ℓ ≤ 1 := by
      have hH_nn : 0 ≤ ∑ ℓ ∈ L_H.filter (fun ℓ ↦ onHLine ℓ P₁₂), w_H ℓ :=
        Finset.sum_nonneg fun ℓ hℓ ↦ (hwH ℓ (Finset.mem_filter.mp hℓ).1).1
      linarith [hpack P₁₂ hP₁₂_box]
    have hVsm_card : V_sm.card ≤ 449 := by
      have hinj_sm : Set.InjOn Prod.fst (V_sm : Set (ℤ × ℤ)) :=
        hV_inj.mono (Finset.filter_subset _ _)
      rw [← Finset.card_image_of_injOn hinj_sm]
      have hsub : V_sm.image Prod.fst ⊆ Finset.Icc (-224 : ℤ) 224 := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨ℓ, hℓ, rfl⟩
        have hlt := (Finset.mem_filter.mp hℓ).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hc := Finset.card_le_card hsub
      rw [Int.card_Icc] at hc; omega
    have hVsm_w : ∑ ℓ ∈ V_sm, w_V ℓ ≤ 449 / 2 := by
      calc ∑ ℓ ∈ V_sm, w_V ℓ ≤ ∑ _ℓ ∈ V_sm, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ (hwV ℓ (Finset.mem_filter.mp hℓ).1).2
        _ = (V_sm.card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 449 * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hVsm_card) (by norm_num)
        _ = 449 / 2 := by ring
    have hWV_le : W_V ≤ (∑ ℓ ∈ V_pt, w_V ℓ) + ∑ ℓ ∈ V_sm, w_V ℓ := by
      have h1 : W_V ≤ ∑ ℓ ∈ V_pt ∪ V_sm, w_V ℓ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcovV fun ℓ hℓ _ ↦ by
          rcases Finset.mem_union.mp hℓ with h | h <;>
            exact (hwV ℓ (Finset.mem_filter.mp h).1).1
      have h2 := Finset.sum_union_inter (s₁ := V_pt) (s₂ := V_sm) (f := w_V)
      have h3 : 0 ≤ ∑ ℓ ∈ V_pt ∩ V_sm, w_V ℓ :=
        Finset.sum_nonneg fun ℓ hℓ ↦ (hwV ℓ (Finset.mem_filter.mp (Finset.mem_inter.mp hℓ).1).1).1
      linarith
    linarith
  obtain ⟨ℓ₃, hℓ₃⟩ := hVgood_ne
  rcases Finset.mem_filter.mp hℓ₃ with ⟨hℓ₃V, hnot_on, ha_ge⟩
  obtain ⟨P₂₃, _, hP₂₃_2, hP₂₃_3⟩ := hHV ℓ₂ hℓ₂H ℓ₃ hℓ₃V
  obtain ⟨P₃₁, hP₃₁_box, hP₃₁_1, hP₃₁_3⟩ := hHV ℓ₁ hℓ₁H ℓ₃ hℓ₃V
  -- Apply triangle_lattice_linear_identity to (b₁, -1, -c₁), (b₂, -1, -c₂), (-1, a, -d).
  have hprim1 : Int.gcd ℓ₁.1 (-1) = 1 := by simp
  have hprim2 : Int.gcd ℓ₂.1 (-1) = 1 := by simp
  have hprim3 : Int.gcd (-1) ℓ₃.1 = 1 := by simp
  have hD₁₂_eq : ℓ₁.1 * (-1) - ℓ₂.1 * (-1) = ℓ₂.1 - ℓ₁.1 := by ring
  have hD₁₂_ne : ℓ₁.1 * (-1) - ℓ₂.1 * (-1) ≠ 0 := by
    rw [hD₁₂_eq]; intro h0; have : ℓ₁.1 - ℓ₂.1 = 0 := by omega
    rw [this] at hdiff1; simp at hdiff1
  have hab₂_big : (40 : ℝ) * Real.sqrt (L : ℝ) + 1 ≤ ((ℓ₃.1 * ℓ₂.1).natAbs : ℝ) := by
    rw [Int.natAbs_mul, Nat.cast_mul]
    have ha_r : (225 : ℝ) ≤ (ℓ₃.1.natAbs : ℝ) := by exact_mod_cast ha_ge
    nlinarith
  have hab₁_big : (40 : ℝ) * Real.sqrt (L : ℝ) + 1 ≤ ((ℓ₃.1 * ℓ₁.1).natAbs : ℝ) := by
    rw [Int.natAbs_mul, Nat.cast_mul]
    have ha_r : (225 : ℝ) ≤ (ℓ₃.1.natAbs : ℝ) := by exact_mod_cast ha_ge
    nlinarith
  have hD₂₃_eq : ℓ₂.1 * ℓ₃.1 - (-1) * (-1) = ℓ₃.1 * ℓ₂.1 - 1 := by ring
  have hD₃₁_eq : (-1) * (-1) - ℓ₁.1 * ℓ₃.1 = 1 - ℓ₃.1 * ℓ₁.1 := by ring
  have hD₂₃_ne : ℓ₂.1 * ℓ₃.1 - (-1) * (-1) ≠ 0 := by
    rw [hD₂₃_eq]; intro h0
    have h1 : (ℓ₃.1 * ℓ₂.1).natAbs = 1 := by omega
    rw [h1, Nat.cast_one] at hab₂_big; linarith
  have hD₃₁_ne : (-1) * (-1) - ℓ₁.1 * ℓ₃.1 ≠ 0 := by
    rw [hD₃₁_eq]; intro h0
    have h1 : (ℓ₃.1 * ℓ₁.1).natAbs = 1 := by omega
    rw [h1, Nat.cast_one] at hab₁_big; linarith
  have hE_ne : ℓ₁.1 * ((-1) * (-ℓ₃.2) - ℓ₃.1 * (-ℓ₂.2)) - (-1) * (ℓ₂.1 * (-ℓ₃.2) - (-1) * (-ℓ₂.2)) +
      (-ℓ₁.2) * (ℓ₂.1 * ℓ₃.1 - (-1) * (-1)) ≠ 0 := by
    have h1 : ℓ₁.1 * (P₁₂.1 : ℤ) + (-1) * (P₁₂.2 : ℤ) = -ℓ₁.2 := by
      unfold onHLine at hP₁₂_1; linarith
    have h2 : ℓ₂.1 * (P₁₂.1 : ℤ) + (-1) * (P₁₂.2 : ℤ) = -ℓ₂.2 := by
      unfold onHLine at hP₁₂_2; linarith
    have h3 : (-1) * (P₁₂.1 : ℤ) + ℓ₃.1 * (P₁₂.2 : ℤ) - (-ℓ₃.2) ≠ 0 := by
      intro h0; apply hnot_on; unfold onVLine; linarith
    have hE_fac : ℓ₁.1 * ((-1) * (-ℓ₃.2) - ℓ₃.1 * (-ℓ₂.2)) -
        (-1) * (ℓ₂.1 * (-ℓ₃.2) - (-1) * (-ℓ₂.2)) + (-ℓ₁.2) * (ℓ₂.1 * ℓ₃.1 - (-1) * (-1)) =
        -(ℓ₁.1 * (-1) - ℓ₂.1 * (-1)) * ((-1) * (P₁₂.1 : ℤ) + ℓ₃.1 * (P₁₂.2 : ℤ) - (-ℓ₃.2)) := by
      linear_combination -(ℓ₂.1 * ℓ₃.1 - 1) * h1 + (ℓ₁.1 * ℓ₃.1 - 1) * h2
    rw [hE_fac]
    exact mul_ne_zero (neg_ne_zero.mpr hD₁₂_ne) h3
  have htri := triangle_lattice_linear_identity hprim1 hprim2 hprim3 hD₁₂_ne hD₂₃_ne hD₃₁_ne hE_ne
    hP₁₂_box hP₃₁_box
    (by unfold onHLine at hP₁₂_1; linarith) (by unfold onHLine at hP₁₂_2; linarith)
    (by unfold onHLine at hP₂₃_2; linarith) (by unfold onVLine at hP₂₃_3; linarith)
    (by unfold onVLine at hP₃₁_3; linarith) (by unfold onHLine at hP₃₁_1; linarith)
  have hgcd_le : Int.gcd (ℓ₁.1 * (-1) - ℓ₂.1 * (-1))
      (Int.gcd (ℓ₂.1 * ℓ₃.1 - (-1) * (-1)) ((-1) * (-1) - ℓ₁.1 * ℓ₃.1)) ≤ 7 := by
    have hdvd : Int.gcd (ℓ₁.1 * (-1) - ℓ₂.1 * (-1))
        (Int.gcd (ℓ₂.1 * ℓ₃.1 - (-1) * (-1)) ((-1) * (-1) - ℓ₁.1 * ℓ₃.1)) ∣
        (ℓ₁.1 * (-1) - ℓ₂.1 * (-1)).natAbs :=
      Int.ofNat_dvd_left.mp (Int.gcd_dvd_left _ _)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hD₁₂_ne) hdvd
    have hrew : (ℓ₁.1 * (-1) - ℓ₂.1 * (-1)).natAbs = (ℓ₁.1 - ℓ₂.1).natAbs := by
      rw [hD₁₂_eq, ← Int.natAbs_neg, neg_sub]
    omega
  have hRHS_le : (Int.gcd (ℓ₁.1 * (-1) - ℓ₂.1 * (-1))
      (Int.gcd (ℓ₂.1 * ℓ₃.1 - (-1) * (-1)) ((-1) * (-1) - ℓ₁.1 * ℓ₃.1)) * (L - 1) : ℕ) ≤ 7 * L := by
    exact Nat.mul_le_mul hgcd_le (Nat.sub_le L 1)
  have hLHS_ge : (40 : ℝ) * Real.sqrt (L : ℝ) * ((18 / 100 : ℝ) * Real.sqrt (L : ℝ)) ≤
      (((ℓ₂.1 * ℓ₃.1 - (-1) * (-1)).natAbs * max ℓ₁.1.natAbs (-1 : ℤ).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_mul, hD₂₃_eq]
    have hD23_lo : (40 : ℝ) * Real.sqrt (L : ℝ) ≤ ((ℓ₃.1 * ℓ₂.1 - 1).natAbs : ℝ) := by
      have htri_abs : (ℓ₃.1 * ℓ₂.1).natAbs ≤ (ℓ₃.1 * ℓ₂.1 - 1).natAbs + 1 := by omega
      have hr : ((ℓ₃.1 * ℓ₂.1).natAbs : ℝ) ≤ ((ℓ₃.1 * ℓ₂.1 - 1).natAbs : ℝ) + 1 := by
        exact_mod_cast htri_abs
      linarith
    have hmax_lo : (18 / 100 : ℝ) * Real.sqrt (L : ℝ) ≤
        ((max ℓ₁.1.natAbs (-1 : ℤ).natAbs : ℕ) : ℝ) :=
      hb₁_lo.trans (Nat.cast_le.mpr (le_max_left _ _))
    exact mul_le_mul hD23_lo hmax_lo (by positivity) (by positivity)
  have htri_r : (((ℓ₂.1 * ℓ₃.1 - (-1) * (-1)).natAbs * max ℓ₁.1.natAbs (-1 : ℤ).natAbs : ℕ) : ℝ) ≤
      7 * (L : ℝ) := by
    exact_mod_cast htri.trans hRHS_le
  have hL_ge : (36 / 5 : ℝ) * (L : ℝ) ≤ 7 * (L : ℝ) := by
    have heq : (40 : ℝ) * Real.sqrt (L : ℝ) * ((18 / 100 : ℝ) * Real.sqrt (L : ℝ)) =
        (36 / 5 : ℝ) * (L : ℝ) := by
      calc (40 : ℝ) * Real.sqrt (L : ℝ) * ((18 / 100 : ℝ) * Real.sqrt (L : ℝ))
          = (36 / 5 : ℝ) * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
        _ = (36 / 5 : ℝ) * (L : ℝ) := by rw [← hL_eq]
    exact heq.symm.trans_le (hLHS_ge.trans htri_r)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  linarith

/-- **Theorem A1-PILWC-MIXED (Arbitrary-Concurrency Mixed Reciprocal Slopes):**
For ALL `L ≥ 10000` and EVERY pairwise-intersecting mixed reciprocal-slope family `L_H ∪ L_V` in
`[0, L)^2`, where `L_H` consists of horizontal integer-slope lines `y = b x + c` (including
`b = ±1`) and `L_V` consists of vertical integer-slope lines `x = a y + d` with `|a| ≠ 1` (ensuring
`L_H ∩ L_V = ∅`), under ANY point-packing weight assignment (`∑_{ℓ ∋ u} w ℓ ≤ 1` for every
`u ∈ [0, L)^2`), we have `W(L_H) + W(L_V) ≤ (√3 / 2) * √L + 230`. -/
theorem mixed_reciprocal_pairwise_weight_bound {L : ℕ} (hL : 10000 ≤ L)
    {L_H L_V : Finset (ℤ × ℤ)} {w_H w_V : ℤ × ℤ → ℝ}
    (_hV_disj : ∀ ℓ ∈ L_V, ℓ.1.natAbs ≠ 1)
    (hwH_nn : ∀ ℓ ∈ L_H, 0 ≤ w_H ℓ)
    (hwV_nn : ∀ ℓ ∈ L_V, 0 ≤ w_V ℓ)
    (hpack : ∀ u ∈ Finset.range L ×ˢ Finset.range L,
      (∑ ℓ ∈ L_H.filter (fun ℓ ↦ onHLine ℓ u), w_H ℓ) +
      (∑ ℓ ∈ L_V.filter (fun ℓ ↦ onVLine ℓ u), w_V ℓ) ≤ 1)
    (hHH : ∀ ℓ₁ ∈ L_H, ∀ ℓ₂ ∈ L_H,
      ∃ u ∈ Finset.range L ×ˢ Finset.range L, onHLine ℓ₁ u ∧ onHLine ℓ₂ u)
    (hVV : ∀ ℓ₁ ∈ L_V, ∀ ℓ₂ ∈ L_V,
      ∃ u ∈ Finset.range L ×ˢ Finset.range L, onVLine ℓ₁ u ∧ onVLine ℓ₂ u)
    (hHV : ∀ ℓ₁ ∈ L_H, ∀ ℓ₂ ∈ L_V,
      ∃ u ∈ Finset.range L ×ˢ Finset.range L, onHLine ℓ₁ u ∧ onVLine ℓ₂ u) :
    (∑ ℓ ∈ L_H, w_H ℓ) + (∑ ℓ ∈ L_V, w_V ℓ) ≤ (Real.sqrt 3 / 2) * Real.sqrt (L : ℝ) + 230 := by
  classical
  -- Step 1: remove at most ONE line across L_H ∪ L_V of weight > 1/2 (total dropped ≤ 1).
  have hH_le1 : ∀ ℓ ∈ L_H, w_H ℓ ≤ 1 := fun ℓ hℓ ↦ by
    obtain ⟨u, hu, hon, _⟩ := hHH ℓ hℓ ℓ hℓ
    have hV_nn : 0 ≤ ∑ ℓ' ∈ L_V.filter (fun ℓ' ↦ onVLine ℓ' u), w_V ℓ' :=
      Finset.sum_nonneg fun ℓ' hℓ' ↦ hwV_nn ℓ' (Finset.mem_filter.mp hℓ').1
    have h1 := Finset.single_le_sum (s := L_H.filter fun ℓ' ↦ onHLine ℓ' u)
      (fun ℓ' hℓ' ↦ hwH_nn ℓ' (Finset.mem_filter.mp hℓ').1) (Finset.mem_filter.mpr ⟨hℓ, hon⟩)
    linarith [hpack u hu]
  have hV_le1 : ∀ ℓ ∈ L_V, w_V ℓ ≤ 1 := fun ℓ hℓ ↦ by
    obtain ⟨u, hu, hon, _⟩ := hVV ℓ hℓ ℓ hℓ
    have hH_nn : 0 ≤ ∑ ℓ' ∈ L_H.filter (fun ℓ' ↦ onHLine ℓ' u), w_H ℓ' :=
      Finset.sum_nonneg fun ℓ' hℓ' ↦ hwH_nn ℓ' (Finset.mem_filter.mp hℓ').1
    have h1 := Finset.single_le_sum (s := L_V.filter fun ℓ' ↦ onVLine ℓ' u)
      (fun ℓ' hℓ' ↦ hwV_nn ℓ' (Finset.mem_filter.mp hℓ').1) (Finset.mem_filter.mpr ⟨hℓ, hon⟩)
    linarith [hpack u hu]
  set H_big := L_H.filter fun ℓ ↦ (1 / 2 : ℝ) < w_H ℓ
  set V_big := L_V.filter fun ℓ ↦ (1 / 2 : ℝ) < w_V ℓ
  have hbig_card : H_big.card + V_big.card ≤ 1 := by
    by_contra hgt
    by_cases hH2 : 2 ≤ H_big.card
    · obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < H_big.card)
      obtain ⟨u, hu, hu1, hu2⟩ := hHH ℓ₁ (Finset.mem_filter.mp h₁).1 ℓ₂ (Finset.mem_filter.mp h₂).1
      have hsub : ({ℓ₁, ℓ₂} : Finset (ℤ × ℤ)) ⊆ L_H.filter (fun ℓ ↦ onHLine ℓ u) := by
        intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₁).1, hu1⟩
        · rw [Finset.mem_singleton.mp hℓ']
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₂).1, hu2⟩
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun ℓ hℓ _ ↦ hwH_nn ℓ (Finset.mem_filter.mp hℓ).1)
      rw [Finset.sum_pair hne] at hsum2
      have hV_nn : 0 ≤ ∑ ℓ' ∈ L_V.filter (fun ℓ' ↦ onVLine ℓ' u), w_V ℓ' :=
        Finset.sum_nonneg fun ℓ' hℓ' ↦ hwV_nn ℓ' (Finset.mem_filter.mp hℓ').1
      linarith [hpack u hu, (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
    · by_cases hV2 : 2 ≤ V_big.card
      · obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < V_big.card)
        obtain ⟨u, hu, hu1, hu2⟩ :=
          hVV ℓ₁ (Finset.mem_filter.mp h₁).1 ℓ₂ (Finset.mem_filter.mp h₂).1
        have hsub : ({ℓ₁, ℓ₂} : Finset (ℤ × ℤ)) ⊆ L_V.filter (fun ℓ ↦ onVLine ℓ u) := by
          intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₁).1, hu1⟩
          · rw [Finset.mem_singleton.mp hℓ']
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₂).1, hu2⟩
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun ℓ hℓ _ ↦ hwV_nn ℓ (Finset.mem_filter.mp hℓ).1)
        rw [Finset.sum_pair hne] at hsum2
        have hH_nn : 0 ≤ ∑ ℓ' ∈ L_H.filter (fun ℓ' ↦ onHLine ℓ' u), w_H ℓ' :=
          Finset.sum_nonneg fun ℓ' hℓ' ↦ hwH_nn ℓ' (Finset.mem_filter.mp hℓ').1
        linarith [hpack u hu, (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
      · obtain ⟨ℓ₁, h₁⟩ := Finset.card_pos.mp (by omega : 0 < H_big.card)
        obtain ⟨ℓ₂, h₂⟩ := Finset.card_pos.mp (by omega : 0 < V_big.card)
        obtain ⟨u, hu, hu1, hu2⟩ :=
          hHV ℓ₁ (Finset.mem_filter.mp h₁).1 ℓ₂ (Finset.mem_filter.mp h₂).1
        have hs1 := Finset.single_le_sum (s := L_H.filter fun ℓ ↦ onHLine ℓ u)
          (fun ℓ hℓ ↦ hwH_nn ℓ (Finset.mem_filter.mp hℓ).1)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₁).1, hu1⟩)
        have hs2 := Finset.single_le_sum (s := L_V.filter fun ℓ ↦ onVLine ℓ u)
          (fun ℓ hℓ ↦ hwV_nn ℓ (Finset.mem_filter.mp hℓ).1)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₂).1, hu2⟩)
        linarith [hpack u hu, (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
  set H' := L_H.filter fun ℓ ↦ w_H ℓ ≤ 1 / 2
  set V' := L_V.filter fun ℓ ↦ w_V ℓ ≤ 1 / 2
  have hdrop1 : (∑ ℓ ∈ L_H, w_H ℓ) + (∑ ℓ ∈ L_V, w_V ℓ) ≤
      (∑ ℓ ∈ H', w_H ℓ) + (∑ ℓ ∈ V', w_V ℓ) + 1 := by
    have hHsp : ∑ ℓ ∈ L_H, w_H ℓ = (∑ ℓ ∈ H', w_H ℓ) + ∑ ℓ ∈ H_big, w_H ℓ := by
      have := Finset.sum_filter_add_sum_filter_not L_H (fun ℓ ↦ w_H ℓ ≤ 1 / 2) w_H
      have hn : (L_H.filter fun ℓ ↦ ¬ w_H ℓ ≤ 1 / 2) = H_big := by ext ℓ; simp [H_big, not_le]
      rw [hn] at this; linarith
    have hVsp : ∑ ℓ ∈ L_V, w_V ℓ = (∑ ℓ ∈ V', w_V ℓ) + ∑ ℓ ∈ V_big, w_V ℓ := by
      have := Finset.sum_filter_add_sum_filter_not L_V (fun ℓ ↦ w_V ℓ ≤ 1 / 2) w_V
      have hn : (L_V.filter fun ℓ ↦ ¬ w_V ℓ ≤ 1 / 2) = V_big := by ext ℓ; simp [V_big, not_le]
      rw [hn] at this; linarith
    have hHb : ∑ ℓ ∈ H_big, w_H ℓ ≤ (H_big.card : ℝ) := by
      calc ∑ ℓ ∈ H_big, w_H ℓ ≤ ∑ _ℓ ∈ H_big, (1 : ℝ) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ hH_le1 ℓ (Finset.mem_filter.mp hℓ).1
        _ = (H_big.card : ℝ) := by simp
    have hVb : ∑ ℓ ∈ V_big, w_V ℓ ≤ (V_big.card : ℝ) := by
      calc ∑ ℓ ∈ V_big, w_V ℓ ≤ ∑ _ℓ ∈ V_big, (1 : ℝ) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ hV_le1 ℓ (Finset.mem_filter.mp hℓ).1
        _ = (V_big.card : ℝ) := by simp
    have hcard_r : (H_big.card : ℝ) + (V_big.card : ℝ) ≤ 1 := by exact_mod_cast hbig_card
    linarith
  -- Step 2: if W' ≤ (4/5) * √L, done immediately since 4/5 < √3 / 2.
  by_cases hsmall : (∑ ℓ ∈ H', w_H ℓ) + (∑ ℓ ∈ V', w_V ℓ) ≤ (4 / 5 : ℝ) * Real.sqrt (L : ℝ)
  · have h45 : (4 / 5 : ℝ) ≤ Real.sqrt 3 / 2 := by
      have hsq : ((8 / 5 : ℝ)) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
      linarith
    have hmul := mul_le_mul_of_nonneg_right h45 (Real.sqrt_nonneg (L : ℝ))
    linarith
  push Not at hsmall
  -- Step 3: set aside the at most 2 lines in H' with b = ±1 (weight ≤ 1), then apply symmetry!
  set H'' := H'.filter fun ℓ ↦ ℓ.1.natAbs ≠ 1
  have hH_inj : Set.InjOn Prod.fst (H' : Set (ℤ × ℤ)) := fun ℓ₁ h₁ ℓ₂ h₂ hbeq ↦ by
    obtain ⟨u, _, hu1, hu2⟩ := hHH ℓ₁ (Finset.mem_filter.mp h₁).1 ℓ₂ (Finset.mem_filter.mp h₂).1
    unfold onHLine at hu1 hu2
    exact Prod.ext hbeq (by linarith [show ℓ₁.1 * (u.1 : ℤ) = ℓ₂.1 * (u.1 : ℤ) by rw [hbeq]])
  have hdrop_pm1 : ∑ ℓ ∈ H', w_H ℓ ≤ (∑ ℓ ∈ H'', w_H ℓ) + 1 := by
    set H1 := H'.filter fun ℓ ↦ ¬ ℓ.1.natAbs ≠ 1
    have hcard1 : H1.card ≤ 2 := by
      rw [← Finset.card_image_of_injOn (hH_inj.mono (Finset.filter_subset _ _))]
      have hsub : H1.image Prod.fst ⊆ ({-1, 1} : Finset ℤ) := by
        intro b hb; rcases Finset.mem_image.mp hb with ⟨ℓ, hℓ, rfl⟩
        have h1 : ℓ.1.natAbs = 1 := by have := (Finset.mem_filter.mp hℓ).2; omega
        rcases Int.natAbs_eq ℓ.1 with h | h <;> rw [h, h1] <;> simp
      exact (Finset.card_le_card hsub).trans (by decide)
    have h1w : ∑ ℓ ∈ H1, w_H ℓ ≤ 1 := by
      calc ∑ ℓ ∈ H1, w_H ℓ ≤ ∑ _ℓ ∈ H1, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2
        _ = (H1.card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (by norm_num)
        _ = 1 := by norm_num
    have hsp := Finset.sum_filter_add_sum_filter_not H' (fun ℓ ↦ ℓ.1.natAbs ≠ 1) w_H
    dsimp only [H'', H1] at *; linarith
  have hH''_sub : H'' ⊆ L_H := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hV'_sub : V' ⊆ L_V := Finset.filter_subset _ _
  have hpack_sub : ∀ u ∈ Finset.range L ×ˢ Finset.range L,
      (∑ ℓ ∈ H''.filter (fun ℓ ↦ onHLine ℓ u), w_H ℓ) +
      (∑ ℓ ∈ V'.filter (fun ℓ ↦ onVLine ℓ u), w_V ℓ) ≤ 1 := fun u hu ↦ by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter (fun ℓ ↦ onHLine ℓ u) hH''_sub)
      (fun ℓ hℓ _ ↦ hwH_nn ℓ (Finset.mem_filter.mp hℓ).1)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter (fun ℓ ↦ onVLine ℓ u) hV'_sub)
      (fun ℓ hℓ _ ↦ hwV_nn ℓ (Finset.mem_filter.mp hℓ).1)
    linarith [hpack u hu]
  have htot_lo : (4 / 5 : ℝ) * Real.sqrt (L : ℝ) - 1 ≤
      (∑ ℓ ∈ H'', w_H ℓ) + (∑ ℓ ∈ V', w_V ℓ) := by linarith
  -- Step 4: branch on whichever of H'' or V' carries at least half the weight!
  by_cases hdom : ((∑ ℓ ∈ H'', w_H ℓ) + (∑ ℓ ∈ V', w_V ℓ)) / 2 ≤ ∑ ℓ ∈ H'', w_H ℓ
  · have hV_small : ∑ ℓ ∈ V', w_V ℓ ≤ 226 := mixed_reciprocal_small_side_le hL
      (fun ℓ hℓ ↦ ⟨hwH_nn ℓ (hH''_sub hℓ), (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2⟩)
      (fun ℓ hℓ ↦ ⟨hwV_nn ℓ (hV'_sub hℓ), (Finset.mem_filter.mp hℓ).2⟩)
      hpack_sub (fun ℓ₁ h₁ ℓ₂ h₂ ↦ hHH ℓ₁ (hH''_sub h₁) ℓ₂ (hH''_sub h₂))
      (fun ℓ₁ h₁ ℓ₂ h₂ ↦ hVV ℓ₁ (hV'_sub h₁) ℓ₂ (hV'_sub h₂))
      (fun ℓ₁ h₁ ℓ₂ h₂ ↦ hHV ℓ₁ (hH''_sub h₁) ℓ₂ (hV'_sub h₂)) htot_lo hdom
    have hH_B4 : ∑ ℓ ∈ H'', w_H ℓ ≤ (Real.sqrt 3 / 2) * Real.sqrt (L : ℝ) + 7 / 4 :=
      integer_slope_pairwise_weight_bound (by omega) (fun ℓ hℓ ↦ hwH_nn ℓ (hH''_sub hℓ))
        (fun u hu ↦ by
          have hVnn : 0 ≤ ∑ ℓ ∈ V'.filter (fun ℓ ↦ onVLine ℓ u), w_V ℓ :=
            Finset.sum_nonneg fun ℓ hℓ ↦ hwV_nn ℓ (hV'_sub (Finset.mem_filter.mp hℓ).1)
          linarith [hpack_sub u hu])
        (fun ℓ₁ h₁ ℓ₂ h₂ ↦ hHH ℓ₁ (hH''_sub h₁) ℓ₂ (hH''_sub h₂))
    linarith
  · -- Symmetric case: swap coordinates (x, y) ↔ (y, x), turning V' into horizontal lines!
    have hV_dom : ((∑ ℓ ∈ V', w_V ℓ) + (∑ ℓ ∈ H'', w_H ℓ)) / 2 ≤ ∑ ℓ ∈ V', w_V ℓ := by linarith
    have hswap_pack : ∀ u ∈ Finset.range L ×ˢ Finset.range L,
        (∑ ℓ ∈ V'.filter (fun ℓ ↦ onHLine ℓ u), w_V ℓ) +
        (∑ ℓ ∈ H''.filter (fun ℓ ↦ onVLine ℓ u), w_H ℓ) ≤ 1 := fun u hu ↦ by
      have hu' : (u.2, u.1) ∈ Finset.range L ×ˢ Finset.range L :=
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩
      have h1 : V'.filter (fun ℓ ↦ onHLine ℓ u) = V'.filter (fun ℓ ↦ onVLine ℓ (u.2, u.1)) := by
        ext ℓ; exact Iff.rfl
      have h2 : H''.filter (fun ℓ ↦ onVLine ℓ u) = H''.filter (fun ℓ ↦ onHLine ℓ (u.2, u.1)) := by
        ext ℓ; exact Iff.rfl
      rw [h1, h2]; linarith [hpack_sub (u.2, u.1) hu']
    have hH_small : ∑ ℓ ∈ H'', w_H ℓ ≤ 226 := mixed_reciprocal_small_side_le hL
      (fun ℓ hℓ ↦ ⟨hwV_nn ℓ (hV'_sub hℓ), (Finset.mem_filter.mp hℓ).2⟩)
      (fun ℓ hℓ ↦ ⟨hwH_nn ℓ (hH''_sub hℓ), (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2⟩)
      hswap_pack
      (fun ℓ₁ h₁ ℓ₂ h₂ ↦ by
        obtain ⟨u, hu, hu1, hu2⟩ := hVV ℓ₁ (hV'_sub h₁) ℓ₂ (hV'_sub h₂)
        exact ⟨(u.2, u.1), Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩, hu1, hu2⟩)
      (fun ℓ₁ h₁ ℓ₂ h₂ ↦ by
        obtain ⟨u, hu, hu1, hu2⟩ := hHH ℓ₁ (hH''_sub h₁) ℓ₂ (hH''_sub h₂)
        exact ⟨(u.2, u.1), Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩, hu1, hu2⟩)
      (fun ℓ₁ h₁ ℓ₂ h₂ ↦ by
        obtain ⟨u, hu, hu1, hu2⟩ := hHV ℓ₂ (hH''_sub h₂) ℓ₁ (hV'_sub h₁)
        exact ⟨(u.2, u.1), Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩, hu2, hu1⟩)
      (by linarith) hV_dom
    have hV_B4 : ∑ ℓ ∈ V', w_V ℓ ≤ (Real.sqrt 3 / 2) * Real.sqrt (L : ℝ) + 7 / 4 :=
      integer_slope_pairwise_weight_bound (by omega) (fun ℓ hℓ ↦ hwV_nn ℓ (hV'_sub hℓ))
        (fun u hu ↦ by
          have hHnn : 0 ≤ ∑ ℓ ∈ H''.filter (fun ℓ ↦ onVLine ℓ u), w_H ℓ :=
            Finset.sum_nonneg fun ℓ hℓ ↦ hwH_nn ℓ (hH''_sub (Finset.mem_filter.mp hℓ).1)
          linarith [hswap_pack u hu])
        (fun ℓ₁ h₁ ℓ₂ h₂ ↦ by
          obtain ⟨u, hu, hu1, hu2⟩ := hVV ℓ₁ (hV'_sub h₁) ℓ₂ (hV'_sub h₂)
          exact ⟨(u.2, u.1), Finset.mem_product.mpr
            ⟨(Finset.mem_product.mp hu).2, (Finset.mem_product.mp hu).1⟩, hu1, hu2⟩)
    linarith

end Papers.rank2_umans_wang_refutation

end
