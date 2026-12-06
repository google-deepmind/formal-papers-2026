module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Papers.rank2_umans_wang_refutation.Rank2UmansWangRefutation
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic

import Papers.rank2_umans_wang_refutation.PrimeBandRosser
import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Asymmetric-Band Zero-Bounded-Scale Rank-2 Refutation and Parabolic Barrier

This module proves the sharp zero-bounded-scale rank-2 semiprime-cover lower bound and the
exact algebraic parabolic barrier:

* `Papers.rank2_umans_wang_refutation.parabolic_barrier_identity` and
  `Papers.rank2_umans_wang_refutation.parabolic_barrier_rank2_cover`: the exact algebraic
  parabolic barrier identity `(t^2 + t * s * (i + j) + s^2 * (i * j)) = (t + i * s) * (t + j * s)`
  and its explicit rank-2 progression cover of size `O(M ^ 3)`.
* `Papers.rank2_umans_wang_refutation.rank2_asymmetric_semiprime_cover_lower_bound`: finite
  zero-bounded-scale two-band rank-2 semiprime-cover lower bound using an asymmetric prime band
  pair `(P, Q)`.
* `Papers.rank2_umans_wang_refutation.not_boundedRankStrongDivisorConjecture_two_asymmetric` and
  `Papers.rank2_umans_wang_refutation.not_boundedRankStrongDivisorConjecture_two_one_third`:
  complete zero-bounded-scale refutation of `BoundedRankStrongDivisorConjecture 2 α β` across
  `0 < α < 1 / 2` and `2 * β < min (1 - α) (2 - 4 * α)`, strictly upgrading the zero-bounded-scale
  rank-2 semiprime exponent from `3 / 2 - 3 * α` to `2 - 4 * α` and reaching every `β < 1 / 3`
  at `α = 1 / 3` (matching Chebyshev's exponent and the exact parabolic barrier).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### Algebraic Parabolic Barrier Identity and Explicit Rank-2 Cover -/

/-- The algebraic **Parabolic Barrier identity**: quadratic expansion of `(t + i * s) * (t + j * s)`
as a rank-2 affine linear form in `x = i + j` and `y = i * j`. -/
theorem parabolic_barrier_identity (t s i j : ℤ) :
    t ^ 2 + t * s * (i + j) + s ^ 2 * (i * j) = (t + i * s) * (t + j * s) := by
  ring

/-- Explicit rank-2 parabolic barrier construction: for any positive integer `t`, any `s`, and any
`M ≥ 1`, there exist 1-component progressions `S, T : GeneralizedAP` with
`S.prodSize = 2 * M - 1` and `T.prodSize = (M - 1) ^ 2 + 1` (hence `|S| * |T| = O(M ^ 3)`) such
that every difference in `S - T` is strictly positive and every product `(t + i * s) * (t + j * s)`
for `0 ≤ i, j < M` appears verbatim in `S - T`. -/
theorem parabolic_barrier_rank2_cover {t s M : ℕ} (ht : 0 < t) (hM : 1 ≤ M) :
    ∃ S T : GeneralizedAP,
      S.dim = 1 ∧ T.dim = 1 ∧
      S.prodSize = 2 * M - 1 ∧ T.prodSize = (M - 1) ^ 2 + 1 ∧
      (∀ a ∈ S.toFinset, ∀ b ∈ T.toFinset, (0 : ℤ) < (a : ℤ) - (b : ℤ)) ∧
      (∀ i < M, ∀ j < M, ∃ a ∈ S.toFinset, ∃ b ∈ T.toFinset,
        (a : ℤ) - (b : ℤ) = ((t : ℤ) + (i : ℤ) * (s : ℤ)) * ((t : ℤ) + (j : ℤ) * (s : ℤ))) := by
  let p₁ : ArithProg := ⟨t ^ 2 + s ^ 2 * (M - 1) ^ 2 + 1, t * s, 2 * (M - 1)⟩
  let p₂ : ArithProg := ⟨1, s ^ 2, (M - 1) ^ 2⟩
  refine ⟨GeneralizedAP.mk [p₁], GeneralizedAP.mk [p₂], by simp, by simp,
    by simp [p₁]; omega, by simp [p₂], ?_, ?_⟩
  · intro a ha b hb
    rw [GeneralizedAP.toFinset_singleton] at ha hb
    obtain ⟨x, _, rfl⟩ := ArithProg.mem_toFinset.mp ha
    obtain ⟨y, hy, rfl⟩ := ArithProg.mem_toFinset.mp hb
    have h1 : y * s ^ 2 ≤ (M - 1) ^ 2 * s ^ 2 := Nat.mul_le_mul_right (s ^ 2) hy
    have h2 : 0 < t ^ 2 := Nat.pow_pos ht
    dsimp only [p₁, p₂]; push_cast
    have h1Z : (y : ℤ) * (s : ℤ) ^ 2 ≤ ((M - 1 : ℕ) : ℤ) ^ 2 * (s : ℤ) ^ 2 := by exact_mod_cast h1
    have h2Z : (0 : ℤ) < (t : ℤ) ^ 2 := by exact_mod_cast h2
    have h3Z : (0 : ℤ) ≤ (x : ℤ) * ((t : ℤ) * (s : ℤ)) := by positivity
    have hcomm : (s : ℤ) ^ 2 * ((M - 1 : ℕ) : ℤ) ^ 2 = ((M - 1 : ℕ) : ℤ) ^ 2 * (s : ℤ) ^ 2 := by
      ring
    linarith
  · intro i hi j hj
    set x := i + j
    set y := (M - 1) ^ 2 - i * j
    have hx : x ≤ 2 * (M - 1) := by omega
    have hij : i * j ≤ (M - 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hy : y ≤ (M - 1) ^ 2 := Nat.sub_le _ _
    refine ⟨p₁.start + x * p₁.step,
      GeneralizedAP.toFinset_singleton p₁ ▸ ArithProg.mem_toFinset.mpr ⟨x, hx, rfl⟩,
      p₂.start + y * p₂.step,
      GeneralizedAP.toFinset_singleton p₂ ▸ ArithProg.mem_toFinset.mpr ⟨y, hy, rfl⟩, ?_⟩
    rw [← parabolic_barrier_identity (t : ℤ) (s : ℤ) (i : ℤ) (j : ℤ)]
    have hyZ : (y : ℤ) = ((M - 1 : ℕ) : ℤ) ^ 2 - (i : ℤ) * (j : ℤ) := by
      have := Int.ofNat_sub hij; simpa [y] using this
    dsimp only [p₁, p₂, x]; push_cast; rw [hyZ]; ring

/-! ### Finite Asymmetric Two-Band Zero-Bounded-Scale Rank-2 Semiprime Lower Bound -/

private theorem bipartite_pair_cover_le {P Q : Finset ℕ} {B : Finset (ℕ × ℕ)}
    (inc : ℕ → ℕ × ℕ → Prop) [DecidableRel inc] {R K_Q : ℕ}
    (hP_pos : 1 ≤ P.card)
    (hcov : ∀ p ∈ P, ∀ q ∈ Q, ∃ u ∈ B, inc p u ∧ inc q u)
    (hdeg : ∀ p ∈ P, (B.filter (inc p)).card ≤ R)
    (hcapQ : ∀ u ∈ B, (Q.filter fun q ↦ inc q u).card ≤ K_Q) :
    Q.card ≤ K_Q * R := by
  have hsub : P ×ˢ Q ⊆
      B.biUnion fun u ↦ (P.filter fun p ↦ inc p u) ×ˢ (Q.filter fun q ↦ inc q u) := by
    intro pq hpq
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    obtain ⟨u, hu, hpu, hqu⟩ := hcov pq.1 hp pq.2 hq
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hp, hpu⟩, Finset.mem_filter.mpr ⟨hq, hqu⟩⟩⟩
  have h1 : P.card * Q.card ≤
      ∑ u ∈ B, (P.filter fun p ↦ inc p u).card * (Q.filter fun q ↦ inc q u).card := by
    rw [← Finset.card_product]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_product ..
  have h2 : ∑ u ∈ B, (P.filter fun p ↦ inc p u).card * (Q.filter fun q ↦ inc q u).card ≤
      K_Q * ∑ u ∈ B, (P.filter fun p ↦ inc p u).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu ↦ by
      rw [mul_comm K_Q]; exact Nat.mul_le_mul_left _ (hcapQ u hu)
  have h3 : ∑ u ∈ B, (P.filter fun p ↦ inc p u).card ≤ P.card * R := by
    rw [show ∑ u ∈ B, (P.filter fun p ↦ inc p u).card =
        ∑ p ∈ P, (B.filter (inc p)).card by
      simp only [Finset.card_filter]; exact Finset.sum_comm]
    exact (Finset.sum_le_sum fun p hp ↦ hdeg p hp).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have h4 : P.card * Q.card ≤ P.card * (K_Q * R) := by
    calc P.card * Q.card ≤ K_Q * (P.card * R) := h1.trans (h2.trans (Nat.mul_le_mul_left K_Q h3))
      _ = P.card * (K_Q * R) := by ring
  exact Nat.le_of_mul_le_mul_left h4 hP_pos

/-- Finite zero-bounded-scale asymmetric two-band rank-2 semiprime-cover lower bound:
for any rank-2 affine linear form `f(x, y) = c + a₁ * x + a₂ * y` on `[0, L₁) × [0, L₂)` taking
values in `(0, H]` that covers all distinct pairs in `P × P` (primes `≥ p_min`) and all cross
pairs in `P × Q` with divisor capacities `K_P` (in `P`) and `K_Q` (in `Q`), setting
`W = (|P| - 2 * K_P) / 2`, either:
1. `(|Q| - K_Q) * p_min ≤ 25 * K_Q * (L₁ * L₂)` (yielding `L₁ * L₂ ≥ Ω(n ^ (1 - α))`), or
2. `(W - K_P) * (|Q| / K_Q - 1) ^ 2 ≤ (L₁ * L₂) * K_P`
   (yielding `L₁ * L₂ ≥ Ω(n ^ (2 - θ - 3 * α)) = Ω(n ^ (2 - 4 * α - ε))`). -/
theorem rank2_asymmetric_semiprime_cover_lower_bound
    {L₁ L₂ p_min H K_P K_Q : ℕ} {c a₁ a₂ : ℤ} {P Q : Finset ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hP_card : 2 ≤ P.card) (hQ_card : 1 ≤ Q.card)
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_ge : ∀ p ∈ P, p_min ≤ p)
    (hB_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H)
    (hcapP : ∀ m : ℕ, 0 < m → m ≤ H → (P.filter fun p ↦ p ∣ m).card ≤ K_P)
    (hcapQ : ∀ m : ℕ, 0 < m → m ≤ H → (Q.filter fun q ↦ q ∣ m).card ≤ K_Q)
    (hcovPP : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p₁ : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (p₂ : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)))
    (hcovPQ : ∀ p ∈ P, ∀ q ∈ Q,
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (q : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    let W := (P.card - 2 * K_P) / 2
    (Q.card - K_Q) * p_min ≤ 25 * K_Q * (L₁ * L₂) ∨
      (W - K_P) * ((Q.card / K_Q - 1) * (Q.card / K_Q - 1)) ≤ (L₁ * L₂) * K_P := by
  classical
  dsimp only
  by_cases hp0 : p_min = 0
  · left; simp [hp0]
  have hp_min_pos : 0 < p_min := by omega
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  let S : ℕ → Finset (ℕ × ℕ) := fun p ↦ B.filter fun u ↦ (p : ℤ) ∣ f u
  have hcapP_u : ∀ u ∈ B, (P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ K_P := fun u hu ↦ by
    have hv := hB_val u hu
    have heq : (P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = (P.filter fun p ↦ p ∣ (f u).natAbs) := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcapP (f u).natAbs (by dsimp only [f]; omega) (by dsimp only [f]; omega)
  have hcapQ_u : ∀ u ∈ B, (Q.filter fun (q : ℕ) ↦ (q : ℤ) ∣ f u).card ≤ K_Q := fun u hu ↦ by
    have hv := hB_val u hu
    have heq : (Q.filter fun (q : ℕ) ↦ (q : ℤ) ∣ f u) = (Q.filter fun q ↦ q ∣ (f u).natAbs) := by
      ext q; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcapQ (f u).natAbs (by dsimp only [f]; omega) (by dsimp only [f]; omega)
  have hKP_pos : 1 ≤ K_P := by
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    obtain ⟨u, hu, hpu, _⟩ := hcovPP p hp q hq hne
    exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpu⟩⟩)).trans
      (hcapP_u u hu)
  have hKQ_pos : 1 ≤ K_Q := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hQ_card
    obtain ⟨u, hu, _, hqu⟩ := hcovPQ p hp q hq
    exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqu⟩⟩)).trans
      (hcapQ_u u hu)
  set P_bad := P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂
  have hP_bad_le : P_bad.card ≤ K_P := by
    have h0B : (0, 0) ∈ B :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hL₁, Finset.mem_range.mpr hL₂⟩
    refine (Finset.card_le_card fun p hp ↦ ?_).trans (hcapP_u (0, 0) h0B)
    have hpP := (Finset.mem_filter.mp hp).1; obtain ⟨ha₁, ha₂⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ P, q ≠ p := if hxp : x = p then ⟨y, hy, by omega⟩ else ⟨x, hx, hxp⟩
    obtain ⟨u, _, hpu, _⟩ := hcovPP p hpP q hq hqp.symm
    refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
    rw [show f (0, 0) = f u - a₁ * (u.1 : ℤ) - a₂ * (u.2 : ℤ) by dsimp only [f]; ring]
    exact dvd_sub (dvd_sub hpu (dvd_mul_of_dvd_left ha₁ _)) (dvd_mul_of_dvd_left ha₂ _)
  set P₀ := P \ P_bad
  have hP₀_card : P.card ≤ P₀.card + K_P := by
    have : P₀.card + P_bad.card = P.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P)
    omega
  set P₁ := P₀.filter fun p ↦ (S p).card ≤ 1
  set P_col := P₀.filter fun p ↦ 2 ≤ (S p).card ∧ ¬ IsNonCollinear (S p)
  set P_nc := P₀.filter fun p ↦ IsNonCollinear (S p)
  have hP₀_split : P₀.card ≤ P₁.card + P_col.card + P_nc.card := by
    refine (Finset.card_le_card (t := P₁ ∪ P_col ∪ P_nc) fun p hp ↦ ?_).trans
      ((Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _))
    by_cases hnc : IsNonCollinear (S p)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hnc⟩)
    · by_cases h1 : (S p).card ≤ 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega, hnc⟩))
  have hP₁_le : P₁.card ≤ K_P := by
    by_cases h1 : P₁.card ≤ 1
    · omega
    · obtain ⟨p₀, hp₀, q₀, hq₀, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P₁.card)
      have hp₀P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₀).1).1
      have hq₀P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq₀).1).1
      obtain ⟨u₀, hu₀, hp₀u, _⟩ := hcovPP p₀ hp₀P q₀ hq₀P hne
      have hSp₀_sub : ∀ u ∈ S p₀, u = u₀ := fun u hu ↦ by
        by_contra hne_u
        have := Finset.one_lt_card.mpr ⟨u, hu, u₀, Finset.mem_filter.mpr ⟨hu₀, hp₀u⟩, hne_u⟩
        have := (Finset.mem_filter.mp hp₀).2; omega
      refine (Finset.card_le_card fun q hq ↦ ?_).trans (hcapP_u u₀ hu₀)
      have hqP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
      refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
      by_cases hqp : q = p₀
      · subst hqp; exact hp₀u
      · obtain ⟨u, hu, hpu, hqu⟩ := hcovPP p₀ hp₀P q hqP (Ne.symm hqp)
        rwa [← hSp₀_sub u (Finset.mem_filter.mpr ⟨hu, hpu⟩)]
  set W := (P.card - 2 * K_P) / 2
  by_cases hWK : W ≤ K_P
  · right; simp [show W - K_P = 0 by omega]
  rcases (show W ≤ P_col.card ∨ W ≤ P_nc.card by omega) with hW_col | hW_nc
  · set V₁ := P_col.card
    have hPcolP : ∀ p ∈ P_col, p ∈ P :=
      fun _ hp ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    have hex_line : ∀ p ∈ P_col, ∃ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 ∧ ∀ u ∈ S p, onLine ℓ u :=
      fun p hp ↦ exists_collinear_line (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    let lineOf : ℕ → (ℤ × ℤ) × ℤ := fun p ↦
      if hp : p ∈ P_col then Classical.choose (hex_line p hp) else ((1, 0), 0)
    have hline_prim : ∀ p ∈ P_col, IsPrimDir (lineOf p).1 := fun p hp ↦ by
      dsimp only [lineOf]; split_ifs; exact (Classical.choose_spec (hex_line p hp)).1
    have hline_sub : ∀ p ∈ P_col, ∀ u ∈ S p, onLine (lineOf p) u := fun p hp ↦ by
      dsimp only [lineOf]; split_ifs; exact (Classical.choose_spec (hex_line p hp)).2
    set Lines := P_col.image lineOf; set M_L := Lines.card
    by_cases hM_le : M_L ≤ 1
    · left
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P_col.card)
      set ℓ := lineOf p₀
      have hall_eq : ∀ p ∈ P_col, lineOf p = ℓ := fun p hp ↦ by
        by_contra hne
        have : 1 < Lines.card := Finset.one_lt_card.mpr ⟨lineOf p,
          Finset.mem_image_of_mem lineOf hp, ℓ, Finset.mem_image_of_mem lineOf hp₀, hne⟩
        omega
      set Pts := B.filter (onLine ℓ)
      have hSp_sub : ∀ p ∈ P_col, S p ⊆ Pts := fun p hp u hu ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hall_eq p hp ▸ hline_sub p hp u hu⟩
      have hPts_ge2 : 2 ≤ Pts.card :=
        (Finset.mem_filter.mp hp₀).2.1.trans (Finset.card_le_card (hSp_sub p₀ hp₀))
      obtain ⟨u_min, hu_min, k_max, hPts_le, _, _, hkL, hparam, hstep⟩ :=
        line_box_geometry hL₁ hL₂ (hline_prim p₀ hp₀) (show 1 ≤ Pts.card by omega)
      change Pts.card ≤ k_max + 1 at hPts_le
      obtain ⟨u_step, hu_step_B, hst1, hst2⟩ := hstep (by omega)
      have hu_min_B : u_min ∈ B := (Finset.mem_filter.mp hu_min).1
      set d₁ : ℤ := a₁ * ℓ.1.1 + a₂ * ℓ.1.2
      have hd₁_eq : d₁ = f u_step - f u_min := by dsimp only [d₁, f]; rw [hst1, hst2]; ring
      by_cases hd0 : d₁ = 0
      · exfalso
        have hsub : P_col ⊆ P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u_min := fun p hp ↦ by
          obtain ⟨u, hu⟩ := Finset.card_pos.mp
            (show 0 < (S p).card by have := (Finset.mem_filter.mp hp).2.1; omega)
          obtain ⟨k, _, hu1, hu2⟩ := hparam u (hSp_sub p hp hu)
          have hfu : f u = f u_min := by
            have : f u - f u_min = (k : ℤ) * d₁ := by dsimp only [f, d₁]; rw [hu1, hu2]; ring
            rw [hd0, mul_zero] at this; linarith
          exact Finset.mem_filter.mpr ⟨hPcolP p hp, hfu ▸ (Finset.mem_filter.mp hu).2⟩
        have := (Finset.card_le_card hsub).trans (hcapP_u u_min hu_min_B); omega
      · have hd1_leH : d₁.natAbs ≤ H := by
          have := hB_val u_step hu_step_B; have := hB_val u_min hu_min_B
          dsimp only [f] at hd₁_eq; omega
        set P_badL := P_col.filter fun (p : ℕ) ↦ (p : ℤ) ∣ d₁
        have hbadL_le : P_badL.card ≤ K_P :=
          (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
            ⟨hPcolP p (Finset.mem_filter.mp hp).1,
              Int.ofNat_dvd_left.mp (Finset.mem_filter.mp hp).2⟩).trans
            (hcapP d₁.natAbs (Int.natAbs_pos.mpr hd0) hd1_leH)
        set P_good := P_col \ P_badL
        have hgood_card : 1 ≤ P_good.card := by
          have : P_good.card + P_badL.card = V₁ :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P_col)
          omega
        have hgood_deg : ∀ p ∈ P_good, (S p).card ≤ (L₁ * L₂) / p_min + 1 := fun p hp ↦ by
          have hp_col := (Finset.mem_sdiff.mp hp).1; have hpP := hPcolP p hp_col
          have hp_ndvd : ¬ (p : ℤ) ∣ d₁ := fun h ↦
            (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hp_col, h⟩)
          have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (hP_prime p hpP)
          let kOf : ℕ × ℕ → ℕ :=
            fun u ↦ if hu : u ∈ Pts then Classical.choose (hparam u hu) else 0
          have hkOf : ∀ u ∈ Pts, kOf u ≤ k_max ∧ (u.1 : ℤ) = u_min.1 + (kOf u : ℤ) * ℓ.1.1 ∧
              (u.2 : ℤ) = u_min.2 + (kOf u : ℤ) * ℓ.1.2 := fun u hu ↦ by
            dsimp only [kOf]; split_ifs; exact Classical.choose_spec (hparam u hu)
          let qMap : ℕ × ℕ → ℕ := fun u ↦ kOf u / p
          have hq_sub : (S p).image qMap ⊆ Finset.range (k_max / p + 1) := fun _ hy ↦ by
            rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
            exact Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.div_le_div_right (hkOf u (hSp_sub p hp_col hu)).1))
          have hq_inj : Set.InjOn qMap ((S p : Finset _) : Set _) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
            have hs1 := hkOf u₁ (hSp_sub p hp_col hu₁); have hs2 := hkOf u₂ (hSp_sub p hp_col hu₂)
            have hdiff : (p : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂) * d₁ := by
              rw [show ((kOf u₁ : ℤ) - kOf u₂) * d₁ = f u₁ - f u₂ by
                dsimp only [f, d₁]; rw [hs1.2.1, hs1.2.2, hs2.2.1, hs2.2.2]; ring]
              exact dvd_sub (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
            have hmod : kOf u₁ % p = kOf u₂ % p := by
              exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
                ((hp_primeZ.dvd_or_dvd hdiff).resolve_right hp_ndvd))
            have hk_eq : kOf u₁ = kOf u₂ := by
              have h1 := Nat.div_add_mod (kOf u₁) p; have h2 := Nat.div_add_mod (kOf u₂) p
              have hdiv : kOf u₁ / p = kOf u₂ / p := heq; rw [hdiv, hmod] at h1; omega
            rw [hk_eq] at hs1; exact Prod.ext (by omega) (by omega)
          have hcard_p := (Finset.card_image_of_injOn hq_inj).symm.trans_le
            ((Finset.card_le_card hq_sub).trans_eq (Finset.card_range _))
          have := (Nat.div_le_div_right (by omega : k_max ≤ L₁ * L₂)).trans
            (Nat.div_le_div_left (hP_ge p hpP) hp_min_pos); omega
        have hQ_le := bipartite_pair_cover_le (P := P_good) (Q := Q) (B := B)
          (fun p u ↦ (p : ℤ) ∣ f u) (R := (L₁ * L₂) / p_min + 1) (K_Q := K_Q) hgood_card
          (fun p hp q hq ↦ hcovPQ p (hPcolP p (Finset.mem_sdiff.mp hp).1) q hq)
          hgood_deg hcapQ_u
        have hsub : Q.card - K_Q ≤ K_Q * ((L₁ * L₂) / p_min) := by
          have : K_Q * ((L₁ * L₂) / p_min + 1) = K_Q * ((L₁ * L₂) / p_min) + K_Q := by ring
          omega
        have hmul1 : (Q.card - K_Q) * p_min ≤ K_Q * (L₁ * L₂) :=
          (Nat.mul_le_mul_right p_min hsub).trans
            (by rw [mul_assoc]; exact Nat.mul_le_mul_left K_Q (Nat.div_mul_le_self _ _))
        have := Nat.mul_le_mul_right (K_Q * (L₁ * L₂)) (by decide : 1 ≤ 25); linarith
    · right
      have hLines_prim : ∀ ℓ ∈ Lines, IsPrimDir ℓ.1 := fun _ hℓ ↦ by
        rcases Finset.mem_image.mp hℓ with ⟨p, hp, rfl⟩; exact hline_prim p hp
      have hinter : ∀ ℓ₁ ∈ Lines, ∀ ℓ₂ ∈ Lines, ℓ₁ ≠ ℓ₂ →
          ∃ u ∈ B, onLine ℓ₁ u ∧ onLine ℓ₂ u ∧
            (∀ u' ∈ B, onLine ℓ₁ u' → onLine ℓ₂ u' → u' = u) ∧
            (∀ p ∈ P_col, lineOf p = ℓ₁ ∨ lineOf p = ℓ₂ → (p : ℤ) ∣ f u) := by
        intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
        rcases Finset.mem_image.mp hℓ₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hℓ₂ with ⟨p₂, hp₂, rfl⟩
        obtain ⟨u, huB, hp₁u, hp₂u⟩ := hcovPP p₁ (hPcolP p₁ hp₁) p₂ (hPcolP p₂ hp₂)
          (fun h ↦ hne (congrArg lineOf h))
        have hu1 := hline_sub p₁ hp₁ u (Finset.mem_filter.mpr ⟨huB, hp₁u⟩)
        have hu2 := hline_sub p₂ hp₂ u (Finset.mem_filter.mpr ⟨huB, hp₂u⟩)
        have huniq : ∀ u' ∈ B, onLine (lineOf p₁) u' → onLine (lineOf p₂) u' → u' = u :=
          fun _ _ hu'1 hu'2 ↦ by
            by_contra hne_u
            exact hne (line_eq_of_two_mem (hline_prim p₁ hp₁) (hline_prim p₂ hp₂)
              hne_u hu'1 hu1 hu'2 hu2)
        refine ⟨u, huB, hu1, hu2, huniq, fun p hp hor ↦ ?_⟩
        rcases hor with heq1 | heq2
        · obtain ⟨u', hu'B, hpu', hp₂u'⟩ := hcovPP p (hPcolP p hp) p₂ (hPcolP p₂ hp₂)
            (fun h ↦ hne (heq1.symm.trans (congrArg lineOf h)))
          rwa [← huniq u' hu'B (heq1 ▸ hline_sub p hp u' (Finset.mem_filter.mpr ⟨hu'B, hpu'⟩))
            (hline_sub p₂ hp₂ u' (Finset.mem_filter.mpr ⟨hu'B, hp₂u'⟩))]
        · obtain ⟨u', hu'B, hpu', hp₁u'⟩ := hcovPP p (hPcolP p hp) p₁ (hPcolP p₁ hp₁)
            (fun h ↦ hne ((congrArg lineOf h).symm.trans heq2))
          rwa [← huniq u' hu'B (hline_sub p₁ hp₁ u' (Finset.mem_filter.mpr ⟨hu'B, hp₁u'⟩))
            (heq2 ▸ hline_sub p hp u' (Finset.mem_filter.mpr ⟨hu'B, hpu'⟩))]
      have hdir_inj : Set.InjOn Prod.fst (Lines : Set ((ℤ × ℤ) × ℤ)) := fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hfst ↦ by
        by_contra hne
        obtain ⟨u, _, hu1, hu2, _, _⟩ := hinter ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
        exact hne (Prod.ext hfst (by rw [← hu1, ← hu2, hfst]))
      let w : (ℤ × ℤ) × ℤ → ℕ := fun ℓ ↦ (P_col.filter fun p ↦ lineOf p = ℓ).card
      have hw_sum : ∑ ℓ ∈ Lines, w ℓ = V₁ := by
        dsimp only [w]; rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Lines, Finset.mem_image]
          exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨lineOf p, ⟨p, hp, rfl⟩, hp, rfl⟩⟩
        · intro ℓ₁ _ ℓ₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          exact fun p h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hw_pair : ∀ ℓ₁ ∈ Lines, ∀ ℓ₂ ∈ Lines, ℓ₁ ≠ ℓ₂ → w ℓ₁ + w ℓ₂ ≤ K_P :=
        fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne ↦ by
          obtain ⟨u, huB, _, _, _, hhit⟩ := hinter ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
          have hdisj : Disjoint (P_col.filter fun p ↦ lineOf p = ℓ₁)
              (P_col.filter fun p ↦ lineOf p = ℓ₂) := Finset.disjoint_left.mpr fun p h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [← Finset.card_union_of_disjoint hdisj]
          refine (Finset.card_le_card fun p hp ↦ ?_).trans (hcapP_u u huB)
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact Finset.mem_filter.mpr ⟨hPcolP p (Finset.mem_filter.mp h1).1,
              hhit p (Finset.mem_filter.mp h1).1 (Or.inl (Finset.mem_filter.mp h1).2)⟩
          · exact Finset.mem_filter.mpr ⟨hPcolP p (Finset.mem_filter.mp h2).1,
              hhit p (Finset.mem_filter.mp h2).1 (Or.inr (Finset.mem_filter.mp h2).2)⟩
      have hMK : 2 * V₁ ≤ M_L * K_P :=
        hw_sum ▸ pairwise_weight_cap_sum Lines w K_P (by omega) hw_pair
      set T₀ := Q.card / K_Q
      have hline_pts : ∀ ℓ ∈ Lines, T₀ ≤ (B.filter (onLine ℓ)).card := fun ℓ hℓ ↦ by
        rcases Finset.mem_image.mp hℓ with ⟨p₀, hp₀, rfl⟩
        have hsub : Q ⊆ (B.filter (onLine (lineOf p₀))).biUnion fun u ↦
            Q.filter fun (q : ℕ) ↦ (q : ℤ) ∣ f u := fun q hq ↦ by
          obtain ⟨u, huB, hp₀u, hqu⟩ := hcovPQ p₀ (hPcolP p₀ hp₀) q hq
          exact Finset.mem_biUnion.mpr ⟨u,
            Finset.mem_filter.mpr ⟨huB, hline_sub p₀ hp₀ u (Finset.mem_filter.mpr ⟨huB, hp₀u⟩)⟩,
            Finset.mem_filter.mpr ⟨hq, hqu⟩⟩
        have hQ_le := (Finset.card_le_card hsub).trans
          (Finset.card_biUnion_le_card_mul _ _ K_Q fun u hu ↦ hcapQ_u u (Finset.mem_filter.mp hu).1)
        exact Nat.div_le_of_le_mul (by linarith)
      have hcube_V₁ : (V₁ - K_P) * ((T₀ - 1) * (T₀ - 1)) ≤ (L₁ * L₂) * K_P :=
        collinear_lines_cube_bound hL₁ hL₂ hLines_prim hdir_inj hMK hline_pts
      exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hW_col K_P)).trans hcube_V₁
  · left
    have hdeg_nc : ∀ p ∈ P_nc, (S p).card ≤ (25 * (L₁ * L₂)) / p_min := fun p hp ↦ by
      have hp₀ := (Finset.mem_filter.mp hp).1; have hpP := (Finset.mem_sdiff.mp hp₀).1
      have hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂) := fun h ↦
        (Finset.mem_sdiff.mp hp₀).2 (Finset.mem_filter.mpr ⟨hpP, h⟩)
      exact ((Nat.le_div_iff_mul_le (hP_prime p hpP).pos).mpr
        (noncollinear_card_mul_prime_le hL₁ hL₂ (hP_prime p hpP) hnot
          (Finset.mem_filter.mp hp).2)).trans (Nat.div_le_div_left (hP_ge p hpP) hp_min_pos)
    have hQ_le := bipartite_pair_cover_le (P := P_nc) (Q := Q) (B := B)
      (fun p u ↦ (p : ℤ) ∣ f u) (R := (25 * (L₁ * L₂)) / p_min) (K_Q := K_Q) (by omega)
      (fun p hp q hq ↦ hcovPQ p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1 q hq)
      hdeg_nc hcapQ_u
    have hstep : (Q.card - K_Q) * p_min ≤ K_Q * (25 * (L₁ * L₂)) :=
      (Nat.mul_le_mul_right p_min
        (by omega : Q.card - K_Q ≤ K_Q * ((25 * (L₁ * L₂)) / p_min))).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left K_Q (Nat.div_mul_le_self _ _))
    linarith

/-! ### Asymptotic Asymmetric-Band Rank-2 Refutation -/

private theorem asym_branch1_real {n Qcard K_Q L p_min : ℕ} {α θ : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hKQ1 : 1 ≤ K_Q) (h8KQ : 8 * K_Q ≤ Qcard)
    (hQ_over_KQ : (1 / 8 : ℝ) * (n : ℝ) ^ (1 - θ - α) ≤ (Qcard : ℝ) / (K_Q : ℝ))
    (hpmin_real : (1 / 2 : ℝ) * (n : ℝ) ^ θ < (p_min : ℝ))
    (hB1 : (Qcard - K_Q) * p_min ≤ 25 * K_Q * L) :
    (1 / 800 : ℝ) * (n : ℝ) ^ (1 - α) ≤ (L : ℝ) := by
  have hKQ_pos : (0 : ℝ) < (K_Q : ℝ) := by exact_mod_cast hKQ1
  have hB1R : ((Qcard - K_Q : ℕ) : ℝ) * (p_min : ℝ) ≤ 25 * (K_Q : ℝ) * (L : ℝ) := by
    exact_mod_cast hB1
  have hQmK : (Qcard : ℝ) / 2 ≤ ((Qcard - K_Q : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : 8 * (K_Q : ℝ) ≤ (Qcard : ℝ) := by exact_mod_cast h8KQ
    linarith
  have hdiv : ((Qcard : ℝ) / (2 * (K_Q : ℝ))) * (p_min : ℝ) ≤ 25 * (L : ℝ) := by
    have h1 := (mul_le_mul_of_nonneg_right hQmK (Nat.cast_nonneg p_min)).trans hB1R
    have h2 : (Qcard : ℝ) / (2 * (K_Q : ℝ)) * (p_min : ℝ) * (K_Q : ℝ) =
        (Qcard : ℝ) / 2 * (p_min : ℝ) := by field_simp
    exact le_of_mul_le_mul_right (by linarith) hKQ_pos
  have hLHS : (1 / 32 : ℝ) * (n : ℝ) ^ (1 - α) ≤
      ((Qcard : ℝ) / (2 * (K_Q : ℝ))) * (p_min : ℝ) := by
    have h1 : (1 / 16 : ℝ) * (n : ℝ) ^ (1 - θ - α) ≤ (Qcard : ℝ) / (2 * (K_Q : ℝ)) := by
      rw [show (Qcard : ℝ) / (2 * (K_Q : ℝ)) = ((Qcard : ℝ) / (K_Q : ℝ)) / 2 by ring]
      linarith
    have h2 := mul_le_mul h1 hpmin_real.le (by positivity) (by positivity)
    rw [show (1 / 16 : ℝ) * (n : ℝ) ^ (1 - θ - α) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ) =
        (1 / 32 : ℝ) * ((n : ℝ) ^ (1 - θ - α) * (n : ℝ) ^ θ) by ring,
      ← Real.rpow_add hn_pos, show 1 - θ - α + θ = 1 - α by ring] at h2
    exact h2
  linarith

private theorem asym_branch2_real {n Pcard Qcard K_P K_Q L : ℕ} {α θ : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hKP1 : 1 ≤ K_P) (hKQ1 : 1 ≤ K_Q)
    (h8KP : 8 * K_P ≤ Pcard) (h8KQ : 8 * K_Q ≤ Qcard)
    (hP_over_KP : (1 / 8 : ℝ) * (n : ℝ) ^ (θ - α) ≤ (Pcard : ℝ) / (K_P : ℝ))
    (hQ_over_KQ : (1 / 8 : ℝ) * (n : ℝ) ^ (1 - θ - α) ≤ (Qcard : ℝ) / (K_Q : ℝ))
    (hB2 : ((Pcard - 2 * K_P) / 2 - K_P) * ((Qcard / K_Q - 1) * (Qcard / K_Q - 1)) ≤ L * K_P) :
    (1 / 65536 : ℝ) * (n : ℝ) ^ (2 - θ - 3 * α) ≤ (L : ℝ) := by
  set W := (Pcard - 2 * K_P) / 2
  have hKP_pos : (0 : ℝ) < (K_P : ℝ) := by exact_mod_cast hKP1
  have hKQ_pos : (0 : ℝ) < (K_Q : ℝ) := by exact_mod_cast hKQ1
  have hB2R : ((W - K_P : ℕ) : ℝ) *
      (((Qcard / K_Q - 1 : ℕ) : ℝ) * ((Qcard / K_Q - 1 : ℕ) : ℝ)) ≤ (L : ℝ) * (K_P : ℝ) := by
    exact_mod_cast hB2
  have hWmK : (Pcard : ℝ) / 8 ≤ ((W - K_P : ℕ) : ℝ) := by
    have hnat : Pcard ≤ 8 * (W - K_P) := by omega
    have hreal : (Pcard : ℝ) ≤ 8 * ((W - K_P : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hQdiv : (Qcard : ℝ) / (2 * (K_Q : ℝ)) ≤ ((Qcard / K_Q - 1 : ℕ) : ℝ) := by
    have hq1 : 1 ≤ Qcard / K_Q := (Nat.le_div_iff_mul_le hKQ1).mpr (by omega)
    have := Nat.div_add_mod Qcard K_Q; have := Nat.mod_lt Qcard hKQ1
    have hlt : (Qcard : ℝ) < (K_Q : ℝ) * ((Qcard / K_Q : ℕ) : ℝ) + (K_Q : ℝ) := by
      exact_mod_cast (by omega : Qcard < K_Q * (Qcard / K_Q) + K_Q)
    have h8 : 8 * (K_Q : ℝ) ≤ (Qcard : ℝ) := by exact_mod_cast h8KQ
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K_Q : ℝ)), Nat.cast_sub hq1, Nat.cast_one]
    linarith
  have hLHS : ((Pcard : ℝ) / (8 * (K_P : ℝ))) * ((Qcard : ℝ) / (2 * (K_Q : ℝ))) ^ 2 ≤ (L : ℝ) := by
    have h1 := (mul_le_mul hWmK (mul_le_mul hQdiv hQdiv (by positivity) (Nat.cast_nonneg _))
      (by positivity) (Nat.cast_nonneg _)).trans hB2R
    have h2 : (Pcard : ℝ) / (8 * (K_P : ℝ)) * ((Qcard : ℝ) / (2 * (K_Q : ℝ))) ^ 2 * (K_P : ℝ) =
        (Pcard : ℝ) / 8 * ((Qcard : ℝ) / (2 * (K_Q : ℝ)) * ((Qcard : ℝ) / (2 * (K_Q : ℝ)))) := by
      field_simp
    exact le_of_mul_le_mul_right (by linarith) hKP_pos
  have hP1 : (1 / 64 : ℝ) * (n : ℝ) ^ (θ - α) ≤ (Pcard : ℝ) / (8 * (K_P : ℝ)) := by
    rw [show (Pcard : ℝ) / (8 * (K_P : ℝ)) = ((Pcard : ℝ) / (K_P : ℝ)) / 8 by ring]
    linarith
  have hQ1 : (1 / 16 : ℝ) * (n : ℝ) ^ (1 - θ - α) ≤ (Qcard : ℝ) / (2 * (K_Q : ℝ)) := by
    rw [show (Qcard : ℝ) / (2 * (K_Q : ℝ)) = ((Qcard : ℝ) / (K_Q : ℝ)) / 2 by ring]
    linarith
  have hQ2 := pow_le_pow_left₀ (by positivity) hQ1 2
  have hmul := mul_le_mul hP1 hQ2 (by positivity) (by positivity)
  have hexp : ((n : ℝ) ^ (1 - θ - α)) ^ (2 : ℕ) = (n : ℝ) ^ ((1 - θ - α) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  rw [mul_pow, hexp,
    show (1 / 64 : ℝ) * (n : ℝ) ^ (θ - α) * ((1 / 16 : ℝ) ^ 2 * (n : ℝ) ^ ((1 - θ - α) * 2)) =
      (1 / 16384 : ℝ) * ((n : ℝ) ^ (θ - α) * (n : ℝ) ^ ((1 - θ - α) * 2)) by ring,
    ← Real.rpow_add hn_pos, show θ - α + (1 - θ - α) * 2 = 2 - θ - 3 * α by ring] at hmul
  have hle : (1 / 65536 : ℝ) * (n : ℝ) ^ (2 - θ - 3 * α) ≤
      (1 / 16384 : ℝ) * (n : ℝ) ^ (2 - θ - 3 * α) := by
    nlinarith [Real.rpow_nonneg hn_pos.le (2 - θ - 3 * α)]
  exact (hle.trans hmul).trans hLHS

/-- Sharp zero-bounded-scale rank-2 refutation of Umans and Wang's
`BoundedRankStrongDivisorConjecture 2 α β` across the full asymmetric range `0 < α < 1 / 2` and
`2 * β < min (1 - α) (2 - 4 * α)` (upgrading `3 / 2 - 3 * α` to `2 - 4 * α` and reaching every
`β < 1 / 3` at `α = 1 / 3`). -/
theorem not_boundedRankStrongDivisorConjecture_two_asymmetric
    (α β : ℝ) (hα₀ : 0 < α) (hα_half : α < 1 / 2)
    (hβ : 2 * β < min (1 - α) (2 - 4 * α)) :
    ¬ BoundedRankStrongDivisorConjecture 2 α β := by
  have hβ₁ : 2 * β < 1 - α := lt_of_lt_of_le hβ (min_le_left _ _)
  have hβ₂ : 2 * β < 2 - 4 * α := lt_of_lt_of_le hβ (min_le_right _ _)
  set θ : ℝ := min (1 / 2) (α + (2 - 4 * α - 2 * β) / 2)
  have hθ_gt_α : α < θ := lt_min hα_half (by linarith)
  have hθ_pos : 0 < θ := lt_trans hα₀ hθ_gt_α
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have h1mθ_gt_α : α < 1 - θ := by linarith
  have hβ_asym : 2 * β < 2 - θ - 3 * α := by
    have : θ ≤ α + (2 - 4 * α - 2 * β) / 2 := min_le_right _ _
    linarith
  have hP_band := ((tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num))
  have hQ_band := ((tendsto_rpow_atTop h1mθ_pos).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num))
  have hP_cap := eventually_card_scaledPrimeBand_divisors_le
    (lam := 1 / 2) (θ := θ) (α := α) (C := 2 / θ) (by norm_num) hθ_pos
    (by rw [div_lt_div_iff_of_pos_right hθ_pos]; norm_num)
  have hQ_cap := eventually_card_scaledPrimeBand_divisors_le
    (lam := 1 / 2) (θ := 1 - θ) (α := α) (C := 2 / (1 - θ)) (by norm_num) h1mθ_pos
    (by rw [div_lt_div_iff_of_pos_right h1mθ_pos]; norm_num)
  have hP_ratio := eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := θ)
    (c := 1 / 64) (by norm_num) hθ_gt_α
  have hQ_ratio := eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := 1 - θ)
    (c := 1 / 64) (by norm_num) h1mθ_gt_α
  have hKP_ge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ (2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) := by
    have h := (isLittleO_log_rpow_atTop hα₀).bound (c := 2 / θ) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), tendsto_natCast_atTop_atTop.eventually h]
      with n hn hln
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hln
    exact (le_div_iff₀ hlog_pos).mpr (by linarith)
  have hKQ_ge1 : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ (2 / (1 - θ)) * (n : ℝ) ^ α / Real.log (n : ℝ) := by
    have h := (isLittleO_log_rpow_atTop hα₀).bound (c := 2 / (1 - θ)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), tendsto_natCast_atTop_atTop.eventually h]
      with n hn hln
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hln
    exact (le_div_iff₀ hlog_pos).mpr (by linarith)
  have hP_ge64 : ∀ᶠ n : ℕ in Filter.atTop,
      64 ≤ (1 / (4 * θ)) * (n : ℝ) ^ θ / Real.log (n : ℝ) := by
    have h := (isLittleO_log_rpow_atTop hθ_pos).bound (c := 1 / (256 * θ)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), tendsto_natCast_atTop_atTop.eventually h]
      with n hn hln
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hln
    rw [le_div_iff₀ hlog_pos]
    have h64 : 64 * (1 / (256 * θ) * (n : ℝ) ^ θ) = 1 / (4 * θ) * (n : ℝ) ^ θ := by
      field_simp; ring
    linarith
  have hQ_ge64 : ∀ᶠ n : ℕ in Filter.atTop,
      64 ≤ (1 / (4 * (1 - θ))) * (n : ℝ) ^ (1 - θ) / Real.log (n : ℝ) := by
    have h := (isLittleO_log_rpow_atTop h1mθ_pos).bound (c := 1 / (256 * (1 - θ))) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), tendsto_natCast_atTop_atTop.eventually h]
      with n hn hln
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hln
    rw [le_div_iff₀ hlog_pos]
    have h64 : 64 * (1 / (256 * (1 - θ)) * (n : ℝ) ^ (1 - θ)) =
        1 / (4 * (1 - θ)) * (n : ℝ) ^ (1 - θ) := by
      field_simp; ring
    linarith
  have hlt1 := eventually_rpow_lt_const_mul_rpow (c := 1 / 800) (by norm_num) hβ₁
  have hlt2 := eventually_rpow_lt_const_mul_rpow (c := 1 / 65536) (by norm_num) hβ_asym
  have hev := ((((((((((Filter.eventually_ge_atTop (16 : ℕ)).and hP_band).and hQ_band).and
    hP_cap).and hQ_cap).and hP_ratio).and hQ_ratio).and (hKP_ge1.and hKQ_ge1)).and
    (hP_ge64.and hQ_ge64)).and (hlt1.and hlt2))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  rintro ⟨_, _, _, hconj⟩
  obtain ⟨n, hn, S, T, hrank, hSne, hTne, _, _, _, _, hvS, _, hpS, hpT, hdiv⟩ := hconj N₀
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn16, hPb⟩, hQb⟩, hPc⟩, hQc⟩, hPr⟩, hQr⟩, ⟨hKP1r, hKQ1r⟩⟩,
    ⟨hP64r, hQ64r⟩⟩, ⟨h1lt, h2lt⟩⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rcases S with ⟨_ | ⟨p₁, cs₁⟩⟩; · exact hSne rfl
  rcases T with ⟨_ | ⟨p₂, cs₂⟩⟩; · exact hTne rfl
  have hcs₁ : cs₁ = [] := List.eq_nil_of_length_eq_zero (by
    simp only [GeneralizedAP.dim_eq_length, List.length_cons] at hrank; omega)
  have hcs₂ : cs₂ = [] := List.eq_nil_of_length_eq_zero (by
    simp only [GeneralizedAP.dim_eq_length, List.length_cons] at hrank; omega)
  subst hcs₁ hcs₂
  set L₁ := p₁.bound + 1; set L₂ := p₂.bound + 1
  have hL_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    rw [Nat.cast_mul]
    simp only [GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil, mul_one] at hpS hpT
    exact (mul_le_mul hpS hpT (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)).trans_eq
      (by rw [← Real.rpow_add hn_pos, ← two_mul])
  set c : ℤ := (p₁.start : ℤ) - (p₂.start : ℤ)
  set a₁ : ℤ := (p₁.step : ℤ); set a₂ : ℤ := -(p₂.step : ℤ)
  set H : ℕ := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  set P := scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)
  set Q := scaledPrimeBand (1 / 2) ((n : ℝ) ^ (1 - θ))
  set K_P : ℕ := ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  set K_Q : ℕ := ⌊(2 / (1 - θ)) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  set p_min : ℕ := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ⌋₊ + 1
  have hP_ge : (1 / (4 * θ)) * (n : ℝ) ^ θ / Real.log (n : ℝ) ≤ (P.card : ℝ) := by
    dsimp only [Function.comp_apply] at hPb
    rw [Real.log_rpow hn_pos] at hPb
    have : 1 / 4 * (n : ℝ) ^ θ / (θ * Real.log (n : ℝ)) =
        1 / (4 * θ) * (n : ℝ) ^ θ / Real.log (n : ℝ) := by ring
    linarith
  have hQ_ge : (1 / (4 * (1 - θ))) * (n : ℝ) ^ (1 - θ) / Real.log (n : ℝ) ≤ (Q.card : ℝ) := by
    dsimp only [Function.comp_apply] at hQb
    rw [Real.log_rpow hn_pos] at hQb
    have : 1 / 4 * (n : ℝ) ^ (1 - θ) / ((1 - θ) * Real.log (n : ℝ)) =
        1 / (4 * (1 - θ)) * (n : ℝ) ^ (1 - θ) / Real.log (n : ℝ) := by field_simp
    linarith
  have hKP_le : (K_P : ℝ) ≤ (2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hKQ_le : (K_Q : ℝ) ≤ (2 / (1 - θ)) * (n : ℝ) ^ α / Real.log (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hKP1 : 1 ≤ K_P := Nat.le_floor (by simpa only [Nat.cast_one] using hKP1r)
  have hKQ1 : 1 ≤ K_Q := Nat.le_floor (by simpa only [Nat.cast_one] using hKQ1r)
  have hP64 : 64 ≤ P.card := by exact_mod_cast (hP64r.trans hP_ge)
  have hQ64 : 64 ≤ Q.card := by exact_mod_cast (hQ64r.trans hQ_ge)
  have hP_over_KP : (1 / 8 : ℝ) * (n : ℝ) ^ (θ - α) ≤ (P.card : ℝ) / (K_P : ℝ) := by
    have hKP_pos : (0 : ℝ) < (K_P : ℝ) := by exact_mod_cast hKP1
    have h1 := (div_le_div_of_nonneg_right hP_ge (by positivity :
        0 ≤ (2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ))).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg P.card) hKP_pos hKP_le)
    rw [show 1 / (4 * θ) * (n : ℝ) ^ θ / Real.log (n : ℝ) /
        (2 / θ * (n : ℝ) ^ α / Real.log (n : ℝ)) = (1 / 8 : ℝ) * (n : ℝ) ^ (θ - α) by
      rw [Real.rpow_sub hn_pos]
      have : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
      field_simp; ring] at h1
    exact h1
  have hQ_over_KQ : (1 / 8 : ℝ) * (n : ℝ) ^ (1 - θ - α) ≤ (Q.card : ℝ) / (K_Q : ℝ) := by
    have hKQ_pos : (0 : ℝ) < (K_Q : ℝ) := by exact_mod_cast hKQ1
    have h1 := (div_le_div_of_nonneg_right hQ_ge (by positivity :
        0 ≤ (2 / (1 - θ)) * (n : ℝ) ^ α / Real.log (n : ℝ))).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg Q.card) hKQ_pos hKQ_le)
    have hpow_sub : (n : ℝ) ^ (1 - θ - α) = (n : ℝ) ^ (1 - θ) / (n : ℝ) ^ α :=
      Real.rpow_sub hn_pos (1 - θ) α
    rw [show 1 / (4 * (1 - θ)) * (n : ℝ) ^ (1 - θ) / Real.log (n : ℝ) /
        (2 / (1 - θ) * (n : ℝ) ^ α / Real.log (n : ℝ)) = (1 / 8 : ℝ) * (n : ℝ) ^ (1 - θ - α) by
      rw [hpow_sub]
      have : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
      field_simp; ring] at h1
    exact h1
  have h8KP : 8 * K_P ≤ P.card := by
    have h1 : (8 : ℝ) ≤ (P.card : ℝ) / (K_P : ℝ) := by
      have hratio : (64 : ℝ) < (n : ℝ) ^ (θ - α) := by
        rw [Real.rpow_sub hn_pos, lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos α)]; linarith
      linarith
    have hKP_pos : (0 : ℝ) < (K_P : ℝ) := by exact_mod_cast hKP1
    exact_mod_cast (le_div_iff₀ hKP_pos).mp h1
  have h8KQ : 8 * K_Q ≤ Q.card := by
    have h1 : (8 : ℝ) ≤ (Q.card : ℝ) / (K_Q : ℝ) := by
      have hratio : (64 : ℝ) < (n : ℝ) ^ (1 - θ - α) := by
        rw [Real.rpow_sub hn_pos, lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos α)]; linarith
      linarith
    have hKQ_pos : (0 : ℝ) < (K_Q : ℝ) := by exact_mod_cast hKQ1
    exact_mod_cast (le_div_iff₀ hKQ_pos).mp h1
  have hB_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H := by
    intro u hu; rcases Finset.mem_product.mp hu with ⟨hu1, hu2⟩
    set s := p₁.start + u.1 * p₁.step; set t := p₂.start + u.2 * p₂.step
    have hs : s ∈ (GeneralizedAP.mk [p₁]).toFinset := GeneralizedAP.toFinset_singleton p₁ ▸
      ArithProg.mem_toFinset.mpr ⟨u.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp hu1), rfl⟩
    have ht : t ∈ (GeneralizedAP.mk [p₂]).toFinset := GeneralizedAP.toFinset_singleton p₂ ▸
      ArithProg.mem_toFinset.mpr ⟨u.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp hu2), rfl⟩
    have hval_eq : c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) = (s : ℤ) - (t : ℤ) := by
      dsimp only [c, a₁, a₂, s, t]; push_cast; ring
    have hpos : (0 : ℤ) < (s : ℤ) - (t : ℤ) := hdiv.1 _ ⟨s, hs, t, ht, rfl⟩
    have hle_H : s - t ≤ H := Nat.le_floor ((Nat.cast_le.mpr (Nat.sub_le s t)).trans (hvS s hs).2)
    rw [hval_eq]; exact ⟨hpos, by omega⟩
  have hcov_prod : ∀ p q : ℕ, 0 < p → 0 < q → p * q ≤ n →
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (q : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) := fun p q hp0 hq0 hpq ↦ by
    obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hdvd⟩ := hdiv.2 (p * q) (Nat.mul_pos hp0 hq0) hpq
    rw [GeneralizedAP.toFinset_singleton] at hs ht
    obtain ⟨j₁, hj₁, rfl⟩ := ArithProg.mem_toFinset.mp hs
    obtain ⟨j₂, hj₂, rfl⟩ := ArithProg.mem_toFinset.mp ht
    have hid : c + a₁ * (j₁ : ℤ) + a₂ * (j₂ : ℤ) =
        ((p₁.start + j₁ * p₁.step : ℕ) : ℤ) - ((p₂.start + j₂ * p₂.step : ℕ) : ℤ) := by
      dsimp only [c, a₁, a₂]; push_cast; ring
    exact ⟨(j₁, j₂), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj₁),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj₂)⟩,
      by rw [hid]; exact dvd_trans (by exact_mod_cast dvd_mul_right p q) hdvd,
      by rw [hid]; exact dvd_trans (by exact_mod_cast dvd_mul_left q p) hdvd⟩
  have hcovPP : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p₁ : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (p₂ : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) := fun q₁ hq₁ q₂ hq₂ _ ↦ by
    have hpq : q₁ * q₂ ≤ n := by
      exact_mod_cast (show ((q₁ * q₂ : ℕ) : ℝ) ≤ (n : ℝ) by
        rw [Nat.cast_mul]
        have h1 := mul_le_mul (mem_scaledPrimeBand_le (by positivity) hq₁)
          (mem_scaledPrimeBand_le (by positivity) hq₂) (Nat.cast_nonneg _) (by positivity)
        rw [← Real.rpow_add hn_pos] at h1
        exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
          (by linarith : θ + θ ≤ 1)).trans_eq (Real.rpow_one _)))
    exact hcov_prod q₁ q₂ (mem_scaledPrimeBand_prime hq₁).pos
      (mem_scaledPrimeBand_prime hq₂).pos hpq
  have hcovPQ : ∀ p ∈ P, ∀ q ∈ Q,
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (q : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) := fun p hp q hq ↦ by
    have hpq : p * q ≤ n := by
      exact_mod_cast (show ((p * q : ℕ) : ℝ) ≤ (n : ℝ) by
        rw [Nat.cast_mul]
        have h1 := mul_le_mul (mem_scaledPrimeBand_le (by positivity) hp)
          (mem_scaledPrimeBand_le (by positivity) hq) (Nat.cast_nonneg _) (by positivity)
        rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one] at h1; exact h1)
    exact hcov_prod p q (mem_scaledPrimeBand_prime hp).pos (mem_scaledPrimeBand_prime hq).pos hpq
  have hpmin_real : (1 / 2 : ℝ) * (n : ℝ) ^ θ < (p_min : ℝ) := by
    dsimp only [p_min]; exact_mod_cast Nat.lt_floor_add_one _
  rcases rank2_asymmetric_semiprime_cover_lower_bound (Nat.succ_pos _) (Nat.succ_pos _)
    (by omega : 2 ≤ P.card) (by omega : 1 ≤ Q.card)
    (fun _ hp ↦ mem_scaledPrimeBand_prime hp)
    (fun p hp ↦ Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1)
    hB_val
    (fun m hm1 hmH ↦ hPc m hm1 ((Nat.cast_le.mpr hmH).trans (Nat.floor_le (Real.exp_nonneg _))))
    (fun m hm1 hmH ↦ hQc m hm1 ((Nat.cast_le.mpr hmH).trans (Nat.floor_le (Real.exp_nonneg _))))
    hcovPP hcovPQ with hB1 | hB2
  · linarith [asym_branch1_real hn_pos hKQ1 h8KQ hQ_over_KQ hpmin_real hB1, hL_le, h1lt]
  · linarith [asym_branch2_real hn_pos hKP1 hKQ1 h8KP h8KQ hP_over_KP hQ_over_KQ hB2, hL_le, h2lt]

/-- Explicit corollary at `α = 1 / 3`: zero-bounded-scale rank-2 refutation reaches every
`β < 1 / 3` right up to the parabolic barrier. -/
theorem not_boundedRankStrongDivisorConjecture_two_one_third (β : ℝ) (hβ : β < 1 / 3) :
    ¬ BoundedRankStrongDivisorConjecture 2 (1 / 3) β :=
  not_boundedRankStrongDivisorConjecture_two_asymmetric (1 / 3) β (by norm_num) (by norm_num)
    (by rw [min_eq_left (by norm_num)]; linarith)

end Papers.rank2_umans_wang_refutation

end
