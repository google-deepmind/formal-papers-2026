module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.NestedCapDefs

import Mathlib.Tactic

/-!
# Exact `GU_1` Monomial Counts and Local Vanishing Rank Upper Bound

Defines the nested-cap order-1 interpolation basis `gu1Monomials`, exact counts `gu1Dim`,
`gu1L0`, `gu1LocalRank`, and `gu1ParamA`, and proves the local vanishing rank upper bound
`C(mu, B_1)` via triangular shifted basis reduction.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 4: Exact `GU_1` Counts, Local Vanishing Rank, and Lemma 3.1 -/

/-- Exact upper bound on `i₀` for fixed `i₁` in `GU_1(K, T, m, B₁)`. -/
@[expose] def gu1I0Max (K T m i₁ : ℕ) : ℕ :=
  if (K - 2) * i₁ ≤ m * T - 1 then (m * T - 1 - (K - 2) * i₁) / (K - 1) else 0

/-- Whether `(i₁, i₀)` is feasible in `GU_1(K, T, m, B₁)`. -/
@[expose] def gu1PairOk (K T m B₁ i₁ i₀ : ℕ) : Prop :=
  i₁ ≤ B₁ ∧ (K - 1) * i₀ + (K - 2) * i₁ ≤ m * T - 1

instance (K T m B₁ i₁ i₀ : ℕ) : Decidable (gu1PairOk K T m B₁ i₁ i₀) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Finite set of all monomial exponent triples `(i₁, i₀, ix)` in `V₁(m T - 1, B₁)`. -/
@[expose] def gu1Monomials (K T m B₁ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (B₁ + 1)).biUnion fun i₁ =>
    if (K - 2) * i₁ ≤ m * T - 1 then
      (Finset.range (gu1I0Max K T m i₁ + 1)).biUnion fun i₀ =>
        (Finset.range (m * T - (K - 1) * i₀ - (K - 2) * i₁)).image fun ix => (i₁, i₀, ix)
    else ∅

lemma mem_gu1Monomials {K T m B₁ : ℕ} (hK : 2 ≤ K) (hmT : 1 ≤ m * T) {t : ℕ × ℕ × ℕ} :
    t ∈ gu1Monomials K T m B₁ ↔
      t.1 ≤ B₁ ∧ t.2.2 + (K - 1) * t.2.1 + (K - 2) * t.1 ≤ m * T - 1 := by
  rcases t with ⟨i₁, i₀, ix⟩
  simp only [gu1Monomials, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, hmem⟩
    split_ifs at hmem with hle
    · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq] at hmem
      rcases hmem with ⟨b, hb, c, hc, rfl, rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have hK1 : 0 < K - 1 := by omega
      have hbm : (K - 1) * b ≤ m * T - 1 - (K - 2) * a := by
        unfold gu1I0Max at hb
        rw [ite_eq_left hle] at hb
        have hq : b ≤ (m * T - 1 - (K - 2) * a) / (K - 1) := by omega
        calc (K - 1) * b ≤ (K - 1) * ((m * T - 1 - (K - 2) * a) / (K - 1)) :=
          Nat.mul_le_mul_left _ hq
          _ ≤ m * T - 1 - (K - 2) * a := Nat.mul_div_le _ _
      omega
    · simp at hmem
  · rintro ⟨hi₁, hwt⟩
    refine ⟨i₁, by omega, ?_⟩
    have hle : (K - 2) * i₁ ≤ m * T - 1 := by omega
    rw [ite_eq_left hle]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    have hK1 : 0 < K - 1 := by omega
    have hi₀_le : i₀ ≤ gu1I0Max K T m i₁ := by
      unfold gu1I0Max
      rw [ite_eq_left hle]
      exact (Nat.le_div_iff_mul_le hK1).mpr (by rw [mul_comm]; omega)
    exact ⟨i₀, by omega, ix, by omega, trivial, rfl, rfl⟩

/-- Dimension `N = dim_F V₁(m T - 1, B₁)` computed directly as an exact closed integer sum. -/
@[expose] def gu1Dim (K T m B₁ : ℕ) : ℕ :=
  ∑ i₁ ∈ Finset.range (B₁ + 1),
    if (K - 2) * i₁ ≤ m * T - 1 then
      let i0m := (m * T - 1 - (K - 2) * i₁) / (K - 1)
      let base := m * T - (K - 2) * i₁
      (i0m + 1) * base - (K - 1) * (i0m * (i0m + 1) / 2)
    else 0

/-- Exact `S_{i₀} = ∑_{(i₁, i₀, ix) ∈ V₁} i₀` for the triangular parametric ansatz. -/
@[expose] def gu1Si0 (K T m B₁ : ℕ) : ℕ :=
  ∑ i₁ ∈ Finset.range (B₁ + 1),
    if (K - 2) * i₁ ≤ m * T - 1 then
      let i0m := (m * T - 1 - (K - 2) * i₁) / (K - 1)
      let base := m * T - (K - 2) * i₁
      base * (i0m * (i0m + 1) / 2) - (K - 1) * (i0m * (i0m + 1) * (2 * i0m + 1) / 6)
    else 0

/-- Maximum total `Y`-degree `L₀ = max (i₀ + i₁)` over `V₁(m T - 1, B₁)`. -/
@[expose] def gu1L0 (K T m B₁ : ℕ) : ℕ :=
  (Finset.range (B₁ + 1)).sup fun i₁ =>
    if (K - 2) * i₁ ≤ m * T - 1 then gu1I0Max K T m i₁ + i₁ else 0

/-- Maximum `Y₀`-degree `max_{i₀}` over `V₁(m T - 1, B₁)`. -/
@[expose] def gu1MaxI0 (K T m B₁ : ℕ) : ℕ :=
  (Finset.range (B₁ + 1)).sup fun i₁ =>
    if (K - 2) * i₁ ≤ m * T - 1 then gu1I0Max K T m i₁ else 0

/-- Automatic Taylor vanishing order `ord(i₀, i₁) = i₀ + min(i₀, B₁ - i₁)`. -/
@[expose] def gu1Ord (B₁ i₀ i₁ : ℕ) : ℕ :=
  i₀ + min i₀ (B₁ - i₁)

/-- Exact local vanishing rank `C(m, B₁)` per domain point `x ∈ D`. -/
@[expose] def gu1LocalRank (K T m B₁ : ℕ) : ℕ :=
  ∑ i₁ ∈ Finset.range (B₁ + 1),
    if (K - 2) * i₁ ≤ m * T - 1 then
      ∑ i₀ ∈ Finset.range (gu1I0Max K T m i₁ + 1), (m - gu1Ord B₁ i₀ i₁)
    else 0

/-- Exact parametric `z`-degree `A_rect` (rectangular ansatz). -/
@[expose] def gu1ARect (n K T m B₁ : ℕ) : ℕ :=
  let N := gu1Dim K T m B₁
  let C := gu1LocalRank K T m B₁
  let margin := N - n * C
  (gu1MaxI0 K T m B₁ * n * C) / margin + 1

/-- Exact parametric `z`-degree `A_tri` (triangular ansatz). -/
@[expose] def gu1ATri (n K T m B₁ : ℕ) : ℕ :=
  let N := gu1Dim K T m B₁
  let C := gu1LocalRank K T m B₁
  let margin := N - n * C
  let S := gu1Si0 K T m B₁
  max (gu1MaxI0 K T m B₁) (S / margin)

/-- Exact parametric `z`-degree `A = min(A_rect, A_tri)` of Lemma 3.1. -/
@[expose] def gu1ParamA (n K T m B₁ : ℕ) : ℕ :=
  min (gu1ARect n K T m B₁) (gu1ATri n K T m B₁)

lemma sum_range_id_eq (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), i = M * (M + 1) / 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨q1, hq1⟩ := (Nat.even_mul_succ_self k).two_dvd
    obtain ⟨q2, hq2⟩ := (Nat.even_mul_succ_self (k + 1)).two_dvd
    have hlin : 2 * q2 = 2 * q1 + 2 * (k + 1) := by rw [← hq2, ← hq1]; ring
    have hq : q2 = q1 + (k + 1) := by omega
    rw [hq1, hq2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), hq]

private lemma sum_range_sq_eq (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), i * i = M * (M + 1) * (2 * M + 1) / 6 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h6 : 6 ∣ k * (k + 1) * (2 * k + 1) := by
      have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      have h3 : 3 ∣ k * (k + 1) * (2 * k + 1) := by
        have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hm with h | h | h
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
        · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
      have h2' : 2 ∣ k * (k + 1) * (2 * k + 1) := dvd_mul_of_dvd_left h2 _
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2' h3
    have h6' : 6 ∣ (k + 1) * (k + 2) * (2 * (k + 1) + 1) := by
      have h2 : 2 ∣ (k + 1) * (k + 2) := (Nat.even_mul_succ_self (k + 1)).two_dvd
      have h3 : 3 ∣ (k + 1) * (k + 2) * (2 * (k + 1) + 1) := by
        have hm : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
        rcases hm with h | h | h
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
        · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3)
        (dvd_mul_of_dvd_left h2 _) h3
    obtain ⟨q1, hq1⟩ := h6
    obtain ⟨q2, hq2⟩ := h6'
    have hlin : 6 * q2 = 6 * q1 + 6 * ((k + 1) * (k + 1)) := by
      rw [← hq2, ← hq1]; ring
    have hq : q2 = q1 + (k + 1) * (k + 1) := by omega
    rw [hq1, hq2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 6),
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 6), hq]

lemma gu1Monomials_card {K T m B₁ : ℕ} (_hK : 2 ≤ K) (_hmT : 1 ≤ m * T) :
    (gu1Monomials K T m B₁).card = gu1Dim K T m B₁ := by
  unfold gu1Monomials gu1Dim
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i₁ _ => ?_
    split_ifs with hle
    · rw [Finset.card_biUnion]
      · have hci : ∀ i₀ ∈ Finset.range (gu1I0Max K T m i₁ + 1),
            ((Finset.range (m * T - (K - 1) * i₀ - (K - 2) * i₁)).image
              fun ix => (i₁, i₀, ix)).card = m * T - (K - 1) * i₀ - (K - 2) * i₁ := by
          intro i₀ _
          rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]
        rw [Finset.sum_congr rfl hci]
        set i0m := (m * T - 1 - (K - 2) * i₁) / (K - 1)
        set base := m * T - (K - 2) * i₁
        have hi0m_eq : gu1I0Max K T m i₁ = i0m := by unfold gu1I0Max; rw [ite_eq_left hle]
        rw [hi0m_eq]
        have hterm : ∀ i₀ ∈ Finset.range (i0m + 1),
            m * T - (K - 1) * i₀ - (K - 2) * i₁ = base - (K - 1) * i₀ := fun i₀ _ => by omega
        rw [Finset.sum_congr rfl hterm]
        have hle_i : ∀ i₀ ∈ Finset.range (i0m + 1), (K - 1) * i₀ ≤ base := by
          intro i₀ hi₀
          have hi₀' : i₀ ≤ i0m := by simpa [Finset.mem_range] using hi₀
          have hmul : (K - 1) * i0m ≤ m * T - 1 - (K - 2) * i₁ := Nat.mul_div_le _ _
          have h1 : (K - 1) * i₀ ≤ (K - 1) * i0m := Nat.mul_le_mul_left _ hi₀'
          omega
        have hsum_add :
            (∑ i₀ ∈ Finset.range (i0m + 1), (base - (K - 1) * i₀)) +
            (∑ i₀ ∈ Finset.range (i0m + 1), (K - 1) * i₀) =
            ∑ _i₀ ∈ Finset.range (i0m + 1), base := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i₀ hi₀ => Nat.sub_add_cancel (hle_i i₀ hi₀)
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum,
            sum_range_id_eq] at hsum_add
        dsimp only
        omega
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_image] at hxa hxb
        rcases hxa with ⟨_, _, rfl⟩; rcases hxb with ⟨_, _, h⟩
        simp only [Prod.mk.injEq] at h
        exact hab h.2.1.symm
    · simp
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    split_ifs at hxa <;> split_ifs at hxb <;> try (simp at hxa hxb; done)
    simp only [Finset.mem_biUnion, Finset.mem_image] at hxa hxb
    rcases hxa with ⟨_, _, _, _, rfl⟩; rcases hxb with ⟨_, _, _, _, h⟩
    simp only [Prod.mk.injEq] at h
    exact hab h.1.symm

lemma gu1Monomials_sum_i0 {K T m B₁ : ℕ} (_hK : 2 ≤ K) (_hmT : 1 ≤ m * T) :
    (∑ t ∈ gu1Monomials K T m B₁, t.2.1) = gu1Si0 K T m B₁ := by
  unfold gu1Monomials gu1Si0
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i₁ _ => ?_
    split_ifs with hle
    · rw [Finset.sum_biUnion]
      · have hsi : ∀ i₀ ∈ Finset.range (gu1I0Max K T m i₁ + 1),
            ∑ t ∈ (Finset.range (m * T - (K - 1) * i₀ - (K - 2) * i₁)).image
              (fun ix => (i₁, i₀, ix)), t.2.1 = (m * T - (K - 1) * i₀ - (K - 2) * i₁) * i₀ := by
          intro i₀ _
          rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h), Finset.sum_const,
              Finset.card_range, smul_eq_mul]
        rw [Finset.sum_congr rfl hsi]
        set i0m := (m * T - 1 - (K - 2) * i₁) / (K - 1)
        set base := m * T - (K - 2) * i₁
        have hi0m_eq : gu1I0Max K T m i₁ = i0m := by unfold gu1I0Max; rw [ite_eq_left hle]
        rw [hi0m_eq]
        have hterm : ∀ i₀ ∈ Finset.range (i0m + 1),
            (m * T - (K - 1) * i₀ - (K - 2) * i₁) * i₀ = base * i₀ - (K - 1) * (i₀ * i₀) := by
          intro i₀ _
          have h1 : m * T - (K - 1) * i₀ - (K - 2) * i₁ = base - (K - 1) * i₀ := by omega
          rw [h1, Nat.sub_mul, mul_assoc]
        rw [Finset.sum_congr rfl hterm]
        have hle_i : ∀ i₀ ∈ Finset.range (i0m + 1), (K - 1) * (i₀ * i₀) ≤ base * i₀ := by
          intro i₀ hi₀
          have hi₀' : i₀ ≤ i0m := by simpa [Finset.mem_range] using hi₀
          have hmul : (K - 1) * i0m ≤ m * T - 1 - (K - 2) * i₁ := Nat.mul_div_le _ _
          have h1 : (K - 1) * i₀ ≤ base := by
            have := Nat.mul_le_mul_left (K - 1) hi₀'
            omega
          calc (K - 1) * (i₀ * i₀) = ((K - 1) * i₀) * i₀ := by ring
            _ ≤ base * i₀ := Nat.mul_le_mul_right i₀ h1
        have hsum_add :
            (∑ i₀ ∈ Finset.range (i0m + 1), (base * i₀ - (K - 1) * (i₀ * i₀))) +
            (∑ i₀ ∈ Finset.range (i0m + 1), (K - 1) * (i₀ * i₀)) =
            ∑ i₀ ∈ Finset.range (i0m + 1), base * i₀ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i₀ hi₀ => Nat.sub_add_cancel (hle_i i₀ hi₀)
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_range_id_eq, sum_range_sq_eq] at hsum_add
        dsimp only
        omega
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_image] at hxa hxb
        rcases hxa with ⟨_, _, rfl⟩; rcases hxb with ⟨_, _, h⟩
        simp only [Prod.mk.injEq] at h
        exact hab h.2.1.symm
    · simp
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    split_ifs at hxa <;> split_ifs at hxb <;> try (simp at hxa hxb; done)
    simp only [Finset.mem_biUnion, Finset.mem_image] at hxa hxb
    rcases hxa with ⟨_, _, _, _, rfl⟩; rcases hxb with ⟨_, _, _, _, h⟩
    simp only [Prod.mk.injEq] at h
    exact hab h.1.symm

lemma gu1Monomials_i0_le_maxI0 {K T m B₁ : ℕ} (hK : 2 ≤ K) (hmT : 1 ≤ m * T)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ gu1Monomials K T m B₁) : t.2.1 ≤ gu1MaxI0 K T m B₁ := by
  have ⟨hi₁, hwt⟩ := (mem_gu1Monomials hK hmT).mp ht
  have hle : (K - 2) * t.1 ≤ m * T - 1 := by omega
  have hK1 : 0 < K - 1 := by omega
  have hi₀ : t.2.1 ≤ gu1I0Max K T m t.1 := by
    unfold gu1I0Max; rw [ite_eq_left hle]
    exact (Nat.le_div_iff_mul_le hK1).mpr (by rw [mul_comm]; omega)
  refine le_trans hi₀ ?_
  have hmem : t.1 ∈ Finset.range (B₁ + 1) := Finset.mem_range.mpr (by omega)
  have hsup := Finset.le_sup (f := fun i₁ =>
    if (K - 2) * i₁ ≤ m * T - 1 then gu1I0Max K T m i₁ else 0) hmem
  simpa [gu1MaxI0, hle] using hsup

lemma gu1Monomials_tot_le_L0 {K T m B₁ : ℕ} (hK : 2 ≤ K) (hmT : 1 ≤ m * T)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ gu1Monomials K T m B₁) : t.2.1 + t.1 ≤ gu1L0 K T m B₁ := by
  have ⟨hi₁, hwt⟩ := (mem_gu1Monomials hK hmT).mp ht
  have hle : (K - 2) * t.1 ≤ m * T - 1 := by omega
  have hK1 : 0 < K - 1 := by omega
  have hi₀ : t.2.1 ≤ gu1I0Max K T m t.1 := by
    unfold gu1I0Max; rw [ite_eq_left hle]
    exact (Nat.le_div_iff_mul_le hK1).mpr (by rw [mul_comm]; omega)
  refine le_trans (Nat.add_le_add_right hi₀ t.1) ?_
  have hmem : t.1 ∈ Finset.range (B₁ + 1) := Finset.mem_range.mpr (by omega)
  have hsup := Finset.le_sup (f := fun i₁ =>
    if (K - 2) * i₁ ≤ m * T - 1 then gu1I0Max K T m i₁ + i₁ else 0) hmem
  simpa [gu1L0, hle] using hsup

/-! ### Exact Local Vanishing Map via the Triangular Residual `R₁ = w₀ - t Y₁` -/

noncomputable section LocalVanishing

variable {F : Type*} [Field F]

/-- Shifted polynomial `f(x + t) - f(x) - t * f'(x + t)` is divisible by `t^2` in every field. -/
lemma X_sq_dvd_taylor_residual (f : F[X]) (x : F) :
    (X : F[X]) ^ 2 ∣ (f.comp (X + C x) - C (f.eval x) - X * f.derivative.comp (X + C x)) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  have h0 : (f.comp (X + C x)).coeff 0 = f.eval x := by
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  have h1 : (f.comp (X + C x)).coeff 1 = f.derivative.eval x := by
    have hd1 : (f.comp (X + C x)).derivative = f.derivative.comp (X + C x) := by
      rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
    have hc : ((f.comp (X + C x)).derivative).coeff 0 = (f.comp (X + C x)).coeff 1 := by
      simp [coeff_derivative]
    rw [← hc, hd1, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  interval_cases d
  · simp [h0]
  · simp [coeff_X_mul, h1, coeff_zero_eq_eval_zero, eval_comp]

/-- `X ∣ f(x + X) - f(x)`. -/
lemma X_dvd_taylor_shift (f : F[X]) (x : F) :
    (X : F[X]) ∣ (f.comp (X + C x) - C (f.eval x)) := by
  rw [Polynomial.X_dvd_iff]
  simp [coeff_zero_eq_eval_zero, eval_comp]

/-- Given a bivariate polynomial `P(w₀, Y₁)` with coefficients in a commutative ring `A[t]`
and `deg_{Y₁}(P) ≤ B₁`, expand `P` uniquely in the triangular basis
`w₀^(i₀ - s) * (w₀ - t Y₁)^s * Y₁^i₁` (with `s = min i₀ (B₁ - i₁)`), returning the
coefficient `triCoeff B₁ P i₁ i₀ : A[t]`.

Equivalently, substitute `w₀ = R₁ + t Y₁` in the first `s` factors of `w₀`:
`P(w₀, Y₁) = ∑_{i₁ ≤ B₁} ∑_{i₀} triCoeff B₁ P i₁ i₀ * w₀^(i₀ - s) * (w₀ - t Y₁)^s * Y₁^i₁`.
In fact, because `w₀ = R₁ + t Y₁`, substituting `w₀ ↦ R₁ + t Y₁` inside the `(i₀ + i₁ = q)` slice
is a unitriangular linear transformation over `A[t]` whose entries are polynomials in `t`
with integer (hence `z`-degree-`0`!) coefficients! -/
@[expose] noncomputable def triShiftStep {A : Type*} [CommRing A] (B₁ : ℕ) (P : ((A[X])[X])[X]) :
    ℕ → ((A[X])[X])[X]
  | 0 => P
  | n + 1 =>
    -- At step `k` (processing `Y₁`-slice `i₁ = k`), nothing needed recursively; we define
    -- the explicit coefficient map by recursion on `B₁ - i₁` instead.
    triShiftStep B₁ P n

/-- Direct clean recursive definition of the triangular basis coefficients `c_{i₁, i₀} ∈ A[t]`
for a polynomial `H ∈ A[t][w₀][Y₁]` of `Y₁`-degree `≤ B₁`:
Write `H(w₀, Y₁) = ∑_{i₁ = 0}^{B₁} ∑_{i₀} h_{i₁, i₀} w₀^{i₀} Y₁^{i₁}`.
We process `i₁ = 0, 1, ..., B₁` in order: at slice `i₁`, replace each `h_{i₁, i₀} w₀^{i₀} Y₁^{i₁}`
using the identity
  `w₀^{i₀} Y₁^{i₁} = w₀^{i₀ - s} (w₀ - t Y₁)^s Y₁^{i₁} - ∑_{k=1}^{s} (-1)^k C(s,k) t^k w₀^{i₀ - k}
  Y₁^{i₁ + k}`
where `s = min i₀ (B₁ - i₁)`, pushing the remainder strictly into higher `Y₁`-slices `i₁ + k`
(all `≤ B₁`, and preserving `i₀ + i₁`!).
Moreover, each shifted monomial `w₀^{i₀ - k} Y₁^{i₁ + k}` preserves `i₀ + i₁` and strictly decreases
the `(K - 1, K - 2)`-weight by `k`, since
`(K - 1)*(i₀ - k) + (K - 2)*(i₁ + k) = (K - 1)*i₀ + (K - 2)*i₁ - k ≤ W`.
Hence every pushed term stays inside the nested support `i₀ - k ≤ gu1I0Max (i₁ + k)`. -/
@[expose] def triStepPoly {A : Type*} [CommRing A] (B₁ : ℕ) (i₁ : ℕ) (H : ((A[X])[X])[X]) :
    ((A[X])[X])[X] :=
  -- Subtract `w₀^{i₀ - s} (w₀ - t Y₁)^s Y₁^{i₁}` for all `i₀` in slice `i₁` of `H`,
  -- leaving only slices `> i₁`.
  H - ∑ i₀ ∈ (H.coeff i₁).support,
    let s := min i₀ (B₁ - i₁)
    let c := (H.coeff i₁).coeff i₀
    C (C c * (Polynomial.X : (A[X])[X]) ^ (i₀ - s)) *
      (C (Polynomial.X : (A[X])[X]) - C (C (Polynomial.X : A[X])) * Polynomial.X) ^ s *
      Polynomial.X ^ i₁

/-- After `k` steps (`0 ≤ k ≤ B₁ + 1`), `triRemainder B₁ H k` is supported strictly on `Y₁`-degrees
`≥ k`. -/
@[expose]
def triRemainder {A : Type*} [CommRing A] (B₁ : ℕ) (H : ((A[X])[X])[X]) : ℕ → ((A[X])[X])[X]
  | 0 => H
  | k + 1 => triStepPoly B₁ k (triRemainder B₁ H k)

/-- The `i₁`-th triangular basis slice `((triRemainder B₁ H i₁).coeff i₁).coeff i₀ : A[t]`. -/
@[expose]
def triBasisCoeff {A : Type*} [CommRing A] (B₁ : ℕ) (H : ((A[X])[X])[X]) (i₁ i₀ : ℕ) : A[X] :=
  ((triRemainder B₁ H i₁).coeff i₁).coeff i₀

lemma triStepPoly_linear_add {A : Type*} [CommRing A] (B₁ i₁ : ℕ) (H₁ H₂ : ((A[X])[X])[X]) :
    triStepPoly B₁ i₁ (H₁ + H₂) = triStepPoly B₁ i₁ H₁ + triStepPoly B₁ i₁ H₂ := by
  unfold triStepPoly
  let term (c : A[X]) (i₀ : ℕ) : ((A[X])[X])[X] :=
    let s := min i₀ (B₁ - i₁)
    C (C c * (Polynomial.X : (A[X])[X]) ^ (i₀ - s)) *
      (C (Polynomial.X : (A[X])[X]) - C (C (Polynomial.X : A[X])) * Polynomial.X) ^ s *
      Polynomial.X ^ i₁
  have hterm0 : ∀ i₀, term 0 i₀ = 0 := fun i₀ => by simp [term]
  have hterm_add : ∀ c₁ c₂ i₀, term (c₁ + c₂) i₀ = term c₁ i₀ + term c₂ i₀ := fun c₁ c₂ i₀ => by
    simp only [term, map_add, add_mul]
  let S := ((H₁ + H₂).coeff i₁).support ∪ (H₁.coeff i₁).support ∪ (H₂.coeff i₁).support
  have hsum_ext : ∀ (H : ((A[X])[X])[X]), (H.coeff i₁).support ⊆ S →
      ∑ i₀ ∈ (H.coeff i₁).support, term ((H.coeff i₁).coeff i₀) i₀ =
      ∑ i₀ ∈ S, term ((H.coeff i₁).coeff i₀) i₀ := by
    intro H hsub
    refine Finset.sum_subset hsub fun i₀ _ hi₀ => ?_
    rw [mem_support_iff, not_not] at hi₀
    rw [hi₀, hterm0]
  change (H₁ + H₂) - ∑ i₀ ∈ ((H₁ + H₂).coeff i₁).support, term (((H₁ + H₂).coeff i₁).coeff i₀) i₀ =
    (H₁ - ∑ i₀ ∈ (H₁.coeff i₁).support, term ((H₁.coeff i₁).coeff i₀) i₀) +
    (H₂ - ∑ i₀ ∈ (H₂.coeff i₁).support, term ((H₂.coeff i₁).coeff i₀) i₀)
  rw [hsum_ext (H₁ + H₂) (Finset.subset_union_left.trans Finset.subset_union_left),
      hsum_ext H₁ (Finset.subset_union_right.trans Finset.subset_union_left),
      hsum_ext H₂ Finset.subset_union_right]
  simp_rw [coeff_add, hterm_add, Finset.sum_add_distrib]
  ring

lemma triStepPoly_linear_smul {A : Type*} [CommRing A] (B₁ i₁ : ℕ) (a : A) (H : ((A[X])[X])[X]) :
    triStepPoly B₁ i₁ (C (C (C a)) * H) = C (C (C a)) * triStepPoly B₁ i₁ H := by
  unfold triStepPoly
  let term (c : A[X]) (i₀ : ℕ) : ((A[X])[X])[X] :=
    let s := min i₀ (B₁ - i₁)
    C (C c * (Polynomial.X : (A[X])[X]) ^ (i₀ - s)) *
      (C (Polynomial.X : (A[X])[X]) - C (C (Polynomial.X : A[X])) * Polynomial.X) ^ s *
      Polynomial.X ^ i₁
  have hterm0 : ∀ i₀, term 0 i₀ = 0 := fun i₀ => by simp [term]
  have hterm_mul : ∀ c i₀, term (C a * c) i₀ = C (C (C a)) * term c i₀ := fun c i₀ => by
    simp only [term, map_mul]; ring
  have hsub : ((C (C (C a)) * H).coeff i₁).support ⊆ (H.coeff i₁).support := by
    intro i₀ hi₀
    rw [mem_support_iff] at hi₀ ⊢
    intro h0
    apply hi₀
    simp [coeff_C_mul, h0]
  change C (C (C a)) * H - ∑ i₀ ∈ ((C (C (C a)) * H).coeff i₁).support,
      term (((C (C (C a)) * H).coeff i₁).coeff i₀) i₀ =
    C (C (C a)) * (H - ∑ i₀ ∈ (H.coeff i₁).support, term ((H.coeff i₁).coeff i₀) i₀)
  rw [Finset.sum_subset hsub (fun i₀ _ hi₀ => by
    rw [mem_support_iff, not_not] at hi₀; rw [hi₀, hterm0])]
  simp_rw [coeff_C_mul, hterm_mul, ← Finset.mul_sum]
  ring

lemma triRemainder_add {A : Type*} [CommRing A] (B₁ : ℕ) (H₁ H₂ : ((A[X])[X])[X]) (k : ℕ) :
    triRemainder B₁ (H₁ + H₂) k = triRemainder B₁ H₁ k + triRemainder B₁ H₂ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [triRemainder, ih, triStepPoly_linear_add]

lemma triRemainder_smul {A : Type*} [CommRing A] (B₁ : ℕ) (a : A) (H : ((A[X])[X])[X]) (k : ℕ) :
    triRemainder B₁ (C (C (C a)) * H) k = C (C (C a)) * triRemainder B₁ H k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [triRemainder, ih, triStepPoly_linear_smul]

/-- Key structural invariant of `triStepPoly`:
1. Every term subtracted has `Y₁`-degree in `[i₁, B₁]`,
2. The `Y₁`-coefficient at `i₁` becomes `0`,
3. If `H` has `w(H) ≤ W` (i.e. `(K-1) i₀ + (K-2) i₁ ≤ W` for every nonzero `(i₁, i₀)`), so does
`triStepPoly B₁ i₁ H`,
4. If every `A[t]`-entry of `H` has `z`-degree (in `A =
  F[z]`) `≤ d`, so does `triStepPoly B₁ i₁ H`. -/
lemma triStepPoly_coeff_lt {A : Type*} [CommRing A] (B₁ i₁ : ℕ) (H : ((A[X])[X])[X])
    {j : ℕ} (hj : j < i₁) :
    (triStepPoly B₁ i₁ H).coeff j = H.coeff j := by
  unfold triStepPoly
  rw [coeff_sub, finsetSum_coeff]
  have hz : ∑ i₀ ∈ (H.coeff i₁).support,
      (C (C ((H.coeff i₁).coeff i₀) * Polynomial.X ^ (i₀ - min i₀ (B₁ - i₁))) *
        (C Polynomial.X - C (C Polynomial.X) * Polynomial.X) ^ min i₀ (B₁ - i₁) *
        Polynomial.X ^ i₁).coeff j = 0 := by
    apply Finset.sum_eq_zero
    intro i₀ _
    rw [coeff_mul_X_pow']
    simp [Nat.not_le.mpr hj]
  rw [hz, sub_zero]

lemma triStepPoly_coeff_self {A : Type*} [CommRing A] (B₁ i₁ : ℕ) (H : ((A[X])[X])[X]) :
    (triStepPoly B₁ i₁ H).coeff i₁ = 0 := by
  unfold triStepPoly
  rw [coeff_sub, finsetSum_coeff]
  have heq : ∑ i₀ ∈ (H.coeff i₁).support,
      (C (C ((H.coeff i₁).coeff i₀) * Polynomial.X ^ (i₀ - min i₀ (B₁ - i₁))) *
        (C Polynomial.X - C (C Polynomial.X) * Polynomial.X) ^ min i₀ (B₁ - i₁) *
        Polynomial.X ^ i₁).coeff i₁ = H.coeff i₁ := by
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow (H.coeff i₁)]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, mul_zero, sub_zero]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.min_le_left i₀ (B₁ - i₁))]
  rw [heq, sub_self]

lemma triStepPoly_coeff_gt_B1 {A : Type*} [CommRing A] (B₁ i₁ : ℕ) (hi₁ : i₁ ≤ B₁)
    (H : ((A[X])[X])[X]) {j : ℕ} (hj : B₁ < j) :
    (triStepPoly B₁ i₁ H).coeff j = H.coeff j := by
  unfold triStepPoly
  rw [coeff_sub, finsetSum_coeff]
  have hz : ∑ i₀ ∈ (H.coeff i₁).support,
      (C (C ((H.coeff i₁).coeff i₀) * Polynomial.X ^ (i₀ - min i₀ (B₁ - i₁))) *
        (C Polynomial.X - C (C Polynomial.X) * Polynomial.X) ^ min i₀ (B₁ - i₁) *
        Polynomial.X ^ i₁).coeff j = 0 := by
    apply Finset.sum_eq_zero
    intro i₀ _
    apply coeff_eq_zero_of_natDegree_lt
    have hdeg1 : (C (Polynomial.X : (A[X])[X]) -
      C (C (Polynomial.X : A[X])) * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans (natDegree_C_mul_le _ _) natDegree_X_le
    have hdeg :
        (C (C ((H.coeff i₁).coeff i₀) * Polynomial.X ^ (i₀ - min i₀ (B₁ - i₁))) *
          (C Polynomial.X - C (C Polynomial.X) * Polynomial.X) ^ min i₀ (B₁ - i₁) *
          Polynomial.X ^ i₁).natDegree ≤ min i₀ (B₁ - i₁) + i₁ := by
      refine le_trans natDegree_mul_le (Nat.add_le_add ?_ (natDegree_X_pow_le i₁))
      refine le_trans (natDegree_C_mul_le _ _) ?_
      refine le_trans natDegree_pow_le ?_
      have := Nat.mul_le_mul_left (min i₀ (B₁ - i₁)) hdeg1
      omega
    have hle : min i₀ (B₁ - i₁) + i₁ ≤ B₁ := by omega
    omega
  rw [hz, sub_zero]

lemma tri_binomial_expand {A : Type*} [CommRing A] (s : ℕ) :
    (C (Polynomial.X : (A[X])[X]) - C (C (Polynomial.X : A[X])) * Polynomial.X) ^ s =
      ∑ k ∈ Finset.range (s + 1),
        C (C ((s.choose k : A) • (-Polynomial.X : A[X]) ^ k) * (Polynomial.X : (A[X])[X]) ^ (s -
          k)) *
        Polynomial.X ^ k := by
  let x : ((A[X])[X])[X] := -(C (C (Polynomial.X : A[X])) * Polynomial.X)
  let y : ((A[X])[X])[X] := C (Polynomial.X : (A[X])[X])
  have hsub : (C (Polynomial.X : (A[X])[X]) - C (C (Polynomial.X : A[X])) * Polynomial.X) =
    x + y := by
    dsimp only [x, y]; ring
  rw [hsub, add_pow x y s]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [x, y]
  have hneg : -(C (C (Polynomial.X : A[X])) * (Polynomial.X : ((A[X])[X])[X])) =
      C (C (-Polynomial.X : A[X])) * Polynomial.X := by
    rw [C_neg, C_neg]; ring
  have hmp : ∀ n : ℕ, (C (C (-Polynomial.X : A[X])) * (Polynomial.X : ((A[X])[X])[X])) ^ n =
      C (C ((-Polynomial.X : A[X]) ^ n)) * Polynomial.X ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, C_mul, C_mul]; ring
  rw [hneg, hmp k, ← C_pow]
  have hnat : (↑(s.choose k) : ((A[X])[X])[X]) = C (C (C (s.choose k : A))) := by simp
  rw [hnat]
  simp only [Algebra.smul_def, algebraMap_eq, map_mul, map_pow]
  ring

lemma tri_binomial_term_mul {A : Type*} [CommRing A] (c : A[X]) (i₀ i₁ s k : ℕ)
    (hk : k ≤ s) (hs : s ≤ i₀) :
    C (C c * (Polynomial.X : (A[X])[X]) ^ (i₀ - s)) *
      (C (C ((s.choose k : A) • (-Polynomial.X : A[X]) ^ k) * (Polynomial.X : (A[X])[X]) ^ (s -
        k)) *
        Polynomial.X ^ k) * Polynomial.X ^ i₁ =
    C (C (c * ((s.choose k : A) • (-Polynomial.X : A[X]) ^ k)) *
        (Polynomial.X : (A[X])[X]) ^ (i₀ - k)) * Polynomial.X ^ (k + i₁) := by
  have hexp : (i₀ - s) + (s - k) = i₀ - k := by omega
  set u : (A[X])[X] := C c * (Polynomial.X : (A[X])[X]) ^ (i₀ - s)
  set v : (A[X])[X] :=
    C ((s.choose k : A) • (-Polynomial.X : A[X]) ^ k) * (Polynomial.X : (A[X])[X]) ^ (s - k)
  have huv : u * v = C (c * ((s.choose k : A) • (-Polynomial.X : A[X]) ^ k)) *
      (Polynomial.X : (A[X])[X]) ^ (i₀ - k) := by
    dsimp only [u, v]
    rw [mul_mul_mul_comm, ← C_mul, ← pow_add, hexp]
  calc C u * (C v * Polynomial.X ^ k) * Polynomial.X ^ i₁
      = (C u * C v) * (Polynomial.X ^ k * Polynomial.X ^ i₁) := by ring
    _ = C (u * v) * Polynomial.X ^ (k + i₁) := by rw [← C_mul, ← pow_add]
    _ = _ := by rw [huv]

lemma triStepPoly_support_bound {A : Type*} [CommRing A] {K T m B₁ i₁ : ℕ}
    (hK : 2 ≤ K) (hi₁ : i₁ ≤ B₁) (H : ((A[X])[X])[X])
    (hH : ∀ j₁ j₀, ((H.coeff j₁).coeff j₀) ≠ 0 →
      j₁ ≤ B₁ ∧ (K - 1) * j₀ + (K - 2) * j₁ ≤ m * T - 1) :
    ∀ j₁ j₀, (((triStepPoly B₁ i₁ H).coeff j₁).coeff j₀) ≠ 0 →
      j₁ ≤ B₁ ∧ (K - 1) * j₀ + (K - 2) * j₁ ≤ m * T - 1 := by
  intro j₁ j₀ hne
  by_cases hH0 : (H.coeff j₁).coeff j₀ ≠ 0
  · exact hH j₁ j₀ hH0
  · push Not at hH0
    unfold triStepPoly at hne
    rw [coeff_sub, coeff_sub, hH0, zero_sub, neg_ne_zero, finsetSum_coeff, finsetSum_coeff] at hne
    obtain ⟨i₀, hi₀, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hbase := hH i₁ i₀ (mem_support_iff.mp hi₀)
    set s := min i₀ (B₁ - i₁)
    dsimp only at hterm
    rw [tri_binomial_expand s, Finset.mul_sum, Finset.sum_mul, finsetSum_coeff,
      finsetSum_coeff] at hterm
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
    have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [tri_binomial_term_mul ((H.coeff i₁).coeff i₀) i₀ i₁ s k hk_le (Nat.min_le_left _ _)] at hkne
    by_cases hj1_eq : j₁ = k + i₁
    · subst hj1_eq
      rw [coeff_C_mul_X_pow, ite_eq_left rfl] at hkne
      by_cases hj0_eq : j₀ = i₀ - k
      · subst hj0_eq
        refine ⟨by omega, ?_⟩
        have hstep : (K - 1) * (i₀ - k) + (K - 2) * (k + i₁) + k =
            (K - 1) * i₀ + (K - 2) * i₁ := by
          have hk_i0 : k ≤ i₀ := le_trans hk_le (Nat.min_le_left _ _)
          have : (K - 1) * (i₀ - k) + (K - 1) * k = (K - 1) * i₀ := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hk_i0]
          have : (K - 1) * k = (K - 2) * k + k := by
            rw [← Nat.add_one_mul]; congr 1; omega
          linarith
        omega
      · rw [coeff_C_mul_X_pow, ite_eq_right hj0_eq] at hkne; exact (hkne rfl).elim
    · rw [coeff_C_mul_X_pow, ite_eq_right hj1_eq] at hkne; exact (hkne rfl).elim

lemma triRemainder_support_bound {A : Type*} [CommRing A] {K T m B₁ : ℕ}
    (hK : 2 ≤ K) (H : ((A[X])[X])[X])
    (hH : ∀ j₁ j₀, ((H.coeff j₁).coeff j₀) ≠ 0 →
      j₁ ≤ B₁ ∧ (K - 1) * j₀ + (K - 2) * j₁ ≤ m * T - 1)
    {k : ℕ} (hk : k ≤ B₁ + 1) :
    (∀ j₁ < k, (triRemainder B₁ H k).coeff j₁ = 0) ∧
    (∀ j₁ j₀, (((triRemainder B₁ H k).coeff j₁).coeff j₀) ≠ 0 →
      j₁ ≤ B₁ ∧ (K - 1) * j₀ + (K - 2) * j₁ ≤ m * T - 1) := by
  induction k with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, hH⟩
  | succ k ih =>
    obtain ⟨hzero, hsupp⟩ := ih (by omega)
    constructor
    · intro j₁ hj₁
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hlt | rfl
      · rw [triRemainder, triStepPoly_coeff_lt _ _ _ hlt, hzero j₁ hlt]
      · exact triStepPoly_coeff_self B₁ j₁ _
    · exact triStepPoly_support_bound hK (by omega) _ hsupp

/-- Telescoping decomposition of `H ∈ A[t][w₀][Y₁]` of `Y₁`-degree `≤ B₁` into the triangular basis.
-/
lemma tri_decomposition {A : Type*} [CommRing A] {K T m B₁ : ℕ}
    (hK : 2 ≤ K) (H : ((A[X])[X])[X])
    (hH : ∀ j₁ j₀, ((H.coeff j₁).coeff j₀) ≠ 0 →
      j₁ ≤ B₁ ∧ (K - 1) * j₀ + (K - 2) * j₁ ≤ m * T - 1) :
    H = ∑ i₁ ∈ Finset.range (B₁ + 1),
          ∑ i₀ ∈ ((triRemainder B₁ H i₁).coeff i₁).support,
            let s := min i₀ (B₁ - i₁)
            C (C (triBasisCoeff B₁ H i₁ i₀) * (Polynomial.X : (A[X])[X]) ^ (i₀ - s)) *
              (C (Polynomial.X : (A[X])[X]) - C (C (Polynomial.X : A[X])) * Polynomial.X) ^ s *
              Polynomial.X ^ i₁ := by
  have htel : ∀ k,
      H - triRemainder B₁ H k =
        ∑ i₁ ∈ Finset.range k,
          ∑ i₀ ∈ ((triRemainder B₁ H i₁).coeff i₁).support,
            let s := min i₀ (B₁ - i₁)
            C (C (triBasisCoeff B₁ H i₁ i₀) * (Polynomial.X : (A[X])[X]) ^ (i₀ - s)) *
              (C (Polynomial.X : (A[X])[X]) - C (C (Polynomial.X : A[X])) * Polynomial.X) ^ s *
              Polynomial.X ^ i₁ := by
    intro k
    induction k with
    | zero => simp [triRemainder]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      change H - triStepPoly B₁ k (triRemainder B₁ H k) = _
      unfold triStepPoly triBasisCoeff
      ring
  have hzero_end : triRemainder B₁ H (B₁ + 1) = 0 := by
    obtain ⟨hz, hsupp⟩ := triRemainder_support_bound hK H hH le_rfl
    rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro j₁ hj₁
    have hne1 := mem_support_iff.mp hj₁
    by_cases hj : j₁ < B₁ + 1
    · exact hne1 (hz j₁ hj)
    · obtain ⟨j₀, hj₀⟩ := support_nonempty.mpr hne1
      have h1 := (hsupp j₁ j₀ (mem_support_iff.mp hj₀)).1
      omega
  have h := htel (B₁ + 1)
  rw [hzero_end] at h
  exact (sub_zero H).symm.trans h

/-- `z`-degree invariance of `triStepPoly` over `A = F[z]`:
Because every binomial coefficient and `(-t)^k` has `z`-degree `0`, `triStepPoly` never
increases the maximum `z`-degree of coefficients! -/
lemma triStepPoly_degZ_le {F : Type*} [CommRing F] (B₁ i₁ d : ℕ) (H : (((F[X])[X])[X])[X])
    (hH : ∀ j₁ j₀ jt, ((((H.coeff j₁).coeff j₀).coeff jt).natDegree) ≤ d) :
    ∀ j₁ j₀ jt, ((((triStepPoly B₁ i₁ H).coeff j₁).coeff j₀).coeff jt).natDegree ≤ d := by
  intro j₁ j₀ jt
  unfold triStepPoly
  rw [coeff_sub, coeff_sub, coeff_sub]
  refine le_trans (natDegree_sub_le _ _) (max_le (hH j₁ j₀ jt) ?_)
  rw [finsetSum_coeff, finsetSum_coeff, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro i₀ _
  dsimp only [Function.comp_apply]
  set s := min i₀ (B₁ - i₁)
  rw [tri_binomial_expand (A := F[X]) s, Finset.mul_sum, Finset.sum_mul,
      finsetSum_coeff, finsetSum_coeff, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro k hk
  dsimp only [Function.comp_apply]
  have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [tri_binomial_term_mul (A :=
    F[X]) ((H.coeff i₁).coeff i₀) i₀ i₁ s k hk_le (Nat.min_le_left _ _)]
  by_cases hj1 : j₁ = k + i₁
  · subst hj1
    rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    by_cases hj0 : j₀ = i₀ - k
    · subst hj0
      rw [coeff_C_mul_X_pow, ite_eq_left rfl]
      have hscal : ((s.choose k : F[X]) • (-Polynomial.X : (F[X])[X]) ^ k) =
          C ((s.choose k : F[X]) * (-1) ^ k) * Polynomial.X ^ k := by
        rw [Algebra.smul_def, neg_pow]
        simp only [algebraMap_eq, map_mul, map_pow, map_neg, map_one]
        ring
      rw [hscal, ← mul_assoc, mul_comm ((H.coeff i₁).coeff i₀), mul_assoc,
          coeff_C_mul, coeff_mul_X_pow']
      split_ifs with htk
      · refine le_trans natDegree_mul_le ?_
        have hc0 : ((s.choose k : F[X]) * (-1) ^ k).natDegree = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine le_trans natDegree_mul_le ?_
          have h1 : (s.choose k : F[X]).natDegree = 0 := by simp
          have h2 : ((-1 : F[X]) ^ k).natDegree = 0 := by
            apply Nat.eq_zero_of_le_zero
            exact le_trans natDegree_pow_le (by simp)
          omega
        rw [hc0, zero_add]
        exact hH i₁ i₀ (jt - k)
      · simp
    · rw [coeff_C_mul_X_pow, ite_eq_right hj0]; simp
  · rw [coeff_C_mul_X_pow, ite_eq_right hj1]; simp

lemma triRemainder_degZ_le {F : Type*} [CommRing F] (B₁ d : ℕ) (H : (((F[X])[X])[X])[X])
    (hH : ∀ j₁ j₀ jt, ((((H.coeff j₁).coeff j₀).coeff jt).natDegree) ≤ d) (k : ℕ) :
    ∀ j₁ j₀ jt, ((((triRemainder B₁ H k).coeff j₁).coeff j₀).coeff jt).natDegree ≤ d := by
  induction k with
  | zero => exact hH
  | succ k ih => exact triStepPoly_degZ_le B₁ k d _ ih

/-- Shift operator `(X ↦ t + x, Y₀ ↦ y + w₀)` mapping `Poly4 F` (over `A = F[z]`) into
`A[t][w₀][Y₁] = (((F[X])[X])[X])[X]` for any `x ∈ F`, `y ∈ F[z]`. -/
@[expose] def shiftPoly4 {F : Type*} [CommRing F] (x : F) (y : Poly1 F) :
    Poly4 F →+* (((F[X])[X])[X])[X] :=
  -- Recall `Poly4 F = ((F[z])[X])[Y₀][Y₁]`.
  -- Send `X ↦ t + C x` in `(F[z])[t]`, then `Y₀ ↦ w₀ + C (C y)` in `((F[z])[t])[w₀]`, then `Y₁ ↦
  -- Y₁`.
  let mapX : (F[X])[X] →+* (F[X])[X] := eval₂RingHom C (Polynomial.X + C (C x))
  let mapY0 : ((F[X])[X])[X] →+* ((F[X])[X])[X] :=
    eval₂RingHom (C.comp mapX) (Polynomial.X + C (C y))
  mapRingHom mapY0

/-- Exact `z`-degree bound after shifting `Y₀ ↦ w₀ + y` (with `deg_z(y) ≤ dy`) on a polynomial
whose monomial `(i₁, i₀, ix)` has `z`-degree `≤ a` with `a + dy * i₀ ≤ d`. -/
lemma shiftPoly4_degZ_le {F : Type*} [CommRing F] (x : F) (y : Poly1 F) {dy : ℕ}
    (hy : y.natDegree ≤ dy) (d : ℕ) (G : Poly4 F)
    (hG : ∀ i₁ i₀ ix, (((G.coeff i₁).coeff i₀).coeff ix) ≠ 0 →
      (((G.coeff i₁).coeff i₀).coeff ix).natDegree + dy * i₀ ≤ d) :
    ∀ j₁ j₀ jt, ((((shiftPoly4 x y G).coeff j₁).coeff j₀).coeff jt).natDegree ≤ d := by
  intro j₁ j₀ jt
  have h1 : (shiftPoly4 x y G).coeff j₁ =
      eval₂RingHom (C.comp (eval₂RingHom C (Polynomial.X + C (C x)))) (Polynomial.X + C (C y))
        (G.coeff j₁) := by
    simp [shiftPoly4, coeff_map]
  rw [h1, coe_eval₂RingHom, eval₂_eq_sum_range, finsetSum_coeff, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro i₀ _
  dsimp only [Function.comp_apply]
  by_cases h0 : (G.coeff j₁).coeff i₀ = 0
  · simp [h0]
  · rw [Polynomial.as_sum_range_C_mul_X_pow ((G.coeff j₁).coeff i₀), map_sum,
        Finset.sum_mul, finsetSum_coeff, finsetSum_coeff]
    refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
    intro ix _
    dsimp only [Function.comp_apply]
    by_cases hx : ((G.coeff j₁).coeff i₀).coeff ix = 0
    · simp [hx]
    · have hd := hG j₁ i₀ ix hx
      rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
      rw [add_pow (Polynomial.X : ((F[X])[X])[X]) (C (C y)) i₀, Finset.mul_sum, finsetSum_coeff,
        finsetSum_coeff]
      refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
      intro k hk
      dsimp only [Function.comp_apply]
      have hk_le : k ≤ i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hterm :
          C (C (((G.coeff j₁).coeff i₀).coeff ix) * (Polynomial.X + C (C x)) ^ ix) *
            (Polynomial.X ^ k * C (C y) ^ (i₀ - k) * ((i₀.choose k : ℕ) : ((F[X])[X])[X])) =
          C (C ((((G.coeff j₁).coeff i₀).coeff ix) * y ^ (i₀ - k) * (i₀.choose k : F[X])) *
            (Polynomial.X + C (C x)) ^ ix) * Polynomial.X ^ k := by
        rw [← C_pow, ← C_pow]
        have hnat : ((i₀.choose k : ℕ) : ((F[X])[X])[X]) = C (C (i₀.choose k : F[X])) := by
          simp
        rw [hnat]
        simp only [C_mul]
        ring
      rw [hterm, coeff_C_mul_X_pow]
      split_ifs with hjk
      · rw [coeff_C_mul]
        refine le_trans natDegree_mul_le ?_
        have htx : (((Polynomial.X + C (C x) : (F[X])[X]) ^ ix).coeff jt).natDegree = 0 := by
          apply Nat.eq_zero_of_le_zero
          rw [add_pow, finsetSum_coeff]
          refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
          intro r _
          dsimp only [Function.comp_apply]
          have hterm2 : (Polynomial.X : (F[X])[X]) ^ r * C (C x) ^ (ix - r) *
              ((ix.choose r : ℕ) : (F[X])[X]) =
              C (C (x ^ (ix - r)) * (ix.choose r : F[X])) * Polynomial.X ^ r := by
            rw [← C_pow, ← C_pow]
            have hnat : ((ix.choose r : ℕ) : (F[X])[X]) = C (ix.choose r : F[X]) := by simp
            rw [hnat, C_mul]; ring
          rw [hterm2, coeff_C_mul_X_pow]
          split_ifs
          · refine le_trans natDegree_mul_le ?_
            rw [natDegree_C, natDegree_natCast, add_zero]
          · simp
        rw [htx, add_zero]
        refine le_trans natDegree_mul_le ?_
        have hch : (i₀.choose k : F[X]).natDegree = 0 := by simp
        rw [hch, add_zero]
        refine le_trans natDegree_mul_le ?_
        have hyp : (y ^ (i₀ - k)).natDegree ≤ dy * i₀ := by
          refine le_trans natDegree_pow_le ?_
          calc (i₀ - k) * y.natDegree ≤ (i₀ - k) * dy := Nat.mul_le_mul_left _ hy
            _ ≤ i₀ * dy := Nat.mul_le_mul_right dy (Nat.sub_le i₀ k)
            _ = dy * i₀ := mul_comm _ _
        omega
      · simp

/-- Support bound preservation of `shiftPoly4`: shifting `X ↦ t + x`, `Y₀ ↦ w₀ + y` never
increases `i₁` or `i₀`, so `(K - 1) * j₀ + (K - 2) * j₁ ≤ m * T - 1` is preserved! -/
lemma shiftPoly4_support_bound {F : Type*} [CommRing F] {K T m B₁ : ℕ}
    (x : F) (y : Poly1 F) (G : Poly4 F)
    (hG : ∀ i₁ i₀ ix, (((G.coeff i₁).coeff i₀).coeff ix) ≠ 0 →
      i₁ ≤ B₁ ∧ ix + (K - 1) * i₀ + (K - 2) * i₁ ≤ m * T - 1) :
    ∀ j₁ j₀, (((shiftPoly4 x y G).coeff j₁).coeff j₀) ≠ 0 →
      j₁ ≤ B₁ ∧ (K - 1) * j₀ + (K - 2) * j₁ ≤ m * T - 1 := by
  intro j₁ j₀ hne
  have h1 : (shiftPoly4 x y G).coeff j₁ =
      eval₂RingHom (C.comp (eval₂RingHom C (Polynomial.X + C (C x)))) (Polynomial.X + C (C y))
        (G.coeff j₁) := by
    simp [shiftPoly4, coeff_map]
  rw [h1, coe_eval₂RingHom, eval₂_eq_sum_range, finsetSum_coeff] at hne
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h0ne : (G.coeff j₁).coeff i₀ ≠ 0 := fun hz => hi₀ (by simp [hz])
  obtain ⟨ix, hix⟩ := support_nonempty.mpr h0ne
  have hb := hG j₁ i₀ ix (mem_support_iff.mp hix)
  have hj₀_le : j₀ ≤ i₀ := by
    by_contra hgt
    push Not at hgt
    apply hi₀
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    refine lt_of_le_of_lt natDegree_pow_le ?_
    have hlin : (Polynomial.X + C (C y) : ((F[X])[X])[X]).natDegree ≤ 1 :=
      le_trans (natDegree_add_le _ _) (max_le natDegree_X_le (by simp))
    have := Nat.mul_le_mul_left i₀ hlin
    omega
  refine ⟨hb.1, ?_⟩
  have := Nat.mul_le_mul_left (K - 1) hj₀_le
  omega

/-- Evaluation identity: evaluating `shiftPoly4 x y G` at `z = z₀`, `w₀ = f(x+t) - y(z₀)`,
`Y₁ = f'(x+t)` produces `(evalJet4 z₀ f G).comp (X + C x)`! -/
lemma eval_shiftPoly4_eq_comp {F : Type*} [CommRing F] (x z₀ : F) (y : Poly1 F) (f : F[X])
    (G : Poly4 F) :
    let evalW : (((F[X])[X])[X])[X] →+* F[X] :=
      (evalRingHom (f.derivative.comp (X + C x))).comp
        (mapRingHom ((evalRingHom (f.comp (X + C x) - C (y.eval z₀))).comp
          (mapRingHom (mapRingHom (evalRingHom z₀)))))
    evalW (shiftPoly4 x y G) = (evalJet4 z₀ f G).comp (X + C x) := by
  intro evalW
  let lhs : Poly4 F →+* F[X] := evalW.comp (shiftPoly4 x y)
  let rhs : Poly4 F →+* F[X] := (compRingHom (X + C x)).comp (evalJet4Hom z₀ f)
  change lhs G = rhs G
  suffices h : lhs = rhs by rw [h]
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c
          simp [lhs, rhs, evalW, shiftPoly4, evalJet4Hom]
        · simp [lhs, rhs, evalW, shiftPoly4, evalJet4Hom]
      · simp [lhs, rhs, evalW, shiftPoly4, evalJet4Hom]
    · simp [lhs, rhs, evalW, shiftPoly4, evalJet4Hom]
  · simp [lhs, rhs, evalW, shiftPoly4, evalJet4Hom]

private lemma map_tri_term {A R : Type*} [CommRing A] [CommRing R]
    (φ : ((A[X])[X])[X] →+* R) (c : A[X]) (i₀ i₁ s : ℕ) :
    φ (C (C c * (Polynomial.X : (A[X])[X]) ^ (i₀ - s)) *
        (C (Polynomial.X : (A[X])[X]) - C (C (Polynomial.X : A[X])) * Polynomial.X) ^ s *
        Polynomial.X ^ i₁) =
      φ (C (C c)) * (φ (C Polynomial.X)) ^ (i₀ - s) *
        (φ (C Polynomial.X) - φ (C (C Polynomial.X)) * φ Polynomial.X) ^ s *
        (φ Polynomial.X) ^ i₁ := by
  simp only [map_mul, map_pow, map_sub]

/-- **Core Local Vanishing Theorem:** If all low-degree `t`-coefficients (`d < m - ord(i₀, i₁)`)
of `triBasisCoeff B₁ (shiftPoly4 x y G) i₁ i₀` vanish at `z = z₀`, then for EVERY polynomial
`f : F[X]` with `f(x) = y(z₀)`, `(X - C x)^m ∣ evalJet4 z₀ f G`! -/
lemma dvd_evalJet4_of_triBasis_vanish {K T m B₁ : ℕ} (hK : 2 ≤ K)
    (x z₀ : F) (y : Poly1 F) (f : F[X]) (hfx : f.eval x = y.eval z₀) (G : Poly4 F)
    (hsupp : ∀ i₁ i₀ ix, (((G.coeff i₁).coeff i₀).coeff ix) ≠ 0 →
      i₁ ≤ B₁ ∧ ix + (K - 1) * i₀ + (K - 2) * i₁ ≤ m * T - 1)
    (hvan : ∀ i₁ ≤ B₁, ∀ i₀, (K - 2) * i₁ ≤ m * T - 1 → i₀ ≤ gu1I0Max K T m i₁ →
      ∀ d < m - gu1Ord B₁ i₀ i₁,
        ((triBasisCoeff B₁ (shiftPoly4 x y G) i₁ i₀).coeff d).eval z₀ = 0) :
    (X - C x) ^ m ∣ evalJet4 z₀ f G := by
  -- Equivalent to `X^m ∣ (evalJet4 z₀ f G).comp (X + C x)`.
  suffices hX : (X : F[X]) ^ m ∣ (evalJet4 z₀ f G).comp (X + C x) by
    obtain ⟨q, hq⟩ := hX
    refine ⟨q.comp (X - C x), ?_⟩
    have hcomp := congrArg (fun p : F[X] => p.comp (X - C x)) hq
    simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.add_comp, Polynomial.C_comp, sub_add_cancel,
      Polynomial.comp_X] at hcomp
    exact hcomp
  let evalW : (((F[X])[X])[X])[X] →+* F[X] :=
    (evalRingHom (f.derivative.comp (X + C x))).comp
      (mapRingHom ((evalRingHom (f.comp (X + C x) - C (y.eval z₀))).comp
        (mapRingHom (mapRingHom (evalRingHom z₀)))))
  rw [← eval_shiftPoly4_eq_comp x z₀ y f G]
  have hshift_supp := shiftPoly4_support_bound (K := K) (T := T) (m := m) (B₁ := B₁) x y G hsupp
  rw [tri_decomposition hK (shiftPoly4 x y G) hshift_supp, map_sum]
  apply Finset.dvd_sum
  intro i₁ hi₁
  have hi₁_le : i₁ ≤ B₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
  rw [map_sum]
  apply Finset.dvd_sum
  intro i₀ hi₀
  have hrem := (triRemainder_support_bound hK (shiftPoly4 x y G) hshift_supp
    (by omega : i₁ ≤ B₁ + 1)).2 i₁ i₀ (mem_support_iff.mp hi₀)
  have hle_i1 : (K - 2) * i₁ ≤ m * T - 1 := by omega
  have hK1 : 0 < K - 1 := by omega
  have hi₀_le : i₀ ≤ gu1I0Max K T m i₁ := by
    unfold gu1I0Max; rw [ite_eq_left hle_i1]
    exact (Nat.le_div_iff_mul_le hK1).mpr (by rw [mul_comm]; omega)
  set s := min i₀ (B₁ - i₁)
  -- Evaluate the summand under `evalW`.
  have hev_term :
      evalW (C (C (triBasisCoeff B₁ (shiftPoly4 x y G) i₁ i₀) * Polynomial.X ^ (i₀ - s)) *
          (C Polynomial.X - C (C Polynomial.X) * Polynomial.X) ^ s * Polynomial.X ^ i₁) =
        ((triBasisCoeff B₁ (shiftPoly4 x y G) i₁ i₀).map (evalRingHom z₀)) *
          (f.comp (X + C x) - C (y.eval z₀)) ^ (i₀ - s) *
          (f.comp (X + C x) - C (y.eval z₀) - X * f.derivative.comp (X + C x)) ^ s *
          (f.derivative.comp (X + C x)) ^ i₁ := by
    rw [map_tri_term (A := F[X]) evalW]
    simp [evalW]
  rw [hev_term]
  -- Factor 1: `(triBasisCoeff ...).map (evalRingHom z₀)` is divisible by `X^(m - gu1Ord B₁ i₀ i₁)`.
  have hdvd_c : (X : F[X]) ^ (m - gu1Ord B₁ i₀ i₁) ∣
      (triBasisCoeff B₁ (shiftPoly4 x y G) i₁ i₀).map (evalRingHom z₀) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [coeff_map]
    exact hvan i₁ hi₁_le i₀ hle_i1 hi₀_le d hd
  -- Factor 2: `(f(x + X) - y(z₀))^(i₀ - s)` is divisible by `X^(i₀ - s)`.
  have hdvd_w : (X : F[X]) ^ (i₀ - s) ∣ (f.comp (X + C x) - C (y.eval z₀)) ^ (i₀ - s) := by
    rw [← hfx]
    exact pow_dvd_pow_of_dvd (X_dvd_taylor_shift f x) (i₀ - s)
  -- Factor 3: `(f(x + X) - y(z₀) - X * f'(x + X))^s` is divisible by `X^(2 * s)`.
  have hdvd_R : (X : F[X]) ^ (2 * s) ∣
      (f.comp (X + C x) - C (y.eval z₀) - X * f.derivative.comp (X + C x)) ^ s := by
    rw [← hfx, pow_mul]
    exact pow_dvd_pow_of_dvd (X_sq_dvd_taylor_residual f x) s
  -- Combine powers: `(m - gu1Ord) + (i₀ - s) + 2 * s ≥ m`.
  have hpow_ge : m ≤ (m - gu1Ord B₁ i₀ i₁) + (i₀ - s) + 2 * s := by
    unfold gu1Ord
    have hs : s ≤ i₀ := Nat.min_le_left _ _
    omega
  have hdvd_prod := mul_dvd_mul (mul_dvd_mul hdvd_c hdvd_w) hdvd_R
  rw [← pow_add, ← pow_add] at hdvd_prod
  exact dvd_trans (pow_dvd_pow X hpow_ge) (dvd_mul_of_dvd_left hdvd_prod _)

/-- Multiplicity-counted root bound: if `(X - C x)^m ∣ h` at every `x ∈ S` and `h.natDegree < m *
S.card`,
then `h = 0`. -/
lemma eq_zero_of_pow_dvd_finset {S : Finset F} {m : ℕ} {h : F[X]}
    (hdvd : ∀ x ∈ S, (X - C x) ^ m ∣ h) (hdeg : h.natDegree < m * S.card) :
    h = 0 := by
  by_contra hne
  have hprod : (∏ x ∈ S, (X - C x) ^ m) ∣ h := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit).pow
    · exact hdvd
  have hle := Polynomial.natDegree_le_of_dvd hprod hne
  have hdeg_prod : (∏ x ∈ S, (X - C x) ^ m).natDegree = m * S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow m)]
    simp [(monic_X_sub_C _).natDegree_pow, mul_comm]
  omega

end LocalVanishing

end Papers.grand_capacity_rs
