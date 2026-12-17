module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.CauchyKowalewskiBase

import Mathlib.Tactic

/-!
# Lemma 3.3 (Order `r = 1`): Finite-Point Cauchy-Kowalewski Taylor Lift

Constructs the finite-point `U^(2j - 4)` Cauchy-Kowalewski lift `ckNum1` and evaluation
polynomial `ckEvalPoly1` under `CharGt K Kdim`, proving `ckEvalPoly1_eval_eq` and the
truncated-simplex degree bounds `(D_S, T_P, B_P)`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 5: Order `r = 1` Finite-Point Cauchy-Kowalewski Lift (Lemma 3.3, `r = 1`) -/

noncomputable section LiftR1

variable {K : Type*} [Field K]

/-- Inner 5-fold sum of `ckRaw1Step` parameterized directly by `(A_0, A_1)` so congruence avoids
unfolding the nested sums. -/
def ckRaw1OfA (G : Poly4 K) (x₀ : K) (k : ℕ) (A₀ A₁ : (Poly3 K)[X]) : Poly3 K :=
  let Gs := shiftX4 x₀ G
  let U := (evalX4 x₀ G).derivative
  ∑ i₁ ∈ Gs.support,
    ∑ i₀ ∈ (Gs.coeff i₁).support,
      ∑ it ∈ ((Gs.coeff i₁).coeff i₀).support,
        ∑ r₀ ∈ Finset.range (i₀ + 1),
          ∑ r₁ ∈ Finset.range (i₁ + 1),
            if 2 ≤ 2 * it + 2 * r₀ + r₁ then
              let cPoly : Poly3 K :=
                C (C (((Gs.coeff i₁).coeff i₀).coeff it)) *
                C (C (C (((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K)))) *
                (C (Polynomial.X : Poly2 K)) ^ (i₀ - r₀) *
                (Polynomial.X : Poly3 K) ^ (i₁ - r₁) *
                U ^ (2 * it + 2 * r₀ + r₁ - 2)
              cPoly * ((Polynomial.X ^ it * A₀ ^ r₀ * A₁ ^ r₁).coeff (k - 1))
            else 0

/-- One non-recursive Cauchy-Kowalewski step for `r = 1` given previously computed numerators
`prev : ℕ → Poly3 K`,
  returning the raw cleared numerator `ckRaw1Step` (before scaling by `-k⁻¹`). -/
def ckRaw1Step (G : Poly4 K) (x₀ : K) (k : ℕ) (prev : ℕ → Poly3 K) : Poly3 K :=
  let U := (evalX4 x₀ G).derivative
  let A₀ : (Poly3 K)[X] :=
    C (Polynomial.X : Poly3 K) * Polynomial.X +
      ∑ j ∈ Finset.Ico 2 k, C (U * prev j) * Polynomial.X ^ j
  let A₁ : (Poly3 K)[X] :=
    ∑ j ∈ Finset.Ico 1 (k - 1),
      C (C (C (C ((j + 1 : ℕ) : K))) * prev (j + 1)) * Polynomial.X ^ j
  ckRaw1OfA G x₀ k A₀ A₁

/-- Structural-recursion prefix sequence for order-1 Cauchy-Kowalewski numerators. -/
private def ckNum1Seq (G : Poly4 K) (x₀ : K) : ℕ → (ℕ → Poly3 K)
  | 0 => fun _ => 0
  | n + 1 =>
      let prev := ckNum1Seq G x₀ n
      fun j =>
        if j < n then prev j
        else if j = n then
          if n = 0 then C (Polynomial.X : Poly2 K)
          else if n = 1 then (Polynomial.X : Poly3 K)
          else C (C (C (-((n : K)⁻¹)))) * ckRaw1Step G x₀ n prev
        else 0

/-- Recursive Cauchy-Kowalewski numerators `N_k ∈ K[z][y_0][y_1]` for order `r = 1`:
`N_0 = y_0`, `N_1 = y_1`, and `N_k = -k⁻¹ * ckRaw1Step G x_0 k N` for `k >= 2`. -/
def ckNum1 (G : Poly4 K) (x₀ : K) (k : ℕ) : Poly3 K :=
  ckNum1Seq G x₀ (k + 1) k

private lemma ckNum1Seq_eq_of_lt (G : Poly4 K) (x₀ : K) :
    ∀ n j, j < n → ckNum1Seq G x₀ n j = ckNum1 G x₀ j := by
  intro n
  induction n with
  | zero => intro j hj; exact (Nat.not_lt_zero j hj).elim
  | succ m ih =>
    intro j hj
    rw [ckNum1Seq]
    dsimp only
    by_cases hlt : j < m
    · rw [ite_eq_left hlt]
      exact ih j hlt
    · have heq : j = m := by omega
      subst heq
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      unfold ckNum1
      rw [ckNum1Seq]
      dsimp only
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]

lemma ckNum1_zero (G : Poly4 K) (x₀ : K) : ckNum1 G x₀ 0 = C (Polynomial.X : Poly2 K) := by
  unfold ckNum1
  rw [ckNum1Seq]
  simp

lemma ckNum1_one (G : Poly4 K) (x₀ : K) : ckNum1 G x₀ 1 = (Polynomial.X : Poly3 K) := by
  unfold ckNum1
  rw [ckNum1Seq]
  simp

lemma ckNum1_ge_two (G : Poly4 K) (x₀ : K) {k : ℕ} (hk : 2 ≤ k) :
    ckNum1 G x₀ k = C (C (C (-((k : K)⁻¹)))) * ckRaw1Step G x₀ k (ckNum1 G x₀) := by
  have hstep : ckNum1 G x₀ k =
      C (C (C (-((k : K)⁻¹)))) * ckRaw1Step G x₀ k (ckNum1Seq G x₀ k) := by
    unfold ckNum1
    rw [ckNum1Seq]
    dsimp only
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl,
        ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 1)]
  rw [hstep]
  refine congrArg (C (C (C (-((k : K)⁻¹)))) * ·) ?_
  unfold ckRaw1Step
  dsimp only
  have hA₀ :
      (∑ j ∈ Finset.Ico 2 k,
          C ((evalX4 x₀ G).derivative * ckNum1Seq G x₀ k j) * Polynomial.X ^ j) =
      (∑ j ∈ Finset.Ico 2 k,
          C ((evalX4 x₀ G).derivative * ckNum1 G x₀ j) * Polynomial.X ^ j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ckNum1Seq_eq_of_lt G x₀ k j (Finset.mem_Ico.mp hj).2]
  have hA₁ :
      (∑ j ∈ Finset.Ico 1 (k - 1),
          C (C (C (C ((j + 1 : ℕ) : K))) * ckNum1Seq G x₀ k (j + 1)) * Polynomial.X ^ j) =
      (∑ j ∈ Finset.Ico 1 (k - 1),
          C (C (C (C ((j + 1 : ℕ) : K))) * ckNum1 G x₀ (j + 1)) * Polynomial.X ^ j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j + 1 < k := by have := (Finset.mem_Ico.mp hj).2; omega
    rw [ckNum1Seq_eq_of_lt G x₀ k (j + 1) hlt]
  exact congrArg₂ (ckRaw1OfA G x₀ k)
    (congrArg (C (Polynomial.X : Poly3 K) * Polynomial.X + ·) hA₀) hA₁

/-- Helper for `coeff m` of `A_0` and `A_1` in `ckRaw1Step`. -/
private lemma ckA0_coeff {R : Type*} [CommRing R] (y₁ U : R) (k : ℕ) (prev : ℕ → R) (m : ℕ) :
    (C y₁ * Polynomial.X + ∑ j ∈ Finset.Ico 2 k, C (U * prev j) * Polynomial.X ^ j).coeff m =
      if m = 1 then y₁ else if 2 ≤ m ∧ m < k then U * prev m else 0 := by
  rw [coeff_add, coeff_C_mul_X, finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.Ico 2 k, (C (U * prev j) * Polynomial.X ^ j).coeff m =
      if m = j then U * prev j else 0 := fun j _ => coeff_C_mul_X_pow _ _ _
  rw [Finset.sum_congr rfl hterm]
  by_cases hm1 : m = 1
  · subst hm1
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hz : ∑ j ∈ Finset.Ico 2 k, (if 1 = j then U * prev j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have h2 := (Finset.mem_Ico.mp hj).1
      rw [ite_eq_right (by omega)]
    rw [hz, add_zero]
  · rw [ite_eq_right hm1, ite_eq_right hm1, zero_add]
    by_cases hm : 2 ≤ m ∧ m < k
    · rw [ite_eq_left hm, Finset.sum_eq_single m]
      · simp
      · intro j _ hne; rw [ite_eq_right (Ne.symm hne)]
      · intro hnot; exfalso; exact hnot (Finset.mem_Ico.mpr hm)
    · rw [ite_eq_right hm]
      apply Finset.sum_eq_zero; intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have hne : m ≠ j := by rintro rfl; exact hm hj'
      rw [ite_eq_right hne]

lemma ckA1_coeff {R : Type*} [CommRing R] (c : ℕ → R) (k : ℕ) (m : ℕ) :
    (∑ j ∈ Finset.Ico 1 (k - 1), C (c j) * Polynomial.X ^ j).coeff m =
      if 1 ≤ m ∧ m < k - 1 then c m else 0 := by
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.Ico 1 (k - 1), (C (c j) * Polynomial.X ^ j).coeff m =
      if m = j then c j else 0 := fun j _ => coeff_C_mul_X_pow _ _ _
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : 1 ≤ m ∧ m < k - 1
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro j _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_Ico.mpr hm)
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero; intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hne : m ≠ j := by rintro rfl; exact hm hj'
    rw [ite_eq_right hne]

private lemma ckRaw1OfA_degZ3_le (G : Poly4 K) (x₀ : K) {k a : ℕ} (hk : 2 ≤ k)
    (ha : degZ4 G ≤ a) (A₀ A₁ : (Poly3 K)[X])
    (hA0 : LinDegBound (degZ3 (R := K)) (2 * a) 1 0 (2 * a) A₀)
    (hA1 : LinDegBound (degZ3 (R := K)) (2 * a) 1 0 a A₁) :
    degZ3 (ckRaw1OfA G x₀ k A₀ A₁) ≤ (2 * k - 3) * a := by
  have hGs_z : degZ4 (shiftX4 x₀ G) ≤ a := le_trans (shiftX4_degZ4_le x₀ G) ha
  have hU_z : degZ3 (evalX4 x₀ G).derivative ≤ a :=
    le_trans (derivative_degZ3_le _) (le_trans (evalX4_degZ3_le x₀ G) ha)
  have h1_z : degZ3 (1 : Poly3 K) = 0 := by simpa using degZ3_C_C_C (1 : K)
  unfold ckRaw1OfA
  refine degZ3_sum_le _ _ _ fun i₁ _ => degZ3_sum_le _ _ _ fun i₀ _ =>
    degZ3_sum_le _ _ _ fun it _ => degZ3_sum_le _ _ _ fun r₀ _ =>
    degZ3_sum_le _ _ _ fun r₁ _ => ?_
  split_ifs with h2
  · by_cases hcoeff0 : (Polynomial.X ^ it * A₀ ^ r₀ * A₁ ^ r₁).coeff (k - 1) = 0
    · simp [hcoeff0, degZ3_zero]
    · obtain ⟨_, hpb⟩ := linDegBound_triple (degZ3 (R := K)) degZ3_zero h1_z
        degZ3_add_le degZ3_mul_le hA0 hA1 it r₀ r₁ (k - 1) hcoeff0
      have hcoef_z : degZ3 (C (C ((((shiftX4 x₀ G).coeff i₁).coeff i₀).coeff it)) *
          C (C (C (((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K)))) *
          (C (Polynomial.X : Poly2 K)) ^ (i₀ - r₀) * (Polynomial.X : Poly3 K) ^ (i₁ - r₁) *
          (evalX4 x₀ G).derivative ^ (2 * it + 2 * r₀ + r₁ - 2)) ≤
          a + (2 * it + 2 * r₀ + r₁ - 2) * a := by
        refine le_trans (degZ3_mul_le _ _) (Nat.add_le_add ?_ ?_)
        · refine le_trans (degZ3_mul_le _ _) ?_
          have hy1 : degZ3 ((Polynomial.X : Poly3 K) ^ (i₁ - r₁)) = 0 :=
            Nat.eq_zero_of_le_zero (le_trans (degZ3_pow_le _ _) (by rw [degZ3_y1, mul_zero]))
          rw [hy1, add_zero]
          refine le_trans (degZ3_mul_le _ _) ?_
          have hy0 : degZ3 ((C (Polynomial.X : Poly2 K)) ^ (i₀ - r₀)) = 0 :=
            Nat.eq_zero_of_le_zero (le_trans (degZ3_pow_le _ _) (by rw [degZ3_y0, mul_zero]))
          rw [hy0, add_zero]
          refine le_trans (degZ3_mul_le _ _) ?_
          rw [degZ3_C_C_C, add_zero]
          exact le_trans (degZ3_C_C _) (degZ4_le_iff.mp hGs_z i₁ i₀ it)
        · exact le_trans (degZ3_pow_le _ _) (Nat.mul_le_mul_left _ hU_z)
      refine le_trans (degZ3_mul_le _ _) ?_
      have hlin1 : 2 * a * it + r₀ * (2 * a) + r₁ * a = (2 * it + 2 * r₀ + r₁) * a := by ring
      have hlin2 : a + (2 * it + 2 * r₀ + r₁ - 2) * a = (2 * it + 2 * r₀ + r₁ - 1) * a := by
        have : 1 + (2 * it + 2 * r₀ + r₁ - 2) = 2 * it + 2 * r₀ + r₁ - 1 := by omega
        calc a + (2 * it + 2 * r₀ + r₁ - 2) * a
            = (1 + (2 * it + 2 * r₀ + r₁ - 2)) * a := by ring
          _ = (2 * it + 2 * r₀ + r₁ - 1) * a := by rw [this]
      have hlin3 : (2 * it + 2 * r₀ + r₁) * a = (2 * it + 2 * r₀ + r₁ - 1) * a + a := by
        have : 2 * it + 2 * r₀ + r₁ = (2 * it + 2 * r₀ + r₁ - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring
      have hlin4 : 2 * a * (k - 1) = (2 * k - 3) * a + a := by
        have h1 : k = (k - 2) + 2 := by omega
        have h2 : k - 1 = (k - 2) + 1 := by omega
        have h3 : 2 * k - 3 = 2 * (k - 2) + 1 := by omega
        rw [h2, h3]; ring
      omega
  · simp [degZ3_zero]

private lemma ckRaw1OfA_degTot3_le (G : Poly4 K) (x₀ : K) {k ℓ : ℕ} (hk : 2 ≤ k)
    (hℓ : degTot4 G ≤ ℓ) (hℓ1 : 1 ≤ ℓ) (A₀ A₁ : (Poly3 K)[X])
    (hA0 : LinDegBound (degTot3 (R := K)) (2 * (ℓ - 1)) 1 1 (2 * (ℓ - 1)) A₀)
    (hA1 : LinDegBound (degTot3 (R := K)) (2 * (ℓ - 1)) 1 1 (ℓ - 1) A₁) :
    degTot3 (ckRaw1OfA G x₀ k A₀ A₁) ≤ (2 * k - 3) * (ℓ - 1) + 1 := by
  have hGs_tot : degTot4 (shiftX4 x₀ G) ≤ ℓ := le_trans (shiftX4_degTot4_le x₀ G) hℓ
  have hU_tot : degTot3 (evalX4 x₀ G).derivative ≤ ℓ - 1 := by
    have h1 := derivative_degTot3_le (evalX4 x₀ G)
    have h2 := le_trans (evalX4_degTot3_le x₀ G) hℓ
    omega
  have h1_tot : degTot3 (1 : Poly3 K) = 0 := by simpa using degTot3_C_C (1 : Poly1 K)
  unfold ckRaw1OfA
  refine degTot3_sum_le _ _ _ fun i₁ _ => degTot3_sum_le _ _ _ fun i₀ hi₀ =>
    degTot3_sum_le _ _ _ fun it _ => degTot3_sum_le _ _ _ fun r₀ hr₀ =>
    degTot3_sum_le _ _ _ fun r₁ hr₁ => ?_
  have hi_sum : i₀ + i₁ ≤ ℓ := degTot4_le_iff.mp hGs_tot i₁ i₀ (mem_support_iff.mp hi₀)
  have hr₀_le : r₀ ≤ i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀)
  have hr₁_le : r₁ ≤ i₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
  split_ifs with h2
  · by_cases hcoeff0 : (Polynomial.X ^ it * A₀ ^ r₀ * A₁ ^ r₁).coeff (k - 1) = 0
    · simp [hcoeff0, degTot3_zero]
    · obtain ⟨_, hpb⟩ := linDegBound_triple (degTot3 (R := K)) degTot3_zero h1_tot
        degTot3_add_le degTot3_mul_le hA0 hA1 it r₀ r₁ (k - 1) hcoeff0
      have hcoef_tot : degTot3 (C (C ((((shiftX4 x₀ G).coeff i₁).coeff i₀).coeff it)) *
          C (C (C (((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K)))) *
          (C (Polynomial.X : Poly2 K)) ^ (i₀ - r₀) * (Polynomial.X : Poly3 K) ^ (i₁ - r₁) *
          (evalX4 x₀ G).derivative ^ (2 * it + 2 * r₀ + r₁ - 2)) ≤
          (i₀ - r₀) + (i₁ - r₁) + (2 * it + 2 * r₀ + r₁ - 2) * (ℓ - 1) := by
        refine le_trans (degTot3_mul_le _ _) (Nat.add_le_add ?_ ?_)
        · refine le_trans (degTot3_mul_le _ _) (Nat.add_le_add ?_ ?_)
          · refine le_trans (degTot3_mul_le _ _) ?_
            have hz1 : degTot3 (C (C ((((shiftX4 x₀ G).coeff i₁).coeff i₀).coeff it)) *
                C (C (C (((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K))))) = 0 := by
              apply Nat.eq_zero_of_le_zero
              exact le_trans (degTot3_mul_le _ _) (by rw [degTot3_C_C, degTot3_C_C])
            rw [hz1, zero_add]
            exact le_trans (degTot3_pow_le _ _)
              (le_trans (Nat.mul_le_mul_left _ degTot3_y0) (by rw [mul_one]))
          · exact le_trans (degTot3_pow_le _ _)
              (le_trans (Nat.mul_le_mul_left _ degTot3_y1) (by rw [mul_one]))
        · exact le_trans (degTot3_pow_le _ _) (Nat.mul_le_mul_left _ hU_tot)
      refine le_trans (degTot3_mul_le _ _) ?_
      have hlin1 : 2 * (ℓ - 1) * it + r₀ * (2 * (ℓ - 1)) + r₁ * (ℓ - 1) =
          (2 * it + 2 * r₀ + r₁) * (ℓ - 1) := by ring
      have hlin2 : (2 * it + 2 * r₀ + r₁) * (ℓ - 1) =
          (2 * it + 2 * r₀ + r₁ - 2) * (ℓ - 1) + 2 * (ℓ - 1) := by
        have : 2 * it + 2 * r₀ + r₁ = (2 * it + 2 * r₀ + r₁ - 2) + 2 := by omega
        conv_lhs => rw [this]
        ring
      have hlin3 : 2 * (ℓ - 1) * (k - 1) + ℓ =
          (2 * k - 3) * (ℓ - 1) + 1 + 2 * (ℓ - 1) := by
        set m := ℓ - 1
        set j := k - 2
        have h1 : k - 1 = j + 1 := by omega
        have h2 : 2 * k - 3 = 2 * j + 1 := by omega
        have h3 : ℓ = m + 1 := by omega
        rw [h1, h2, h3]; ring
      omega
  · simp [degTot3_zero]

private lemma ckRaw1OfA_degY1_3_le (G : Poly4 K) (x₀ : K) {k b₁ : ℕ} (hk : 2 ≤ k)
    (hb₁ : degY1P4 G ≤ b₁) (hb₁1 : 1 ≤ b₁) (A₀ A₁ : (Poly3 K)[X])
    (hA0 : LinDegBound (degY1P3 (R := K)) (2 * (b₁ - 1) + 1) 1 0 (2 * (b₁ - 1)) A₀)
    (hA1 : LinDegBound (degY1P3 (R := K)) (2 * (b₁ - 1) + 1) 1 1 (b₁ - 1) A₁) :
    degY1P3 (ckRaw1OfA G x₀ k A₀ A₁) ≤ (2 * k - 3) * (b₁ - 1) + k := by
  have hGs_y1 : degY1P4 (shiftX4 x₀ G) ≤ b₁ := le_trans (shiftX4_degY1_4_le x₀ G) hb₁
  have hU_y1 : degY1P3 (evalX4 x₀ G).derivative ≤ b₁ - 1 := by
    have h1 := derivative_degY1_3_le (evalX4 x₀ G)
    have h2 := le_trans (evalX4_degY1_3_le x₀ G) hb₁
    omega
  have h1_y1 : degY1P3 (1 : Poly3 K) = 0 := by simp [degY1P3]
  have h0_y1 : degY1P3 (0 : Poly3 K) = 0 := by simp [degY1P3]
  have hadd_y1 : ∀ x y : Poly3 K, degY1P3 (x + y) ≤ max (degY1P3 x) (degY1P3 y) := natDegree_add_le
  have hmul_y1 : ∀ x y : Poly3 K, degY1P3 (x * y) ≤ degY1P3 x + degY1P3 y :=
    fun _ _ => natDegree_mul_le
  unfold ckRaw1OfA
  refine degY1_3_sum_le _ _ _ fun i₁ hi₁ => degY1_3_sum_le _ _ _ fun i₀ _ =>
    degY1_3_sum_le _ _ _ fun it _ => degY1_3_sum_le _ _ _ fun r₀ _ =>
    degY1_3_sum_le _ _ _ fun r₁ hr₁ => ?_
  have hi₁_le : i₁ ≤ b₁ := le_trans (le_natDegree_of_mem_supp i₁ hi₁) hGs_y1
  have hr₁_le : r₁ ≤ i₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
  split_ifs with h2
  · by_cases hcoeff0 : (Polynomial.X ^ it * A₀ ^ r₀ * A₁ ^ r₁).coeff (k - 1) = 0
    · simp [hcoeff0, degY1P3]
    · obtain ⟨_, hpb⟩ := linDegBound_triple (degY1P3 (R := K)) h0_y1 h1_y1
        hadd_y1 hmul_y1 hA0 hA1 it r₀ r₁ (k - 1) hcoeff0
      have hcoef_y1 : degY1P3 (C (C ((((shiftX4 x₀ G).coeff i₁).coeff i₀).coeff it)) *
          C (C (C (((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K)))) *
          (C (Polynomial.X : Poly2 K)) ^ (i₀ - r₀) * (Polynomial.X : Poly3 K) ^ (i₁ - r₁) *
          (evalX4 x₀ G).derivative ^ (2 * it + 2 * r₀ + r₁ - 2)) ≤
          (i₁ - r₁) + (2 * it + 2 * r₀ + r₁ - 2) * (b₁ - 1) := by
        refine le_trans (hmul_y1 _ _) (Nat.add_le_add ?_ ?_)
        · refine le_trans (hmul_y1 _ _) ?_
          have hz1 : degY1P3 (C (C ((((shiftX4 x₀ G).coeff i₁).coeff i₀).coeff it)) *
              C (C (C (((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K)))) *
              (C (Polynomial.X : Poly2 K)) ^ (i₀ - r₀)) = 0 := by
            apply Nat.eq_zero_of_le_zero
            refine le_trans (hmul_y1 _ _) ?_
            have hp0 : degY1P3 ((C (Polynomial.X : Poly2 K)) ^ (i₀ - r₀)) = 0 :=
              Nat.eq_zero_of_le_zero (le_trans (degY1_3_pow_le _ _) (by rw [degY1_3_C, mul_zero]))
            rw [hp0, add_zero]
            exact le_trans (hmul_y1 _ _) (by rw [degY1_3_C, degY1_3_C])
          rw [hz1, zero_add]
          exact le_trans (degY1_3_pow_le _ _)
            (le_trans (Nat.mul_le_mul_left _ degY1_3_y1) (by rw [mul_one]))
        · exact le_trans (degY1_3_pow_le _ _) (Nat.mul_le_mul_left _ hU_y1)
      refine le_trans (hmul_y1 _ _) ?_
      have hlin1 : (2 * (b₁ - 1) + 1) * it + r₀ * (2 * (b₁ - 1)) + r₁ * (b₁ - 1) =
          (2 * it + 2 * r₀ + r₁) * (b₁ - 1) + it := by ring
      have hlin2 : (2 * it + 2 * r₀ + r₁) * (b₁ - 1) =
          (2 * it + 2 * r₀ + r₁ - 2) * (b₁ - 1) + 2 * (b₁ - 1) := by
        have : 2 * it + 2 * r₀ + r₁ = (2 * it + 2 * r₀ + r₁ - 2) + 2 := by omega
        conv_lhs => rw [this]
        ring
      have hlin3 : (2 * (b₁ - 1) + 1) * (k - 1) + b₁ =
          (2 * k - 3) * (b₁ - 1) + k + 2 * (b₁ - 1) := by
        set m := b₁ - 1
        set j := k - 2
        have h1 : k - 1 = j + 1 := by omega
        have h2 : 2 * k - 3 = 2 * j + 1 := by omega
        have h3 : k = j + 2 := by omega
        have h4 : b₁ = m + 1 := by omega
        rw [h1, h2, h4, h3]; ring
      omega
  · simp [degY1P3]

/-- **Lemma 3.3 (`r = 1`):** Exact nested-simplex degree bounds on `ckNum1 G x_0 k` for `k >=
2`:
`degZ3 <= (2k - 3) a`, `degTot3 <= (2k - 3)(l - 1) + 1`, `degY1P3 <= (2k - 3)(b_1 - 1) + k`. -/
theorem ckNum1_deg_bounds (G : Poly4 K) (x₀ : K) {a ℓ b₁ : ℕ}
    (ha : degZ4 G ≤ a) (hℓ : degTot4 G ≤ ℓ) (hb₁ : degY1P4 G ≤ b₁)
    (hℓ1 : 1 ≤ ℓ) (hb₁1 : 1 ≤ b₁) :
    ∀ k, 2 ≤ k →
      degZ3 (ckNum1 G x₀ k) ≤ (2 * k - 3) * a ∧
      degTot3 (ckNum1 G x₀ k) ≤ (2 * k - 3) * (ℓ - 1) + 1 ∧
      degY1P3 (ckNum1 G x₀ k) ≤ (2 * k - 3) * (b₁ - 1) + k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [ckNum1_ge_two G x₀ hk]
    set U := (evalX4 x₀ G).derivative
    have hU_z : degZ3 U ≤ a := le_trans (derivative_degZ3_le _) (le_trans (evalX4_degZ3_le x₀ G) ha)
    have hU_tot : degTot3 U ≤ ℓ - 1 := by
      dsimp only [U]
      have h1 := derivative_degTot3_le (evalX4 x₀ G)
      have h2 := le_trans (evalX4_degTot3_le x₀ G) hℓ
      omega
    have hU_y1 : degY1P3 U ≤ b₁ - 1 := by
      dsimp only [U]
      have h1 := derivative_degY1_3_le (evalX4 x₀ G)
      have h2 := le_trans (evalX4_degY1_3_le x₀ G) hb₁
      omega
    set A₀ : (Poly3 K)[X] :=
      C (Polynomial.X : Poly3 K) * Polynomial.X +
        ∑ j ∈ Finset.Ico 2 k, C (U * ckNum1 G x₀ j) * Polynomial.X ^ j
    set A₁ : (Poly3 K)[X] :=
      ∑ j ∈ Finset.Ico 1 (k - 1),
        C (C (C (C ((j + 1 : ℕ) : K))) * ckNum1 G x₀ (j + 1)) * Polynomial.X ^ j
    have hA0_c : ∀ m, A₀.coeff m =
        if m = 1 then (Polynomial.X : Poly3 K)
        else if 2 ≤ m ∧ m < k then U * ckNum1 G x₀ m else 0 :=
      fun m => ckA0_coeff (R := Poly3 K) (Polynomial.X : Poly3 K) U k (ckNum1 G x₀) m
    have hA1_c : ∀ m, A₁.coeff m =
        if 1 ≤ m ∧ m < k - 1 then C (C (C ((m + 1 : ℕ) : K))) * ckNum1 G x₀ (m + 1) else 0 :=
      fun m => ckA1_coeff (R := Poly3 K)
        (fun j => C (C (C ((j + 1 : ℕ) : K))) * ckNum1 G x₀ (j + 1)) k m
    have hA0_z : LinDegBound (degZ3 (R := K)) (2 * a) 1 0 (2 * a) A₀ := by
      intro m hm
      rw [hA0_c] at hm ⊢
      split_ifs at hm ⊢ with hm1 hm2
      · subst hm1; refine ⟨le_rfl, ?_⟩; simp [degZ3_y1]
      · refine ⟨by omega, ?_⟩
        have hih := (ih m hm2.2 hm2.1).1
        have hmul := degZ3_mul_le U (ckNum1 G x₀ m)
        have hlin : (2 * m - 3) * a + a + 2 * a = 2 * a * m := by
          have : (2 * m - 3) + 1 + 2 = 2 * m := by omega
          calc (2 * m - 3) * a + a + 2 * a = ((2 * m - 3) + 1 + 2) * a := by ring
            _ = (2 * m) * a := by rw [this]
            _ = 2 * a * m := by ring
        omega
      · exact (hm rfl).elim
    have hA1_z : LinDegBound (degZ3 (R := K)) (2 * a) 1 0 a A₁ := by
      intro m hm
      rw [hA1_c] at hm ⊢
      split_ifs at hm ⊢ with hm1
      · refine ⟨hm1.1, ?_⟩
        have hih := (ih (m + 1) (by omega) (by omega)).1
        have hmul := degZ3_mul_le (C (C (C ((m + 1 : ℕ) : K)))) (ckNum1 G x₀ (m + 1))
        rw [degZ3_C_C_C, zero_add] at hmul
        have hlin : (2 * (m + 1) - 3) * a + a = 2 * a * m := by
          have : 2 * (m + 1) - 3 + 1 = 2 * m := by omega
          calc (2 * (m + 1) - 3) * a + a = (2 * (m + 1) - 3 + 1) * a := by ring
            _ = (2 * m) * a := by rw [this]
            _ = 2 * a * m := by ring
        omega
      · exact (hm rfl).elim
    have hA0_tot : LinDegBound (degTot3 (R := K)) (2 * (ℓ - 1)) 1 1 (2 * (ℓ - 1)) A₀ := by
      intro m hm
      rw [hA0_c] at hm ⊢
      split_ifs at hm ⊢ with hm1 hm2
      · subst hm1; refine ⟨le_rfl, ?_⟩; have := degTot3_y1 (R := K); omega
      · refine ⟨by omega, ?_⟩
        have hih := (ih m hm2.2 hm2.1).2.1
        have hmul := degTot3_mul_le U (ckNum1 G x₀ m)
        have hlin : (2 * m - 3) * (ℓ - 1) + (ℓ - 1) + 2 * (ℓ - 1) = 2 * (ℓ - 1) * m := by
          have : (2 * m - 3) + 1 + 2 = 2 * m := by omega
          calc (2 * m - 3) * (ℓ - 1) + (ℓ - 1) + 2 * (ℓ - 1)
              = ((2 * m - 3) + 1 + 2) * (ℓ - 1) := by ring
            _ = (2 * m) * (ℓ - 1) := by rw [this]
            _ = 2 * (ℓ - 1) * m := by ring
        omega
      · exact (hm rfl).elim
    have hA1_tot : LinDegBound (degTot3 (R := K)) (2 * (ℓ - 1)) 1 1 (ℓ - 1) A₁ := by
      intro m hm
      rw [hA1_c] at hm ⊢
      split_ifs at hm ⊢ with hm1
      · refine ⟨hm1.1, ?_⟩
        have hih := (ih (m + 1) (by omega) (by omega)).2.1
        have hmul := degTot3_mul_le (C (C (C ((m + 1 : ℕ) : K)))) (ckNum1 G x₀ (m + 1))
        have hc0 : degTot3 (C (C (C ((m + 1 : ℕ) : K)))) = 0 := degTot3_C_C _
        rw [hc0, zero_add] at hmul
        have hlin : (2 * (m + 1) - 3) * (ℓ - 1) + (ℓ - 1) = 2 * (ℓ - 1) * m := by
          have : 2 * (m + 1) - 3 + 1 = 2 * m := by omega
          calc (2 * (m + 1) - 3) * (ℓ - 1) + (ℓ - 1)
              = (2 * (m + 1) - 3 + 1) * (ℓ - 1) := by ring
            _ = (2 * m) * (ℓ - 1) := by rw [this]
            _ = 2 * (ℓ - 1) * m := by ring
        omega
      · exact (hm rfl).elim
    have hA0_y1 : LinDegBound (degY1P3 (R := K)) (2 * (b₁ - 1) + 1) 1 0 (2 * (b₁ - 1)) A₀ := by
      intro m hm
      rw [hA0_c] at hm ⊢
      split_ifs at hm ⊢ with hm1 hm2
      · subst hm1; refine ⟨le_rfl, ?_⟩; have := degY1_3_y1 (R := K); omega
      · refine ⟨by omega, ?_⟩
        have hih := (ih m hm2.2 hm2.1).2.2
        have hmul := natDegree_mul_le (p := U) (q := ckNum1 G x₀ m)
        have hlin : (2 * m - 3) * (b₁ - 1) + (b₁ - 1) + 2 * (b₁ - 1) = 2 * (b₁ - 1) * m := by
          have : (2 * m - 3) + 1 + 2 = 2 * m := by omega
          calc (2 * m - 3) * (b₁ - 1) + (b₁ - 1) + 2 * (b₁ - 1)
              = ((2 * m - 3) + 1 + 2) * (b₁ - 1) := by ring
            _ = (2 * m) * (b₁ - 1) := by rw [this]
            _ = 2 * (b₁ - 1) * m := by ring
        have hmul_rhs : (2 * (b₁ - 1) + 1) * m = 2 * (b₁ - 1) * m + m := by ring
        dsimp only [degY1P3] at hmul hU_y1 hih ⊢
        omega
      · exact (hm rfl).elim
    have hA1_y1 : LinDegBound (degY1P3 (R := K)) (2 * (b₁ - 1) + 1) 1 1 (b₁ - 1) A₁ := by
      intro m hm
      rw [hA1_c] at hm ⊢
      split_ifs at hm ⊢ with hm1
      · refine ⟨hm1.1, ?_⟩
        have hih := (ih (m + 1) (by omega) (by omega)).2.2
        have hmul := natDegree_C_mul_le (C (C ((m + 1 : ℕ) : K))) (ckNum1 G x₀ (m + 1))
        have hlin : (2 * (m + 1) - 3) * (b₁ - 1) + (b₁ - 1) = 2 * (b₁ - 1) * m := by
          have : 2 * (m + 1) - 3 + 1 = 2 * m := by omega
          calc (2 * (m + 1) - 3) * (b₁ - 1) + (b₁ - 1)
              = (2 * (m + 1) - 3 + 1) * (b₁ - 1) := by ring
            _ = (2 * m) * (b₁ - 1) := by rw [this]
            _ = 2 * (b₁ - 1) * m := by ring
        have hmul_rhs : (2 * (b₁ - 1) + 1) * m = 2 * (b₁ - 1) * m + m := by ring
        dsimp only [degY1P3] at hmul hih ⊢
        omega
      · exact (hm rfl).elim
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (degZ3_mul_le _ _) ?_
      rw [degZ3_C_C_C, zero_add]
      exact ckRaw1OfA_degZ3_le G x₀ hk ha A₀ A₁ hA0_z hA1_z
    · refine le_trans (degTot3_mul_le _ _) ?_
      have hc0 : degTot3 (C (C (C (-((k : K)⁻¹))))) = 0 := degTot3_C_C _
      rw [hc0, zero_add]
      exact ckRaw1OfA_degTot3_le G x₀ hk hℓ hℓ1 A₀ A₁ hA0_tot hA1_tot
    · refine le_trans (natDegree_C_mul_le _ _) ?_
      exact ckRaw1OfA_degY1_3_le G x₀ hk hb₁ hb₁1 A₀ A₁ hA0_y1 hA1_y1

/-- Helper: `evalJet4 z_0 g Gs` written as an explicit triple sum over the supports of `Gs`. -/
private lemma evalJet4_eq_triple_sum {R : Type*} [CommRing R] (z₀ : R) (g : R[X]) (Gs : Poly4 R) :
    evalJet4 z₀ g Gs =
      ∑ i₁ ∈ Gs.support,
        ∑ i₀ ∈ (Gs.coeff i₁).support,
          ∑ it ∈ ((Gs.coeff i₁).coeff i₀).support,
            C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) * Polynomial.X ^ it *
              g ^ i₀ * g.derivative ^ i₁ := by
  have h1 : ∀ (P : Poly4 R), P = ∑ i₁ ∈ P.support, C (P.coeff i₁) * Polynomial.X ^ i₁ :=
    Polynomial.as_sum_support_C_mul_X_pow
  conv_lhs => rw [h1 Gs]
  rw [evalJet4, map_sum]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [map_mul, map_pow]
  have hY1 : evalJet4Hom z₀ g (Polynomial.X : Poly4 R) = g.derivative := by simp [evalJet4Hom]
  rw [hY1]
  have h2 : Gs.coeff i₁ =
    ∑ i₀ ∈ (Gs.coeff i₁).support, C ((Gs.coeff i₁).coeff i₀) * Polynomial.X ^ i₀ :=
    Polynomial.as_sum_support_C_mul_X_pow _
  conv_lhs => rw [h2, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  have hY0 : evalJet4Hom z₀ g (C (Polynomial.X : ((Poly1 R)[X])[X])) = g := by simp [evalJet4Hom]
  rw [hY0]
  have h3 : (Gs.coeff i₁).coeff i₀ =
      ∑ it ∈ ((Gs.coeff i₁).coeff i₀).support,
        C (((Gs.coeff i₁).coeff i₀).coeff it) * Polynomial.X ^ it :=
    Polynomial.as_sum_support_C_mul_X_pow _
  conv_lhs => rw [h3, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun it _ => ?_
  simp only [map_mul, map_pow]
  have hX : evalJet4Hom z₀ g (C (C (Polynomial.X : (Poly1 R)[X]))) = Polynomial.X := by
    simp [evalJet4Hom]
  have hZ : evalJet4Hom z₀ g (C (C (C (((Gs.coeff i₁).coeff i₀).coeff it)))) =
      C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) := by
    simp [evalJet4Hom]
  rw [hX, hZ]

/-- Helper: `eval3 z_0 y_0 y_1 (evalX4 x_0 G).derivative` expressed via the `it = 0` slice of
`shiftX4 x_0 G`. -/
private lemma eval3_separant_eq_sum {R : Type*} [CommRing R] (G : Poly4 R) (x₀ z₀ y₀ y₁ : R) :
    eval3 z₀ y₀ y₁ (evalX4 x₀ G).derivative =
      ∑ i₁ ∈ (shiftX4 x₀ G).support,
        ∑ i₀ ∈ ((shiftX4 x₀ G).coeff i₁).support,
          if 1 ≤ i₁ then
            (i₁ : R) * ((((shiftX4 x₀ G).coeff i₁).coeff i₀).coeff 0).eval z₀ *
              y₀ ^ i₀ * y₁ ^ (i₁ - 1)
          else 0 := by
  set Gs := shiftX4 x₀ G
  set C₀ := evalX4 x₀ G
  have hC₀ : C₀ = ∑ i₁ ∈ Gs.support, C (C₀.coeff i₁) * Polynomial.X ^ i₁ := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow C₀]
    refine Finset.sum_subset ?_ ?_
    · intro i₁ hi₁
      rw [mem_support_iff] at hi₁ ⊢
      intro h0
      apply hi₁
      apply support_eq_empty.mp
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i₀ hi₀
      have hc := shiftX4_coeff_zero x₀ G i₁ i₀
      rw [h0, coeff_zero, coeff_zero] at hc
      exact mem_support_iff.mp hi₀ hc.symm
    · intro i₁ _ hi₁
      rw [mem_support_iff, not_not] at hi₁
      simp [hi₁]
  conv_lhs => rw [hC₀, derivative_sum]
  rw [← eval3Hom_apply, map_sum]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  have hd : (C (C₀.coeff i₁) * (Polynomial.X : Poly3 R) ^ i₁).derivative =
      if 1 ≤ i₁ then C (C₀.coeff i₁) * C (C (C (i₁ : R))) * Polynomial.X ^ (i₁ - 1) else 0 := by
    cases i₁ with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, ite_eq_left]
      rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
      have hcast : (C (C ((j + 1 : ℕ) : R)) : Poly2 R) = ((j + 1 : ℕ) : Poly2 R) := by simp
      rw [hcast, C_mul]
  rw [hd]
  split_ifs with hi₁
  · have hC₀i : C₀.coeff i₁ = ∑ i₀ ∈ (Gs.coeff i₁).support,
        C ((C₀.coeff i₁).coeff i₀) * Polynomial.X ^ i₀ := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (C₀.coeff i₁)]
      refine Finset.sum_subset ?_ ?_
      · intro i₀ hi₀
        rw [mem_support_iff] at hi₀ ⊢
        intro h0
        have hc := shiftX4_coeff_zero x₀ G i₁ i₀
        rw [h0, coeff_zero] at hc
        exact hi₀ hc.symm
      · intro i₀ _ hi₀
        rw [mem_support_iff, not_not] at hi₀
        simp [hi₀]
    rw [hC₀i, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [← shiftX4_coeff_zero x₀ G i₁ i₀]
    simp [eval3Hom, eval2Hom]
    ring
  · simp

/-- **Lemma 3.3 (`r = 1`):** Exact Taylor evaluation identity:
under `CharGt K Kdim`, whenever `evalJet4 z_0 f G = 0` and `u = U(z_0, f(x_0), f'(x_0)) != 0`,
we have `u^{ckExp1 k} * c_k =
  eval3 z_0 (f(x_0)) (f'(x_0)) (ckNum1 G x_0 k)` for every `k < Kdim`. -/
theorem ckNum1_eval_eq {Kdim : ℕ} (hchar : CharGt K Kdim)
    (G : Poly4 K) (x₀ z₀ : K) (f : K[X])
    (hG : evalJet4 z₀ f G = 0)
    (hu : eval3 z₀ (f.eval x₀) (f.derivative.eval x₀) (evalX4 x₀ G).derivative ≠ 0) :
    ∀ k < Kdim,
      (eval3 z₀ (f.eval x₀) (f.derivative.eval x₀) (evalX4 x₀ G).derivative) ^ (ckExp1 k) *
        (f.comp (Polynomial.X + C x₀)).coeff k =
      eval3 z₀ (f.eval x₀) (f.derivative.eval x₀) (ckNum1 G x₀ k) := by
  set y₀ := f.eval x₀
  set y₁ := f.derivative.eval x₀
  set g := f.comp (Polynomial.X + C x₀)
  set U := (evalX4 x₀ G).derivative
  set u := eval3 z₀ y₀ y₁ U
  have hg0 : g.coeff 0 = y₀ := by
    rw [coeff_zero_eq_eval_zero, eval_comp]; simp [y₀]
  have hg1 : g.coeff 1 = y₁ := by
    have hd : g.derivative = f.derivative.comp (Polynomial.X + C x₀) := by
      simp [g, Polynomial.derivative_comp]
    have h0 := congrArg (fun p : K[X] => p.eval 0) hd
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, eval_comp] at h0
    simpa [y₁] using h0
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [ckExp1, ckNum1_zero, eval3, eval2Hom, hg0]
    · by_cases hk1 : k = 1
      · subst hk1
        simp [ckExp1, ckNum1_one, eval3, hg1]
      · have hk2 : 2 ≤ k := by omega
        set Gs := shiftX4 x₀ G
        set ev := eval3Hom z₀ y₀ y₁
        set A₀ : (Poly3 K)[X] :=
          C (Polynomial.X : Poly3 K) * Polynomial.X +
            ∑ j ∈ Finset.Ico 2 k, C (U * ckNum1 G x₀ j) * Polynomial.X ^ j
        set A₁ : (Poly3 K)[X] :=
          ∑ j ∈ Finset.Ico 1 (k - 1),
            C (C (C (C ((j + 1 : ℕ) : K))) * ckNum1 G x₀ (j + 1)) * Polynomial.X ^ j
        set A₀_ev : K[X] := A₀.map ev
        set A₁_ev : K[X] := A₁.map ev
        have hA0_c : ∀ m, A₀.coeff m =
            if m = 1 then (Polynomial.X : Poly3 K)
            else if 2 ≤ m ∧ m < k then U * ckNum1 G x₀ m else 0 :=
          fun m => ckA0_coeff (R := Poly3 K) (Polynomial.X : Poly3 K) U k (ckNum1 G x₀) m
        have hA1_c : ∀ m, A₁.coeff m =
            if 1 ≤ m ∧ m < k - 1 then C (C (C ((m + 1 : ℕ) : K))) * ckNum1 G x₀ (m + 1) else 0 :=
          fun m => ckA1_coeff (R := Poly3 K)
            (fun j => C (C (C ((j + 1 : ℕ) : K))) * ckNum1 G x₀ (j + 1)) k m
        have hA₀_ev0 : A₀_ev.eval 0 = 0 := by
          rw [← coeff_zero_eq_eval_zero, coeff_map, hA0_c]; simp
        have hA₁_ev0 : A₁_ev.eval 0 = 0 := by
          rw [← coeff_zero_eq_eval_zero, coeff_map, hA1_c]; simp
        have hA₁_ev_deg : A₁_ev.coeff (k - 1) = 0 := by
          rw [coeff_map, hA1_c]; simp
        set g_u := g.comp (C (u ^ 2) * Polynomial.X)
        set g'_u := g.derivative.comp (C (u ^ 2) * Polynomial.X)
        set α : K := (k : K) * g.coeff k * u ^ (2 * k - 2)
        -- Congruence modulo `X^k`: `g_u ≡ y_0 + u^2 A_0_ev` and `g'_u ≡ y_1 + u A_1_ev + α
        -- X^{k-1}`.
        have hcong0 : (Polynomial.X : K[X]) ^ k ∣ g_u - (C y₀ + C (u ^ 2) * A₀_ev) := by
          apply dvd_X_pow_sub_of_coeff_eq
          intro m hm
          rw [comp_C_mul_X_coeff, coeff_add, coeff_C, coeff_C_mul, coeff_map, hA0_c]
          by_cases hm0 : m = 0
          · subst hm0; simp [hg0]
          · rw [ite_eq_right hm0, zero_add]
            by_cases hm1 : m = 1
            · subst hm1
              rw [ite_eq_left rfl]
              have hevy1 : ev (Polynomial.X : Poly3 K) = y₁ := by simp [ev, eval3Hom]
              rw [hevy1, hg1]; ring
            · rw [ite_eq_right hm1, ite_eq_left ⟨by omega, hm⟩, map_mul]
              have hih := ih m hm (by omega)
              have hexp : ckExp1 m = 2 * m - 3 := by unfold ckExp1; rw [ite_eq_right (by omega)]
              rw [hexp] at hih
              have hevU : ev U = u := rfl
              have hnum : ev (ckNum1 G x₀ m) = u ^ (2 * m - 3) * g.coeff m := hih.symm
              rw [hevU, hnum]
              have hpow : (u ^ 2) ^ m = u ^ 2 * (u * u ^ (2 * m - 3)) := by
                rw [← pow_mul, ← pow_succ', ← pow_add]
                congr 1; omega
              rw [hpow]; ring
        have hcong1 : (Polynomial.X : K[X]) ^ k ∣
            g'_u - ((C y₁ + C u * A₁_ev) + C α * Polynomial.X ^ (k - 1)) := by
          apply dvd_X_pow_sub_of_coeff_eq
          intro m hm
          rw [comp_C_mul_X_coeff, coeff_derivative, coeff_add, coeff_add, coeff_C, coeff_C_mul,
              coeff_map, hA1_c, coeff_C_mul_X_pow]
          by_cases hm0 : m = 0
          · subst hm0
            rw [ite_eq_left rfl, ite_eq_right (by omega : ¬(1 ≤ 0 ∧ 0 < k - 1)),
                ite_eq_right (by omega : 0 ≠ k - 1)]
            simp [hg1]
          · rw [ite_eq_right hm0, zero_add]
            by_cases hmk : m = k - 1
            · subst hmk
              rw [ite_eq_right (by omega : ¬(1 ≤ k - 1 ∧ k - 1 < k - 1)), ite_eq_left rfl]
              simp only [map_zero, mul_zero, zero_add, α]
              have hk' : k - 1 + 1 = k := by omega
              have hkc : ((k - 1 : ℕ) : K) + 1 = (k : K) := by
                rw [← Nat.cast_add_one, hk']
              rw [hk', hkc, ← pow_mul]
              have h2 : 2 * (k - 1) = 2 * k - 2 := by omega
              rw [h2]; ring
            · rw [ite_eq_left (by omega : 1 ≤ m ∧ m < k - 1), ite_eq_right hmk, add_zero, map_mul]
              have hevc : ev (C (C (C ((m + 1 : ℕ) : K)))) = ((m + 1 : ℕ) : K) := by
                simp [ev, eval3Hom, eval2Hom]
              rw [hevc]
              have hih := ih (m + 1) (by omega) (by omega)
              have hexp : ckExp1 (m + 1) = 2 * m - 1 := by
                unfold ckExp1; rw [ite_eq_right (by omega)]; omega
              rw [hexp] at hih
              have hnum : ev (ckNum1 G x₀ (m + 1)) = u ^ (2 * m - 1) * g.coeff (m + 1) := hih.symm
              rw [hnum]
              have hpow : (u ^ 2) ^ m = u * u ^ (2 * m - 1) := by
                rw [← pow_mul, ← pow_succ']
                congr 1; omega
              rw [hpow]; push_cast; ring
        -- Evaluate `(evalJet4 z_0 g Gs).comp (C (u^2) * X)` = 0 and extract `[X^{k-1}]`.
        have hGs_zero : (evalJet4 z₀ g Gs).comp (C (u ^ 2) * Polynomial.X) = 0 := by
          rw [← evalJet4_comp_shiftX z₀ x₀ f G, hG, Polynomial.zero_comp, Polynomial.zero_comp]
        have hcomp_sum :
            (evalJet4 z₀ g Gs).comp (C (u ^ 2) * Polynomial.X) =
              ∑ i₁ ∈ Gs.support, ∑ i₀ ∈ (Gs.coeff i₁).support,
                ∑ it ∈ ((Gs.coeff i₁).coeff i₀).support,
                C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) *
                  (C (u ^ 2) * Polynomial.X) ^ it * g_u ^ i₀ * g'_u ^ i₁ := by
          rw [evalJet4_eq_triple_sum, Polynomial.sum_comp]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Polynomial.sum_comp]
          refine Finset.sum_congr rfl fun i₀ _ => ?_
          rw [Polynomial.sum_comp]
          refine Finset.sum_congr rfl fun it _ => ?_
          simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            g_u, g'_u]
        -- Replace `g_u` and `g'_u` by their mod-`X^k` models without changing `[X^{k-1}]`.
        have hterm_eq : ∀ i₁ i₀ it : ℕ,
            (C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) *
              (C (u ^ 2) * Polynomial.X) ^ it * g_u ^ i₀ * g'_u ^ i₁).coeff (k - 1) =
            (C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) *
              (C (u ^ 2) * Polynomial.X) ^ it * (C y₀ + C (u ^ 2) * A₀_ev) ^ i₀ *
              ((C y₁ + C u * A₁_ev) + C α * Polynomial.X ^ (k - 1)) ^ i₁).coeff (k - 1) := by
          intro i₁ i₀ it
          apply coeff_eq_of_X_pow_dvd_sub (k := k) _ (by omega)
          have hpow0 := X_pow_dvd_pow_sub_pow hcong0 i₀
          have hpow1 := X_pow_dvd_pow_sub_pow hcong1 i₁
          have hmul01 := X_pow_dvd_mul_sub_mul hpow0 hpow1
          have hmul_all :
              C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it *
                g_u ^ i₀ * g'_u ^ i₁ -
              C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it *
                (C y₀ + C (u ^ 2) * A₀_ev) ^ i₀ *
                ((C y₁ + C u * A₁_ev) + C α * Polynomial.X ^ (k - 1)) ^ i₁ =
              (C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it) *
                (g_u ^ i₀ * g'_u ^ i₁ - (C y₀ + C (u ^ 2) * A₀_ev) ^ i₀ *
                  ((C y₁ + C u * A₁_ev) + C α * Polynomial.X ^ (k - 1)) ^ i₁) := by ring
          rw [hmul_all]
          exact dvd_mul_of_dvd_right hmul01 _
        -- Split `((C y_1 + C u * A_1_ev) + C α * X^{k-1})^i_1` into `j = 0` (raw) + `j = 1`
        -- (separant).
        have hsplit : ∀ i₁ i₀ it : ℕ,
            (C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) *
              (C (u ^ 2) * Polynomial.X) ^ it * (C y₀ + C (u ^ 2) * A₀_ev) ^ i₀ *
              ((C y₁ + C u * A₁_ev) + C α * Polynomial.X ^ (k - 1)) ^ i₁).coeff (k - 1) =
            (C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) *
              (C (u ^ 2) * Polynomial.X) ^ it * (C y₀ + C (u ^ 2) * A₀_ev) ^ i₀ *
              (C y₁ + C u * A₁_ev) ^ i₁).coeff (k - 1) +
            (if it = 0 ∧ 1 ≤ i₁ then
              (i₁ : K) * ((((Gs.coeff i₁).coeff i₀).coeff 0).eval z₀) * y₀ ^ i₀ * y₁ ^ (i₁ - 1) * α
            else 0) := by
          intro i₁ i₀ it
          set B := C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) *
            (C (u ^ 2) * Polynomial.X) ^ it * (C y₀ + C (u ^ 2) * A₀_ev) ^ i₀
          rw [add_pow (C y₁ + C u * A₁_ev) (C α * Polynomial.X ^ (k - 1)) i₁,
              Finset.mul_sum, finsetSum_coeff]
          -- Note: `add_pow a b n = ∑ j ∈ range (n + 1), a^j * b^(n - j) * choose n j`.
          -- Use `add_comm` so `j` is the exponent of `C α * X^(k - 1)`.
          rw [Finset.sum_congr rfl fun j _ => by
            -- Keep `j = i₁` (b^0) and `j = i₁ - 1` (b^1) cleanly via `add_pow` on `b + a`.
            rfl]
          -- Switch to `(C α * X^(k - 1) + (C y₁ + C u * A₁_ev))^i₁` directly:
          have hrew : ∑ j ∈ Finset.range (i₁ + 1),
              (B * ((C y₁ + C u * A₁_ev) ^ j * (C α * Polynomial.X ^ (k - 1)) ^ (i₁ - j) *
                (i₁.choose j : K[X]))).coeff (k - 1) =
              ∑ j ∈ Finset.range (i₁ + 1),
                (B * ((C α * Polynomial.X ^ (k - 1)) ^ j * (C y₁ + C u * A₁_ev) ^ (i₁ - j) *
                  (i₁.choose j : K[X]))).coeff (k - 1) := by
            rw [← finsetSum_coeff, ← finsetSum_coeff, ← Finset.mul_sum, ← Finset.mul_sum,
                ← add_pow, ← add_pow, add_comm]
          rw [hrew]
          cases i₁ with
          | zero =>
            simp
          | succ n =>
            rw [Finset.sum_range_succ']
            simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
              mul_one]
            rw [add_comm]
            congr 1
            rw [Finset.sum_range_succ']
            have hrest : ∑ j ∈ Finset.range n,
                (B * ((C α * Polynomial.X ^ (k - 1)) ^ (j + 2) *
                  (C y₁ + C u * A₁_ev) ^ (n + 1 - (j + 2)) *
                  ((n + 1).choose (j + 2) : K[X]))).coeff (k - 1) = 0 := by
              apply Finset.sum_eq_zero
              intro j _
              have hdvd_j : (Polynomial.X : K[X]) ^ k ∣
                  B * ((C α * Polynomial.X ^ (k - 1)) ^ (j + 2) *
                    (C y₁ + C u * A₁_ev) ^ (n + 1 - (j + 2)) *
                    ((n + 1).choose (j + 2) : K[X])) := by
                rw [mul_pow, ← pow_mul]
                have hge : k ≤ (k - 1) * (j + 2) := by
                  have h1 : (k - 1) * 2 ≤ (k - 1) * (j + 2) := Nat.mul_le_mul_left _ (by omega)
                  omega
                have hdivX : (Polynomial.X : K[X]) ^ k ∣ Polynomial.X ^ ((k - 1) * (j + 2)) :=
                  pow_dvd_pow Polynomial.X hge
                exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right hdivX _) _) _) _
              exact (Polynomial.X_pow_dvd_iff.mp hdvd_j) (k - 1) (by omega)
            rw [hrest, zero_add]
            simp only [Nat.zero_add, pow_one, Nat.add_sub_cancel, Nat.choose_one_right,
              Nat.cast_add, Nat.cast_one]
            have hlin_term :
                B * (C α * Polynomial.X ^ (k - 1) * (C y₁ + C u * A₁_ev) ^ n * ((n : K[X]) + 1)) =
                  (B * (C y₁ + C u * A₁_ev) ^ n * C (((n + 1 : ℕ) : K) * α)) *
                    Polynomial.X ^ (k - 1) := by
              have hnat : ((n : K[X]) + 1) = C ((n + 1 : ℕ) : K) := by simp
              have hcm : C (((n + 1 : ℕ) : K) * α) = C ((n + 1 : ℕ) : K) * C α := map_mul C _ _
              rw [hnat, hcm]; ring
            rw [hlin_term, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
                coeff_zero_eq_eval_zero]
            simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, B, hA₀_ev0, hA₁_ev0,
              mul_zero, add_zero]
            by_cases hit0 : it = 0
            · subst hit0
              simp only [pow_zero, mul_one, le_add_iff_nonneg_left, zero_le, and_self, ite_eq_left]
              push_cast; ring
            · rw [zero_pow hit0, mul_zero, zero_mul, zero_mul, zero_mul,
                  ite_eq_right (fun h => hit0 h.1)]
        -- Evaluate the `j = 0` piece: it equals `u^2 * ev (ckRaw1Step G x_0 k (ckNum1 G x_0))`.
        have hj0_eq : ∀ i₁ i₀ it,
            (C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) *
              (C (u ^ 2) * Polynomial.X) ^ it * (C y₀ + C (u ^ 2) * A₀_ev) ^ i₀ *
              (C y₁ + C u * A₁_ev) ^ i₁).coeff (k - 1) =
            u ^ 2 * ev (∑ r₀ ∈ Finset.range (i₀ + 1), ∑ r₁ ∈ Finset.range (i₁ + 1),
              if 2 ≤ 2 * it + 2 * r₀ + r₁ then
                let cPoly : Poly3 K :=
                  C (C (((Gs.coeff i₁).coeff i₀).coeff it)) *
                  C (C (C (((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K)))) *
                  (C (Polynomial.X : Poly2 K)) ^ (i₀ - r₀) *
                  (Polynomial.X : Poly3 K) ^ (i₁ - r₁) *
                  U ^ (2 * it + 2 * r₀ + r₁ - 2)
                cPoly * ((Polynomial.X ^ it * A₀ ^ r₀ * A₁ ^ r₁).coeff (k - 1))
              else 0) := by
          intro i₁ i₀ it
          have hbin0 : (C y₀ + C (u ^ 2) * A₀_ev) ^ i₀ =
              ∑ r₀ ∈ Finset.range (i₀ + 1),
                (C (u ^ 2) * A₀_ev) ^ r₀ * (C y₀) ^ (i₀ - r₀) * (i₀.choose r₀ : K[X]) := by
            rw [add_comm, add_pow]
          have hbin1 : (C y₁ + C u * A₁_ev) ^ i₁ =
              ∑ r₁ ∈ Finset.range (i₁ + 1),
                (C u * A₁_ev) ^ r₁ * (C y₁) ^ (i₁ - r₁) * (i₁.choose r₁ : K[X]) := by
            rw [add_comm, add_pow]
          rw [hbin0, Finset.mul_sum, Finset.sum_mul, finsetSum_coeff, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₀ _ => ?_
          rw [hbin1, Finset.mul_sum, finsetSum_coeff, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          have hrew_term :
              C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) *
                (C (u ^ 2) * Polynomial.X) ^ it *
                ((C (u ^ 2) * A₀_ev) ^ r₀ * C y₀ ^ (i₀ - r₀) * (i₀.choose r₀ : K[X])) *
                ((C u * A₁_ev) ^ r₁ * C y₁ ^ (i₁ - r₁) * (i₁.choose r₁ : K[X])) =
              C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀ *
                  ((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K) * y₀ ^ (i₀ - r₀) * y₁ ^ (i₁ - r₁) *
                  u ^ (2 * it + 2 * r₀ + r₁)) *
                (Polynomial.X ^ it * A₀_ev ^ r₀ * A₁_ev ^ r₁) := by
            rw [mul_pow, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, ← C_pow, ← C_pow,
                ← pow_mul, ← pow_mul, ← C_eq_natCast, ← C_eq_natCast]
            simp only [Nat.cast_mul, map_mul, map_pow, pow_add]
            ring
          rw [hrew_term, coeff_C_mul]
          split_ifs with h2
          · have hmap_prod : (Polynomial.X ^ it * A₀_ev ^ r₀ * A₁_ev ^ r₁).coeff (k - 1) =
                ev ((Polynomial.X ^ it * A₀ ^ r₀ * A₁ ^ r₁).coeff (k - 1)) := by
              rw [← coeff_map]
              simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, A₀_ev, A₁_ev]
            rw [hmap_prod, map_mul]
            have hev_c :
                ev (C (C (((Gs.coeff i₁).coeff i₀).coeff it)) *
                    C (C (C (((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K)))) *
                    C (Polynomial.X : Poly2 K) ^ (i₀ - r₀) * (Polynomial.X : Poly3 K) ^ (i₁ - r₁) *
                    U ^ (2 * it + 2 * r₀ + r₁ - 2)) =
                (((Gs.coeff i₁).coeff i₀).coeff it).eval z₀ *
                  ((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K) * y₀ ^ (i₀ - r₀) * y₁ ^ (i₁ - r₁) *
                  u ^ (2 * it + 2 * r₀ + r₁ - 2) := by
              have hevU : ev U = u := rfl
              simp only [map_mul, map_pow, hevU]
              simp [ev, eval3Hom, eval2Hom]
            rw [hev_c]
            have hpow : u ^ (2 * it + 2 * r₀ + r₁) = u ^ 2 * u ^ (2 * it + 2 * r₀ + r₁ - 2) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]; ring
          · rw [map_zero, mul_zero]
            have hcases : (it = 0 ∧ r₀ = 0 ∧ r₁ = 0) ∨ (it = 0 ∧ r₀ = 0 ∧ r₁ = 1) := by omega
            rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · simp only [pow_zero, mul_one, coeff_one]
              rw [ite_eq_right (by omega : k - 1 ≠ 0), mul_zero]
            · simp only [pow_zero, one_mul, pow_one, hA₁_ev_deg, mul_zero]
        -- Combine all three sums.
        have hzero_coeff : (0 : K) =
            u ^ 2 * ev (ckRaw1Step G x₀ k (ckNum1 G x₀)) + u * α := by
          have h0 := congrArg (fun p : K[X] => p.coeff (k - 1)) hGs_zero
          rw [coeff_zero, hcomp_sum, finsetSum_coeff] at h0
          rw [← h0]
          have hsum1 :
              ∑ i₁ ∈ Gs.support, (∑ i₀ ∈ (Gs.coeff i₁).support,
                ∑ it ∈ ((Gs.coeff i₁).coeff i₀).support,
                  C ((((Gs.coeff i₁).coeff i₀).coeff it).eval z₀) *
                    (C (u ^ 2) * Polynomial.X) ^ it * g_u ^ i₀ * g'_u ^ i₁).coeff (k - 1) =
              ∑ i₁ ∈ Gs.support, ∑ i₀ ∈ (Gs.coeff i₁).support,
                ∑ it ∈ ((Gs.coeff i₁).coeff i₀).support,
                (u ^ 2 * ev (∑ r₀ ∈ Finset.range (i₀ + 1), ∑ r₁ ∈ Finset.range (i₁ + 1),
                  if 2 ≤ 2 * it + 2 * r₀ + r₁ then
                    let cPoly : Poly3 K :=
                      C (C (((Gs.coeff i₁).coeff i₀).coeff it)) *
                      C (C (C (((i₀.choose r₀ * i₁.choose r₁ : ℕ) : K)))) *
                      (C (Polynomial.X : Poly2 K)) ^ (i₀ - r₀) *
                      (Polynomial.X : Poly3 K) ^ (i₁ - r₁) *
                      U ^ (2 * it + 2 * r₀ + r₁ - 2)
                    cPoly * ((Polynomial.X ^ it * A₀ ^ r₀ * A₁ ^ r₁).coeff (k - 1))
                  else 0) +
                (if it = 0 ∧ 1 ≤ i₁ then
                  (i₁ : K) * ((((Gs.coeff i₁).coeff i₀).coeff 0).eval z₀) * y₀ ^ i₀ * y₁ ^ (i₁ -
                    1) * α
                else 0)) := by
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [finsetSum_coeff]
            refine Finset.sum_congr rfl fun i₀ _ => ?_
            rw [finsetSum_coeff]
            refine Finset.sum_congr rfl fun it _ => ?_
            rw [hterm_eq, hsplit, hj0_eq]
          rw [hsum1]
          simp only [Finset.sum_add_distrib]
          congr 1
          · unfold ckRaw1Step ckRaw1OfA
            simp only [map_sum, Finset.mul_sum]
            rfl
          · dsimp only [u, Gs]
            rw [eval3_separant_eq_sum G x₀ z₀ y₀ y₁, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i₀ _ => ?_
            by_cases h0_in : 0 ∈ (((shiftX4 x₀ G).coeff i₁).coeff i₀).support
            · rw [Finset.sum_eq_single 0]
              · by_cases hi₁ : 1 ≤ i₁
                · simp [hi₁]
                · simp [hi₁]
              · intro it _ hne; rw [ite_eq_right (fun h => hne h.1)]
              · intro hnot; exfalso; exact hnot h0_in
            · have hc0 : (((shiftX4 x₀ G).coeff i₁).coeff i₀).coeff 0 = 0 := by
                simpa [mem_support_iff] using h0_in
              rw [Finset.sum_eq_zero]
              · simp [hc0]
              · intro it hit
                have hne : it ≠ 0 := fun h => h0_in (h ▸ hit)
                rw [ite_eq_right (fun h => hne h.1)]
        -- Cancel `u^2` and solve for `u^(2k - 3) * g.coeff k`.
        have hkne : (k : K) ≠ 0 := hchar.natCast_ne_zero (by omega) hk
        have hexp : ckExp1 k = 2 * k - 3 := by unfold ckExp1; rw [ite_eq_right (by omega)]
        rw [hexp, ckNum1_ge_two G x₀ hk2, ← eval3Hom_apply, map_mul]
        have hevk : ev (C (C (C (-((k : K)⁻¹))))) = -((k : K)⁻¹) := by
          simp [ev, eval3Hom, eval2Hom]
        rw [show eval3Hom z₀ y₀ y₁ = ev from rfl, hevk]
        have hu_pow : u * α = u ^ 2 * ((k : K) * (u ^ (2 * k - 3) * g.coeff k)) := by
          dsimp only [α]
          have hpow : u * u ^ (2 * k - 2) = u ^ 2 * u ^ (2 * k - 3) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          calc u * ((k : K) * g.coeff k * u ^ (2 * k - 2))
              = (k : K) * g.coeff k * (u * u ^ (2 * k - 2)) := by ring
            _ = (k : K) * g.coeff k * (u ^ 2 * u ^ (2 * k - 3)) := by rw [hpow]
            _ = u ^ 2 * ((k : K) * (u ^ (2 * k - 3) * g.coeff k)) := by ring
        rw [hu_pow, ← mul_add] at hzero_coeff
        have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
        have hlin : ev (ckRaw1Step G x₀ k (ckNum1 G x₀)) + (k : K) * (u ^ (2 * k - 3) * g.coeff k) =
          0 :=
          (mul_eq_zero.mp hzero_coeff.symm).resolve_left hu2
        have hsolve : (k : K) * (u ^ (2 * k - 3) * g.coeff k) =
          -ev (ckRaw1Step G x₀ k (ckNum1 G x₀)) :=
          eq_neg_of_add_eq_zero_right hlin
        calc u ^ (2 * k - 3) * g.coeff k
            = (k : K)⁻¹ * ((k : K) * (u ^ (2 * k - 3) * g.coeff k)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
          _ = (k : K)⁻¹ * (-ev (ckRaw1Step G x₀ k (ckNum1 G x₀))) := by rw [hsolve]
          _ = -(k : K)⁻¹ * ev (ckRaw1Step G x₀ k (ckNum1 G x₀)) := by ring

/-- Cleared evaluation polynomial `P_x ∈ K[z][y_0][y_1]` at order `r = 1` (Lemma 3.3). -/
def ckEvalPoly1 (G : Poly4 K) (x₀ x : K) (y_x : Poly1 K) (Kdim : ℕ) : Poly3 K :=
  let U := (evalX4 x₀ G).derivative
  let DS := ckDS1 Kdim
  (∑ k ∈ Finset.range Kdim,
    C (C (C ((x - x₀) ^ k))) * U ^ (DS - ckExp1 k) * ckNum1 G x₀ k) -
  U ^ DS * C (C y_x)

/-- **Lemma 3.3 Degree Bounds (`r = 1`):** `P_x` satisfies the exact truncated-simplex bounds
`degZ3 <= D_{S,1} a + dy`, `degTot3 <= T_P`, `degY1P3 <= B_P`. -/
theorem ckEvalPoly1_deg_bounds (G : Poly4 K) (x₀ x : K) (y_x : Poly1 K)
    {Kdim a ℓ b₁ dy : ℕ} (hK : 2 ≤ Kdim)
    (ha : degZ4 G ≤ a) (hℓ : degTot4 G ≤ ℓ) (hb₁ : degY1P4 G ≤ b₁)
    (hℓ1 : 1 ≤ ℓ) (hb₁1 : 1 ≤ b₁) (hdy : y_x.natDegree ≤ dy) :
    degZ3 (ckEvalPoly1 G x₀ x y_x Kdim) ≤ ckDS1 Kdim * a + dy ∧
    degTot3 (ckEvalPoly1 G x₀ x y_x Kdim) ≤ ckTP1 Kdim ℓ ∧
    degY1P3 (ckEvalPoly1 G x₀ x y_x Kdim) ≤ ckBP1 Kdim ℓ b₁ := by
  set U := (evalX4 x₀ G).derivative
  set DS := ckDS1 Kdim
  have hU_z : degZ3 U ≤ a := le_trans (derivative_degZ3_le _) (le_trans (evalX4_degZ3_le x₀ G) ha)
  have hU_tot : degTot3 U ≤ ℓ - 1 := by
    dsimp only [U]
    have h1 := derivative_degTot3_le (evalX4 x₀ G)
    have h2 := le_trans (evalX4_degTot3_le x₀ G) hℓ
    omega
  have hU_y1 : degY1P3 U ≤ b₁ - 1 := by
    dsimp only [U]
    have h1 := derivative_degY1_3_le (evalX4 x₀ G)
    have h2 := le_trans (evalX4_degY1_3_le x₀ G) hb₁
    omega
  have hNk := ckNum1_deg_bounds G x₀ ha hℓ hb₁ hℓ1 hb₁1
  have hZ : degZ3 (ckEvalPoly1 G x₀ x y_x Kdim) ≤ DS * a + dy := by
    change degZ3 ((∑ k ∈ Finset.range Kdim,
      C (C (C ((x - x₀) ^ k))) * U ^ (DS - ckExp1 k) * ckNum1 G x₀ k) - U ^ DS * C (C y_x)) ≤ _
    refine le_trans (degZ3_sub_le _ _) (max_le ?_ ?_)
    · refine degZ3_sum_le _ _ _ fun k hk => ?_
      have hk_lt : k < Kdim := Finset.mem_range.mp hk
      have hle : ckExp1 k ≤ DS := ckExp1_le_ckDS1 hk_lt
      refine le_trans (degZ3_mul_le _ _) ?_
      refine le_trans (Nat.add_le_add_right (degZ3_mul_le _ _) _) ?_
      rw [degZ3_C_C_C, zero_add]
      have hUp := le_trans (degZ3_pow_le U (DS - ckExp1 k)) (Nat.mul_le_mul_left _ hU_z)
      by_cases hk2 : 2 ≤ k
      · have hN := (hNk k hk2).1
        have hexp : ckExp1 k = 2 * k - 3 := by unfold ckExp1; rw [ite_eq_right (by omega)]
        rw [hexp] at hle hUp ⊢
        have hlin : (DS - (2 * k - 3)) * a + (2 * k - 3) * a = DS * a := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        omega
      · have hN0 : degZ3 (ckNum1 G x₀ k) = 0 := by
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · rw [ckNum1_zero, degZ3_y0]
          · rw [ckNum1_one, degZ3_y1]
        have hexp : ckExp1 k = 0 := by unfold ckExp1; rw [ite_eq_left (by omega)]
        rw [hexp, Nat.sub_zero] at hUp ⊢
        omega
    · refine le_trans (degZ3_mul_le _ _) ?_
      have hUp := le_trans (degZ3_pow_le U DS) (Nat.mul_le_mul_left _ hU_z)
      have hy := le_trans (degZ3_C_C y_x) hdy
      omega
  have hTot : degTot3 (ckEvalPoly1 G x₀ x y_x Kdim) ≤ ckTP1 Kdim ℓ := by
    change degTot3 ((∑ k ∈ Finset.range Kdim,
      C (C (C ((x - x₀) ^ k))) * U ^ (DS - ckExp1 k) * ckNum1 G x₀ k) - U ^ DS * C (C y_x)) ≤
      DS * (ℓ - 1) + 1
    refine le_trans (degTot3_sub_le _ _) (max_le ?_ ?_)
    · refine degTot3_sum_le _ _ _ fun k hk => ?_
      have hk_lt : k < Kdim := Finset.mem_range.mp hk
      have hle : ckExp1 k ≤ DS := ckExp1_le_ckDS1 hk_lt
      refine le_trans (degTot3_mul_le _ _) ?_
      refine le_trans (Nat.add_le_add_right (degTot3_mul_le _ _) _) ?_
      rw [degTot3_C_C, zero_add]
      have hUp := le_trans (degTot3_pow_le U (DS - ckExp1 k)) (Nat.mul_le_mul_left _ hU_tot)
      by_cases hk2 : 2 ≤ k
      · have hN := (hNk k hk2).2.1
        have hexp : ckExp1 k = 2 * k - 3 := by unfold ckExp1; rw [ite_eq_right (by omega)]
        rw [hexp] at hle hUp ⊢
        have hlin : (DS - (2 * k - 3)) * (ℓ - 1) + (2 * k - 3) * (ℓ - 1) = DS * (ℓ - 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        omega
      · have hN1 : degTot3 (ckNum1 G x₀ k) ≤ 1 := by
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · rw [ckNum1_zero]; exact degTot3_y0
          · rw [ckNum1_one]; exact degTot3_y1
        have hexp : ckExp1 k = 0 := by unfold ckExp1; rw [ite_eq_left (by omega)]
        rw [hexp, Nat.sub_zero] at hUp ⊢
        omega
    · refine le_trans (degTot3_mul_le _ _) ?_
      rw [degTot3_C_C, add_zero]
      have hUp := le_trans (degTot3_pow_le U DS) (Nat.mul_le_mul_left _ hU_tot)
      omega
  have hY1_raw : degY1P3 (ckEvalPoly1 G x₀ x y_x Kdim) ≤ DS * (b₁ - 1) + (Kdim - 1) := by
    change ((∑ k ∈ Finset.range Kdim,
      C (C (C ((x - x₀) ^ k))) * U ^ (DS - ckExp1 k) * ckNum1 G x₀ k) -
        U ^ DS * C (C y_x)).natDegree ≤
      DS * (b₁ - 1) + (Kdim - 1)
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine degY1_3_sum_le _ _ _ fun k hk => ?_
      have hk_lt : k < Kdim := Finset.mem_range.mp hk
      have hle : ckExp1 k ≤ DS := ckExp1_le_ckDS1 hk_lt
      refine le_trans natDegree_mul_le ?_
      refine le_trans (Nat.add_le_add_right (natDegree_C_mul_le _ _) _) ?_
      have hUp := le_trans (degY1_3_pow_le U (DS - ckExp1 k)) (Nat.mul_le_mul_left _ hU_y1)
      by_cases hk2 : 2 ≤ k
      · have hN := (hNk k hk2).2.2
        have hexp : ckExp1 k = 2 * k - 3 := by unfold ckExp1; rw [ite_eq_right (by omega)]
        rw [hexp] at hle hUp ⊢
        have hlin : (DS - (2 * k - 3)) * (b₁ - 1) + (2 * k - 3) * (b₁ - 1) = DS * (b₁ - 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        dsimp only [degY1P3] at hUp hN ⊢
        omega
      · have hN1 : degY1P3 (ckNum1 G x₀ k) ≤ 1 := by
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · rw [ckNum1_zero, degY1_3_C]; omega
          · rw [ckNum1_one]; exact degY1_3_y1
        have hexp : ckExp1 k = 0 := by unfold ckExp1; rw [ite_eq_left (by omega)]
        rw [hexp, Nat.sub_zero] at hUp ⊢
        dsimp only [degY1P3] at hUp hN1 ⊢
        omega
    · refine le_trans natDegree_mul_le ?_
      rw [natDegree_C, add_zero]
      have hUp := le_trans (degY1_3_pow_le U DS) (Nat.mul_le_mul_left _ hU_y1)
      dsimp only [degY1P3] at hUp ⊢
      omega
  refine ⟨hZ, hTot, le_min (le_trans (degY1_3_le_degTot3 _) hTot) hY1_raw⟩

/-- **Lemma 3.3 Exact Evaluation Identity (`r = 1`):**
For every `f` with `deg f < Kdim`, `evalJet4 z_0 f G = 0`, and `u = U(z_0, f(x_0), f'(x_0)) != 0`,
`P_x(z_0, f(x_0), f'(x_0)) = u^{D_{S,1}} * (f(x) - y_x(z_0))`. -/
theorem ckEvalPoly1_eval_eq {Kdim : ℕ} (hchar : CharGt K Kdim)
    (G : Poly4 K) (x₀ x z₀ : K) (y_x : Poly1 K) (f : K[X])
    (hf : f.natDegree < Kdim) (hG : evalJet4 z₀ f G = 0)
    (hu : eval3 z₀ (f.eval x₀) (f.derivative.eval x₀) (evalX4 x₀ G).derivative ≠ 0) :
    eval3 z₀ (f.eval x₀) (f.derivative.eval x₀) (ckEvalPoly1 G x₀ x y_x Kdim) =
      (eval3 z₀ (f.eval x₀) (f.derivative.eval x₀) (evalX4 x₀ G).derivative) ^ (ckDS1 Kdim) *
        (f.eval x - y_x.eval z₀) := by
  set y₀ := f.eval x₀
  set y₁ := f.derivative.eval x₀
  set U := (evalX4 x₀ G).derivative
  set u := eval3 z₀ y₀ y₁ U
  set DS := ckDS1 Kdim
  have hev := ckNum1_eval_eq hchar G x₀ z₀ f hG hu
  unfold ckEvalPoly1
  rw [← eval3Hom_apply, map_sub, map_sum, map_mul, map_pow]
  have hevU : eval3Hom z₀ y₀ y₁ U = u := rfl
  have hevy : eval3Hom z₀ y₀ y₁ (C (C y_x)) = y_x.eval z₀ := by simp [eval3Hom, eval2Hom]
  rw [hevU, hevy]
  have hsum :
      (∑ k ∈ Finset.range Kdim,
        eval3Hom z₀ y₀ y₁ (C (C (C ((x - x₀) ^ k))) * U ^ (DS - ckExp1 k) * ckNum1 G x₀ k)) =
      u ^ DS * f.eval x := by
    have hterm : ∀ k ∈ Finset.range Kdim,
        eval3Hom z₀ y₀ y₁ (C (C (C ((x - x₀) ^ k))) * U ^ (DS - ckExp1 k) * ckNum1 G x₀ k) =
        u ^ DS * ((f.comp (Polynomial.X + C x₀)).coeff k * (x - x₀) ^ k) := by
      intro k hk
      have hk_lt : k < Kdim := Finset.mem_range.mp hk
      have hle := ckExp1_le_ckDS1 hk_lt
      rw [map_mul, map_mul]
      have hevc : eval3Hom z₀ y₀ y₁ (C (C (C ((x - x₀) ^ k)))) = (x - x₀) ^ k := by
        simp [eval3Hom, eval2Hom]
      rw [hevc, map_pow, hevU, eval3Hom_apply, ← hev k hk_lt]
      have hpow : u ^ (DS - ckExp1 k) * u ^ ckExp1 k = u ^ DS := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      calc (x - x₀) ^ k * u ^ (DS - ckExp1 k) * (u ^ ckExp1 k * (f.comp (Polynomial.X +
        C x₀)).coeff k)
          = (u ^ (DS - ckExp1 k) * u ^ ckExp1 k) *
              ((f.comp (Polynomial.X + C x₀)).coeff k * (x - x₀) ^ k) := by ring
        _ = u ^ DS * ((f.comp (Polynomial.X + C x₀)).coeff k * (x - x₀) ^ k) := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hdeg_g : (f.comp (Polynomial.X + C x₀)).natDegree < Kdim := by
      refine lt_of_le_of_lt natDegree_comp_le ?_
      have h1 : (Polynomial.X + C x₀ : K[X]).natDegree ≤ 1 :=
        le_trans (natDegree_add_le _ _) (max_le natDegree_X_le (by simp))
      have := Nat.mul_le_mul_left f.natDegree h1
      omega
    have heval_g : (f.comp (Polynomial.X + C x₀)).eval (x - x₀) = f.eval x := by
      rw [eval_comp]; simp
    rw [← heval_g, eval_eq_sum_range' hdeg_g]
  rw [hsum, mul_sub]

end LiftR1

end Papers.grand_capacity_rs
