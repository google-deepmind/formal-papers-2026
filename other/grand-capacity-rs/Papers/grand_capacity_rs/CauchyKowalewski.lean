module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.CauchyKowalewskiLiftR1

import Mathlib.Tactic

/-!
# Lemmas 3.3 (Order `r = 0`) and 3.4: Order-0 Lift and Single-Basepoint Avoidance

Proves the order-0 finite-point Cauchy-Kowalewski Taylor lift (`ckEvalPoly0_eval_eq`) and
Lemma 3.4 single-basepoint separant avoidance over an infinite field
(`exists_good_basepoint_r1`).
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 6: Order `r = 0` Finite-Point Cauchy-Kowalewski Lift (Lemma 3.3, `r = 0`) -/

noncomputable section LiftR0

variable {K : Type*} [Field K]

/-- Inner 3-fold sum of `ckRaw0Step` parameterized directly by `A_0`. -/
def ckRaw0OfA (G₀ : Poly3R0 K) (x₀ : K) (k : ℕ) (A₀ : (Poly2 K)[X]) : Poly2 K :=
  let Gs := shiftX3R0 x₀ G₀
  let U₀ := (evalX3R0 x₀ G₀).derivative
  ∑ i₀ ∈ Gs.support,
    ∑ it ∈ (Gs.coeff i₀).support,
      ∑ r₀ ∈ Finset.range (i₀ + 1),
        if 2 ≤ 2 * it + r₀ then
          let cPoly : Poly2 K :=
            C ((Gs.coeff i₀).coeff it) *
            C (C ((i₀.choose r₀ : ℕ) : K)) *
            (Polynomial.X : Poly2 K) ^ (i₀ - r₀) *
            U₀ ^ (2 * it + r₀ - 2)
          cPoly * ((Polynomial.X ^ it * A₀ ^ r₀).coeff k)
        else 0

/-- One non-recursive Cauchy-Kowalewski step for `r = 0` given previously computed numerators
`prev : ℕ → Poly2 K`, returning the raw cleared numerator before negation. -/
def ckRaw0Step (G₀ : Poly3R0 K) (x₀ : K) (k : ℕ) (prev : ℕ → Poly2 K) : Poly2 K :=
  let A₀ : (Poly2 K)[X] := ∑ j ∈ Finset.Ico 1 k, C (prev j) * Polynomial.X ^ j
  ckRaw0OfA G₀ x₀ k A₀

/-- Structural-recursion prefix sequence for order-0 Cauchy-Kowalewski numerators. -/
private def ckNum0Seq (G₀ : Poly3R0 K) (x₀ : K) : ℕ → (ℕ → Poly2 K)
  | 0 => fun _ => 0
  | n + 1 =>
      let prev := ckNum0Seq G₀ x₀ n
      fun j =>
        if j < n then prev j
        else if j = n then
          if n = 0 then (Polynomial.X : Poly2 K)
          else -ckRaw0Step G₀ x₀ n prev
        else 0

/-- Recursive Cauchy-Kowalewski numerators `N_k ∈ K[z][y_0]` for order `r = 0`:
`N_0 = y_0`, and `N_k = -ckRaw0Step G_0 x_0 k N` for `k >= 1`. -/
def ckNum0 (G₀ : Poly3R0 K) (x₀ : K) (k : ℕ) : Poly2 K :=
  ckNum0Seq G₀ x₀ (k + 1) k

private lemma ckNum0Seq_eq_of_lt (G₀ : Poly3R0 K) (x₀ : K) :
    ∀ n j, j < n → ckNum0Seq G₀ x₀ n j = ckNum0 G₀ x₀ j := by
  intro n
  induction n with
  | zero => intro j hj; exact (Nat.not_lt_zero j hj).elim
  | succ m ih =>
    intro j hj
    rw [ckNum0Seq]
    dsimp only
    by_cases hlt : j < m
    · rw [ite_eq_left hlt]
      exact ih j hlt
    · have heq : j = m := by omega
      subst heq
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      unfold ckNum0
      rw [ckNum0Seq]
      dsimp only
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]

lemma ckNum0_zero (G₀ : Poly3R0 K) (x₀ : K) : ckNum0 G₀ x₀ 0 = (Polynomial.X : Poly2 K) := by
  unfold ckNum0
  rw [ckNum0Seq]
  simp

lemma ckNum0_pos (G₀ : Poly3R0 K) (x₀ : K) {k : ℕ} (hk : 1 ≤ k) :
    ckNum0 G₀ x₀ k = -ckRaw0Step G₀ x₀ k (ckNum0 G₀ x₀) := by
  have hstep : ckNum0 G₀ x₀ k = -ckRaw0Step G₀ x₀ k (ckNum0Seq G₀ x₀ k) := by
    unfold ckNum0
    rw [ckNum0Seq]
    dsimp only
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right (by omega : k ≠ 0)]
  rw [hstep]
  refine congrArg (- ·) ?_
  unfold ckRaw0Step
  dsimp only
  have hA₀ :
      (∑ j ∈ Finset.Ico 1 k, C (ckNum0Seq G₀ x₀ k j) * Polynomial.X ^ j) =
      (∑ j ∈ Finset.Ico 1 k, C (ckNum0 G₀ x₀ j) * Polynomial.X ^ j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ckNum0Seq_eq_of_lt G₀ x₀ k j (Finset.mem_Ico.mp hj).2]
  exact congrArg (ckRaw0OfA G₀ x₀ k) hA₀

/-- **Lemma 3.3 (`r = 0`):** Exact degree bounds on `ckNum0 G_0 x_0 k` for all `k >= 1`:
`degZ2 <= (2k - 1) a`, `degY0_2 <= (2k - 1)(l - 1) + 1`. -/
theorem ckNum0_deg_bounds (G₀ : Poly3R0 K) (x₀ : K) {a ℓ : ℕ}
    (ha : degZR0 G₀ ≤ a) (hℓ : G₀.natDegree ≤ ℓ) (hℓ1 : 1 ≤ ℓ) :
    ∀ k, 1 ≤ k →
      degZ2 (ckNum0 G₀ x₀ k) ≤ (2 * k - 1) * a ∧
      degY0_2 (ckNum0 G₀ x₀ k) ≤ (2 * k - 1) * (ℓ - 1) + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [ckNum0_pos G₀ x₀ hk]
    set Gs := shiftX3R0 x₀ G₀
    set C₀ := evalX3R0 x₀ G₀
    set U₀ := C₀.derivative
    have hGs_z : degZR0 Gs ≤ a := le_trans (shiftX3_r0_degZ_le x₀ G₀) ha
    have hGs_y0 : Gs.natDegree ≤ ℓ := le_trans (shiftX3_r0_degY0_le x₀ G₀) hℓ
    have hU_z : degZ2 U₀ ≤ a :=
      le_trans (derivative_degZ2_le C₀) (le_trans (evalX3_r0_degZ2_le x₀ G₀) ha)
    have hU_y0 : degY0_2 U₀ ≤ ℓ - 1 := by
      dsimp only [U₀, C₀]
      have h1 := derivative_degY0_2_le (evalX3R0 x₀ G₀)
      have h2 := le_trans (evalX3_r0_degY0_le x₀ G₀) hℓ
      omega
    set A₀ : (Poly2 K)[X] := ∑ j ∈ Finset.Ico 1 k, C (ckNum0 G₀ x₀ j) * Polynomial.X ^ j
    have hA0_coeff : ∀ m, A₀.coeff m = if 1 ≤ m ∧ m < k then ckNum0 G₀ x₀ m else 0 := by
      intro m
      have h := ckA1_coeff (fun j => ckNum0 G₀ x₀ j) (k + 1) m
      simp only [Nat.add_sub_cancel] at h
      exact h
    have hA0_z : LinDegBound (degZ2 (R := K)) (2 * a) 1 0 a A₀ := by
      intro m hm
      rw [hA0_coeff] at hm ⊢
      split_ifs at hm ⊢ with hm1
      · refine ⟨hm1.1, ?_⟩
        have hih := (ih m hm1.2 hm1.1).1
        have hlin : (2 * m - 1) * a + a = 2 * a * m := by
          have : 2 * m - 1 + 1 = 2 * m := by omega
          calc (2 * m - 1) * a + a = (2 * m - 1 + 1) * a := by ring
            _ = (2 * m) * a := by rw [this]
            _ = 2 * a * m := by ring
        omega
      · exact (hm rfl).elim
    have hA0_y0 : LinDegBound (degY0_2 (R := K)) (2 * (ℓ - 1)) 1 1 (ℓ - 1) A₀ := by
      intro m hm
      rw [hA0_coeff] at hm ⊢
      split_ifs at hm ⊢ with hm1
      · refine ⟨hm1.1, ?_⟩
        have hih := (ih m hm1.2 hm1.1).2
        have hlin : (2 * m - 1) * (ℓ - 1) + (ℓ - 1) = 2 * (ℓ - 1) * m := by
          have : 2 * m - 1 + 1 = 2 * m := by omega
          calc (2 * m - 1) * (ℓ - 1) + (ℓ - 1) = (2 * m - 1 + 1) * (ℓ - 1) := by ring
            _ = (2 * m) * (ℓ - 1) := by rw [this]
            _ = 2 * (ℓ - 1) * m := by ring
        omega
      · exact (hm rfl).elim
    have h1_z : degZ2 (1 : Poly2 K) = 0 := by
      apply Nat.eq_zero_of_le_zero; exact le_trans (degZ2_C 1) (by simp)
    have h1_y0 : degY0_2 (1 : Poly2 K) = 0 := by simp [degY0_2]
    have h0_y0 : degY0_2 (0 : Poly2 K) = 0 := by simp [degY0_2]
    refine ⟨?_, ?_⟩
    · rw [degZ2_neg]
      unfold ckRaw0Step ckRaw0OfA
      refine degZ2_sum_le _ _ _ fun i₀ _ => degZ2_sum_le _ _ _ fun it _ =>
        degZ2_sum_le _ _ _ fun r₀ _ => ?_
      split_ifs with h2
      · set Pprod : (Poly2 K)[X] := Polynomial.X ^ it * A₀ ^ r₀
        by_cases hcoeff0 : Pprod.coeff k = 0
        · simp [hcoeff0, degZ2_zero]
        · have hP := linDegBound_mul (degZ2 (R := K)) degZ2_zero degZ2_add_le degZ2_mul_le
            (linDegBound_X_pow (degZ2 (R := K)) h1_z (2 * a) it)
            (linDegBound_pow (degZ2 (R := K)) degZ2_zero h1_z degZ2_add_le degZ2_mul_le hA0_z r₀)
          have hpb := (hP k hcoeff0).2
          have hcoef_z : degZ2 (C ((Gs.coeff i₀).coeff it) * C (C ((i₀.choose r₀ : ℕ) : K)) *
              (Polynomial.X : Poly2 K) ^ (i₀ - r₀) * U₀ ^ (2 * it + r₀ - 2)) ≤
              a + (2 * it + r₀ - 2) * a := by
            refine le_trans (degZ2_mul_le _ _) (Nat.add_le_add ?_ ?_)
            · refine le_trans (degZ2_mul_le _ _) ?_
              have hx0 : degZ2 ((Polynomial.X : Poly2 K) ^ (i₀ - r₀)) = 0 :=
                Nat.eq_zero_of_le_zero (le_trans (degZ2_pow_le _ _) (by rw [degZ2_X, mul_zero]))
              rw [hx0, add_zero]
              refine le_trans (degZ2_mul_le _ _) ?_
              have hc0 : degZ2 (C (C ((i₀.choose r₀ : ℕ) : K))) = 0 :=
                Nat.eq_zero_of_le_zero (le_trans (degZ2_C _) (by simp))
              rw [hc0, add_zero]
              exact le_trans (degZ2_C _) (degZ_r0_le_iff.mp hGs_z i₀ it)
            · exact le_trans (degZ2_pow_le _ _) (Nat.mul_le_mul_left _ hU_z)
          refine le_trans (degZ2_mul_le _ _) ?_
          have hlin1 : 2 * a * it + r₀ * a = (2 * it + r₀) * a := by ring
          have hlin2 : (2 * it + r₀) * a = a + (2 * it + r₀ - 2) * a + a := by
            have : 2 * it + r₀ = 1 + (2 * it + r₀ - 2) + 1 := by omega
            conv_lhs => rw [this]
            ring
          have hlin3 : 2 * a * k = (2 * k - 1) * a + a := by
            set m := 2 * k - 1
            have h1 : 2 * k = m + 1 := by omega
            calc 2 * a * k = (2 * k) * a := by ring
              _ = (m + 1) * a := by rw [h1]
              _ = m * a + a := by ring
          dsimp only [Gs, U₀, A₀, C₀, Pprod] at hcoef_z hpb ⊢
          omega
      · simp [degZ2_zero]
    · rw [degY0_2, natDegree_neg]
      unfold ckRaw0Step ckRaw0OfA
      refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun i₀ hi₀ =>
        le_trans (natDegree_sum_le _ _) (Finset.sup_le fun it _ =>
          le_trans (natDegree_sum_le _ _) (Finset.sup_le fun r₀ hr₀ => ?_)))
      have hi₀_le : i₀ ≤ ℓ := le_trans (le_natDegree_of_mem_supp i₀ hi₀) hGs_y0
      have hr₀_le : r₀ ≤ i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀)
      dsimp only [Function.comp_apply]
      split_ifs with h2
      · set Pprod : (Poly2 K)[X] := Polynomial.X ^ it * A₀ ^ r₀
        by_cases hcoeff0 : Pprod.coeff k = 0
        · simp [hcoeff0]
        · have hP := linDegBound_mul (degY0_2 (R := K)) h0_y0 natDegree_add_le
            (fun _ _ => natDegree_mul_le)
            (linDegBound_X_pow (degY0_2 (R := K)) h1_y0 (2 * (ℓ - 1)) it)
            (linDegBound_pow (degY0_2 (R := K)) h0_y0 h1_y0 natDegree_add_le
              (fun _ _ => natDegree_mul_le) hA0_y0 r₀)
          have hpb := (hP k hcoeff0).2
          have hcoef_y0 : (C ((Gs.coeff i₀).coeff it) * C (C ((i₀.choose r₀ : ℕ) : K)) *
              (Polynomial.X : Poly2 K) ^ (i₀ - r₀) * U₀ ^ (2 * it + r₀ - 2)).natDegree ≤
              (i₀ - r₀) + (2 * it + r₀ - 2) * (ℓ - 1) := by
            refine le_trans natDegree_mul_le (Nat.add_le_add ?_ ?_)
            · refine le_trans natDegree_mul_le ?_
              have hz : (C ((Gs.coeff i₀).coeff it) * C (C ((i₀.choose r₀ : ℕ) : K))).natDegree =
                0 :=
                Nat.eq_zero_of_le_zero (le_trans natDegree_mul_le (by simp))
              rw [hz, zero_add]
              exact le_trans natDegree_pow_le
                (le_trans (Nat.mul_le_mul_left _ natDegree_X_le) (by rw [mul_one]))
            · exact le_trans natDegree_pow_le (Nat.mul_le_mul_left _ hU_y0)
          refine le_trans natDegree_mul_le ?_
          have hlin1 : 2 * (ℓ - 1) * it + r₀ * (ℓ - 1) = (2 * it + r₀) * (ℓ - 1) := by ring
          have hlin2 : (2 * it + r₀) * (ℓ - 1) =
              (2 * it + r₀ - 2) * (ℓ - 1) + 2 * (ℓ - 1) := by
            have : 2 * it + r₀ = (2 * it + r₀ - 2) + 2 := by omega
            conv_lhs => rw [this]
            ring
          have hlin3 : 2 * (ℓ - 1) * k + ℓ =
              (2 * k - 1) * (ℓ - 1) + 1 + 2 * (ℓ - 1) := by
            set m := 2 * k - 1
            set d := ℓ - 1
            have hk' : 2 * k = m + 1 := by omega
            have hl' : ℓ = d + 1 := by omega
            calc 2 * d * k + ℓ = (2 * k) * d + (d + 1) := by rw [hl']; ring
              _ = (m + 1) * d + (d + 1) := by rw [hk']
              _ = m * d + 1 + 2 * d := by ring
          dsimp only [Gs, U₀, A₀, C₀, Pprod, degY0_2] at hcoef_y0 hpb ⊢
          omega
      · simp

private lemma evalJet3_r0_eq_double_sum {R : Type*} [CommRing R] (z₀ : R) (g : R[X])
    (Gs : Poly3R0 R) :
    evalJet3R0 z₀ g Gs =
      ∑ i₀ ∈ Gs.support,
        ∑ it ∈ (Gs.coeff i₀).support,
          C (((Gs.coeff i₀).coeff it).eval z₀) * Polynomial.X ^ it * g ^ i₀ := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow Gs]
  rw [evalJet3R0, map_sum]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [map_mul, map_pow]
  have hY0 : evalJet3R0Hom z₀ g (Polynomial.X : Poly3R0 R) = g := by simp [evalJet3R0Hom]
  rw [hY0]
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (Gs.coeff i₀), map_sum, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun it _ => ?_
  simp only [map_mul, map_pow]
  have hX : evalJet3R0Hom z₀ g (C (Polynomial.X : (Poly1 R)[X])) = Polynomial.X := by
    simp [evalJet3R0Hom]
  have hZ : evalJet3R0Hom z₀ g (C (C ((Gs.coeff i₀).coeff it))) =
      C (((Gs.coeff i₀).coeff it).eval z₀) := by
    simp [evalJet3R0Hom]
  rw [hX, hZ]

private lemma eval2_separant0_eq_sum {R : Type*} [CommRing R] (G₀ : Poly3R0 R) (x₀ z₀ y₀ : R) :
    eval2 z₀ y₀ (evalX3R0 x₀ G₀).derivative =
      ∑ i₀ ∈ (shiftX3R0 x₀ G₀).support,
        if 1 ≤ i₀ then
          (i₀ : R) * (((shiftX3R0 x₀ G₀).coeff i₀).coeff 0).eval z₀ * y₀ ^ (i₀ - 1)
        else 0 := by
  set Gs := shiftX3R0 x₀ G₀
  set C₀ := evalX3R0 x₀ G₀
  have hC₀ : C₀ = ∑ i₀ ∈ Gs.support, C (C₀.coeff i₀) * Polynomial.X ^ i₀ := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow C₀]
    refine Finset.sum_subset ?_ ?_
    · intro i₀ hi₀
      rw [mem_support_iff] at hi₀ ⊢
      intro h0
      have hc := shiftX3_r0_coeff_zero x₀ G₀ i₀
      rw [h0, coeff_zero] at hc
      exact hi₀ hc.symm
    · intro i₀ _ hi₀
      rw [mem_support_iff, not_not] at hi₀; simp [hi₀]
  conv_lhs => rw [hC₀, derivative_sum]
  rw [← eval2Hom_apply, map_sum]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  cases i₀ with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, ite_eq_left]
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, ← shiftX3_r0_coeff_zero x₀ G₀ (j + 1)]
    simp [eval2Hom]; ring

/-- **Lemma 3.3 (`r = 0`):** Exact Taylor evaluation identity (no characteristic bound required):
whenever `evalJet3R0 z_0 f G_0 = 0` and `u_0 = U_0(z_0, f(x_0)) != 0`,
`u_0^{ckExp0 k} * c_k = eval2 z_0 (f(x_0)) (ckNum0 G_0 x_0 k)` for every `k`. -/
theorem ckNum0_eval_eq (G₀ : Poly3R0 K) (x₀ z₀ : K) (f : K[X])
    (hG : evalJet3R0 z₀ f G₀ = 0)
    (hu : eval2 z₀ (f.eval x₀) (evalX3R0 x₀ G₀).derivative ≠ 0) :
    ∀ k,
      (eval2 z₀ (f.eval x₀) (evalX3R0 x₀ G₀).derivative) ^ (ckExp0 k) *
        (f.comp (Polynomial.X + C x₀)).coeff k =
      eval2 z₀ (f.eval x₀) (ckNum0 G₀ x₀ k) := by
  set y₀ := f.eval x₀
  set g := f.comp (Polynomial.X + C x₀)
  set U₀ := (evalX3R0 x₀ G₀).derivative
  set u := eval2 z₀ y₀ U₀
  have hg0 : g.coeff 0 = y₀ := by rw [coeff_zero_eq_eval_zero, eval_comp]; simp [y₀]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [ckExp0, ckNum0_zero, eval2, hg0]
    · have hk1 : 1 ≤ k := by omega
      set Gs := shiftX3R0 x₀ G₀
      set ev := eval2Hom z₀ y₀
      set A₀ : (Poly2 K)[X] := ∑ j ∈ Finset.Ico 1 k, C (ckNum0 G₀ x₀ j) * Polynomial.X ^ j
      set A₀_ev : K[X] := A₀.map ev
      have hA0_coeff : ∀ m, A₀.coeff m = if 1 ≤ m ∧ m < k then ckNum0 G₀ x₀ m else 0 := by
        intro m
        have h := ckA1_coeff (fun j => ckNum0 G₀ x₀ j) (k + 1) m
        simp only [Nat.add_sub_cancel] at h
        exact h
      have hA₀_ev0 : A₀_ev.eval 0 = 0 := by
        rw [← coeff_zero_eq_eval_zero, coeff_map, hA0_coeff]; simp
      have hA₀_ev_deg : A₀_ev.coeff k = 0 := by
        rw [coeff_map, hA0_coeff]; simp
      set g_u := g.comp (C (u ^ 2) * Polynomial.X)
      set α : K := g.coeff k * u ^ (2 * k)
      have hcong0 : (Polynomial.X : K[X]) ^ (k + 1) ∣
          g_u - ((C y₀ + C u * A₀_ev) + C α * Polynomial.X ^ k) := by
        apply dvd_X_pow_sub_of_coeff_eq
        intro m hm
        rw [comp_C_mul_X_coeff, coeff_add, coeff_add, coeff_C, coeff_C_mul, coeff_map, hA0_coeff,
            coeff_C_mul_X_pow]
        by_cases hm0 : m = 0
        · subst hm0
          rw [ite_eq_left rfl, ite_eq_right (by omega : ¬(1 ≤ 0 ∧ 0 < k)),
              ite_eq_right (by omega : 0 ≠ k)]
          simp [hg0]
        · rw [ite_eq_right hm0, zero_add]
          by_cases hmk : m = k
          · subst m
            rw [ite_eq_right (by omega : ¬(1 ≤ k ∧ k < k)), ite_eq_left rfl]
            simp only [map_zero, mul_zero, zero_add, α, ← pow_mul]
          · rw [ite_eq_left (by omega : 1 ≤ m ∧ m < k), ite_eq_right hmk, add_zero]
            have hih := ih m (by omega)
            have hexp : ckExp0 m = 2 * m - 1 := by unfold ckExp0; rw [ite_eq_right hm0]
            rw [hexp] at hih
            have hnum : ev (ckNum0 G₀ x₀ m) = u ^ (2 * m - 1) * g.coeff m := hih.symm
            rw [hnum]
            have hpow : (u ^ 2) ^ m = u * u ^ (2 * m - 1) := by
              rw [← pow_mul, ← pow_succ']; congr 1; omega
            rw [hpow]; ring
      have hGs_zero : (evalJet3R0 z₀ g Gs).comp (C (u ^ 2) * Polynomial.X) = 0 := by
        rw [← evalJet3_r0_comp_shiftX z₀ x₀ f G₀, hG, Polynomial.zero_comp, Polynomial.zero_comp]
      have hcomp_sum :
          (evalJet3R0 z₀ g Gs).comp (C (u ^ 2) * Polynomial.X) =
            ∑ i₀ ∈ Gs.support, ∑ it ∈ (Gs.coeff i₀).support,
              C (((Gs.coeff i₀).coeff it).eval z₀) *
                (C (u ^ 2) * Polynomial.X) ^ it * g_u ^ i₀ := by
        rw [evalJet3_r0_eq_double_sum, Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun it _ => ?_
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          g_u]
      have hterm_eq : ∀ i₀ it : ℕ,
          (C (((Gs.coeff i₀).coeff it).eval z₀) *
            (C (u ^ 2) * Polynomial.X) ^ it * g_u ^ i₀).coeff k =
          (C (((Gs.coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it *
            ((C y₀ + C u * A₀_ev) + C α * Polynomial.X ^ k) ^ i₀).coeff k := by
        intro i₀ it
        apply coeff_eq_of_X_pow_dvd_sub (k := k + 1) _ (Nat.lt_succ_self k)
        have hpow := X_pow_dvd_pow_sub_pow hcong0 i₀
        have hid :
            C (((Gs.coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it * g_u ^ i₀ -
            C (((Gs.coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it *
              ((C y₀ + C u * A₀_ev) + C α * Polynomial.X ^ k) ^ i₀ =
            (C (((Gs.coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it) *
              (g_u ^ i₀ - ((C y₀ + C u * A₀_ev) + C α * Polynomial.X ^ k) ^ i₀) := by ring
        rw [hid]
        exact dvd_mul_of_dvd_right hpow _
      have hsplit : ∀ i₀ it : ℕ,
          (C (((Gs.coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it *
            ((C y₀ + C u * A₀_ev) + C α * Polynomial.X ^ k) ^ i₀).coeff k =
          (C (((Gs.coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it *
            (C y₀ + C u * A₀_ev) ^ i₀).coeff k +
          (if it = 0 ∧ 1 ≤ i₀ then
            (i₀ : K) * (((Gs.coeff i₀).coeff 0).eval z₀) * y₀ ^ (i₀ - 1) * α
          else 0) := by
        intro i₀ it
        set B := C (((Gs.coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it
        rw [add_comm (C y₀ + C u * A₀_ev), add_pow, Finset.mul_sum, finsetSum_coeff]
        cases i₀ with
        | zero => simp
        | succ n =>
          rw [Finset.sum_range_succ']
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
          rw [add_comm]
          congr 1
          rw [Finset.sum_range_succ']
          have hrest : ∑ j ∈ Finset.range n,
              (B * ((C α * Polynomial.X ^ k) ^ (j + 2) * (C y₀ + C u * A₀_ev) ^ (n + 1 - (j + 2)) *
                ((n + 1).choose (j + 2) : K[X]))).coeff k = 0 := by
            apply Finset.sum_eq_zero; intro j _
            have hdvd_j : (Polynomial.X : K[X]) ^ (k + 1) ∣
                B * ((C α * Polynomial.X ^ k) ^ (j + 2) * (C y₀ + C u * A₀_ev) ^ (n + 1 - (j + 2)) *
                  ((n + 1).choose (j + 2) : K[X])) := by
              rw [mul_pow, ← pow_mul]
              have hge : k + 1 ≤ k * (j + 2) := by
                have h1 : k * 2 ≤ k * (j + 2) := Nat.mul_le_mul_left _ (by omega)
                omega
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X hge) _) _) _) _
            exact (Polynomial.X_pow_dvd_iff.mp hdvd_j) k (Nat.lt_succ_self k)
          rw [hrest, zero_add]
          simp only [Nat.zero_add, pow_one, Nat.add_sub_cancel, Nat.choose_one_right,
            Nat.cast_add, Nat.cast_one]
          have hlin : B * (C α * Polynomial.X ^ k * (C y₀ + C u * A₀_ev) ^ n * ((n : K[X]) + 1)) =
              (B * (C y₀ + C u * A₀_ev) ^ n * C (((n + 1 : ℕ) : K) * α)) * Polynomial.X ^ k := by
            have hnat : ((n : K[X]) + 1) = C ((n + 1 : ℕ) : K) := by simp
            have hcm : C (((n + 1 : ℕ) : K) * α) = C ((n + 1 : ℕ) : K) * C α := map_mul C _ _
            rw [hnat, hcm]; ring
          rw [hlin, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
          simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, B, hA₀_ev0, mul_zero, add_zero]
          by_cases hit0 : it = 0
          · subst hit0
            simp only [pow_zero, mul_one, le_add_iff_nonneg_left, zero_le, and_self, ite_eq_left]
            push_cast; ring
          · rw [zero_pow hit0, mul_zero, zero_mul, zero_mul, ite_eq_right (fun h => hit0 h.1)]
      have hj0_eq : ∀ i₀ it,
          (C (((Gs.coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it *
            (C y₀ + C u * A₀_ev) ^ i₀).coeff k =
          u ^ 2 * ev (∑ r₀ ∈ Finset.range (i₀ + 1),
            if 2 ≤ 2 * it + r₀ then
              let cPoly : Poly2 K :=
                C ((Gs.coeff i₀).coeff it) * C (C ((i₀.choose r₀ : ℕ) : K)) *
                (Polynomial.X : Poly2 K) ^ (i₀ - r₀) * U₀ ^ (2 * it + r₀ - 2)
              cPoly * ((Polynomial.X ^ it * A₀ ^ r₀).coeff k)
            else 0) := by
        intro i₀ it
        rw [add_comm (C y₀), add_pow, Finset.mul_sum, finsetSum_coeff, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        have hrew : C (((Gs.coeff i₀).coeff it).eval z₀) * (C (u ^ 2) * Polynomial.X) ^ it *
            ((C u * A₀_ev) ^ r₀ * C y₀ ^ (i₀ - r₀) * (i₀.choose r₀ : K[X])) =
            C (((Gs.coeff i₀).coeff it).eval z₀ * ((i₀.choose r₀ : ℕ) : K) * y₀ ^ (i₀ - r₀) *
                u ^ (2 * it + r₀)) * (Polynomial.X ^ it * A₀_ev ^ r₀) := by
          rw [mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, ← pow_mul, ← C_eq_natCast]
          simp only [map_mul, map_pow, pow_add]; ring
        rw [hrew, coeff_C_mul]
        split_ifs with h2
        · have hmap_prod : (Polynomial.X ^ it * A₀_ev ^ r₀).coeff k =
              ev ((Polynomial.X ^ it * A₀ ^ r₀).coeff k) := by
            rw [← coeff_map]
            simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, A₀_ev]
          rw [hmap_prod, map_mul]
          have hev_c :
              ev (C ((Gs.coeff i₀).coeff it) * C (C ((i₀.choose r₀ : ℕ) : K)) *
                  (Polynomial.X : Poly2 K) ^ (i₀ - r₀) * U₀ ^ (2 * it + r₀ - 2)) =
              ((Gs.coeff i₀).coeff it).eval z₀ * ((i₀.choose r₀ : ℕ) : K) * y₀ ^ (i₀ - r₀) *
                u ^ (2 * it + r₀ - 2) := by
            have hevU : ev U₀ = u := rfl
            simp only [map_mul, map_pow, hevU]
            simp [ev, eval2Hom]
          rw [hev_c]
          have hpow : u ^ (2 * it + r₀) = u ^ 2 * u ^ (2 * it + r₀ - 2) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; ring
        · rw [map_zero, mul_zero]
          have hcases : (it = 0 ∧ r₀ = 0) ∨ (it = 0 ∧ r₀ = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [pow_zero, mul_one, coeff_one]
            rw [ite_eq_right hk0, mul_zero]
          · simp only [pow_zero, one_mul, pow_one, hA₀_ev_deg, mul_zero]
      have hzero_coeff : (0 : K) = u ^ 2 * ev (ckRaw0Step G₀ x₀ k (ckNum0 G₀ x₀)) + u * α := by
        have h0 := congrArg (fun p : K[X] => p.coeff k) hGs_zero
        rw [coeff_zero, hcomp_sum, finsetSum_coeff] at h0
        rw [← h0]
        have hsum1 :
            ∑ i₀ ∈ Gs.support, (∑ it ∈ (Gs.coeff i₀).support,
              C (((Gs.coeff i₀).coeff it).eval z₀) *
                (C (u ^ 2) * Polynomial.X) ^ it * g_u ^ i₀).coeff k =
            ∑ i₀ ∈ Gs.support, ∑ it ∈ (Gs.coeff i₀).support,
              (u ^ 2 * ev (∑ r₀ ∈ Finset.range (i₀ + 1),
                if 2 ≤ 2 * it + r₀ then
                  let cPoly : Poly2 K :=
                    C ((Gs.coeff i₀).coeff it) * C (C ((i₀.choose r₀ : ℕ) : K)) *
                    (Polynomial.X : Poly2 K) ^ (i₀ - r₀) * U₀ ^ (2 * it + r₀ - 2)
                  cPoly * ((Polynomial.X ^ it * A₀ ^ r₀).coeff k)
                else 0) +
              (if it = 0 ∧ 1 ≤ i₀ then
                (i₀ : K) * (((Gs.coeff i₀).coeff 0).eval z₀) * y₀ ^ (i₀ - 1) * α
              else 0)) := by
          refine Finset.sum_congr rfl fun i₀ _ => ?_
          rw [finsetSum_coeff]
          refine Finset.sum_congr rfl fun it _ => ?_
          rw [hterm_eq, hsplit, hj0_eq]
        rw [hsum1]
        simp only [Finset.sum_add_distrib]
        congr 1
        · unfold ckRaw0Step ckRaw0OfA; simp only [map_sum, Finset.mul_sum]; rfl
        · dsimp only [u, Gs]
          rw [eval2_separant0_eq_sum G₀ x₀ z₀ y₀, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₀ _ => ?_
          by_cases h0_in : 0 ∈ ((shiftX3R0 x₀ G₀).coeff i₀).support
          · rw [Finset.sum_eq_single 0]
            · by_cases hi₀ : 1 ≤ i₀ <;> simp [hi₀]
            · intro it _ hne; rw [ite_eq_right (fun h => hne h.1)]
            · intro hnot; exfalso; exact hnot h0_in
          · have hc0 : ((shiftX3R0 x₀ G₀).coeff i₀).coeff 0 = 0 := by
              simpa [mem_support_iff] using h0_in
            rw [Finset.sum_eq_zero]
            · simp [hc0]
            · intro it hit
              have hne : it ≠ 0 := fun h => h0_in (h ▸ hit)
              rw [ite_eq_right (fun h => hne h.1)]
      have hexp : ckExp0 k = 2 * k - 1 := by unfold ckExp0; rw [ite_eq_right hk0]
      rw [hexp, ckNum0_pos G₀ x₀ hk1, ← eval2Hom_apply, map_neg]
      have hu_pow : u * α = u ^ 2 * (u ^ (2 * k - 1) * g.coeff k) := by
        dsimp only [α]
        have hpow : u * u ^ (2 * k) = u ^ 2 * u ^ (2 * k - 1) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        calc u * (g.coeff k * u ^ (2 * k)) = g.coeff k * (u * u ^ (2 * k)) := by ring
          _ = g.coeff k * (u ^ 2 * u ^ (2 * k - 1)) := by rw [hpow]
          _ = u ^ 2 * (u ^ (2 * k - 1) * g.coeff k) := by ring
      rw [hu_pow, ← mul_add] at hzero_coeff
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      have hlin := (mul_eq_zero.mp hzero_coeff.symm).resolve_left hu2
      have hres := eq_neg_of_add_eq_zero_right hlin
      simpa [ev] using hres

/-- Cleared evaluation polynomial `P_{x,0} ∈ K[z][y_0]` at order `r = 0`. -/
def ckEvalPoly0 (G₀ : Poly3R0 K) (x₀ x : K) (y_x : Poly1 K) (Kdim : ℕ) : Poly2 K :=
  let U₀ := (evalX3R0 x₀ G₀).derivative
  let DS := ckDS0 Kdim
  (∑ k ∈ Finset.range Kdim,
    C (C ((x - x₀) ^ k)) * U₀ ^ (DS - ckExp0 k) * ckNum0 G₀ x₀ k) -
  U₀ ^ DS * C y_x

/-- **Lemma 3.3 Degree Bounds (`r = 0`):** `degZ2 <= D_{S,0} a + dy`, `degY0_2 <= T_{P,0}`. -/
theorem ckEvalPoly0_deg_bounds (G₀ : Poly3R0 K) (x₀ x : K) (y_x : Poly1 K)
    {Kdim a ℓ dy : ℕ} (_hK : 1 ≤ Kdim)
    (ha : degZR0 G₀ ≤ a) (hℓ : G₀.natDegree ≤ ℓ) (hℓ1 : 1 ≤ ℓ) (hdy : y_x.natDegree ≤ dy) :
    degZ2 (ckEvalPoly0 G₀ x₀ x y_x Kdim) ≤ ckDS0 Kdim * a + dy ∧
    degY0_2 (ckEvalPoly0 G₀ x₀ x y_x Kdim) ≤ ckTP0 Kdim ℓ := by
  set U₀ := (evalX3R0 x₀ G₀).derivative
  set DS := ckDS0 Kdim
  have hU_z : degZ2 U₀ ≤ a :=
    le_trans (derivative_degZ2_le _) (le_trans (evalX3_r0_degZ2_le x₀ G₀) ha)
  have hU_y0 : degY0_2 U₀ ≤ ℓ - 1 := by
    dsimp only [U₀]
    have h1 := derivative_degY0_2_le (evalX3R0 x₀ G₀)
    have h2 := le_trans (evalX3_r0_degY0_le x₀ G₀) hℓ
    omega
  have hNk := ckNum0_deg_bounds G₀ x₀ ha hℓ hℓ1
  refine ⟨?_, ?_⟩
  · change degZ2 ((∑ k ∈ Finset.range Kdim,
      C (C ((x - x₀) ^ k)) * U₀ ^ (DS - ckExp0 k) * ckNum0 G₀ x₀ k) - U₀ ^ DS * C y_x) ≤
      DS * a + dy
    refine le_trans (degZ2_sub_le _ _) (max_le ?_ ?_)
    · refine degZ2_sum_le _ _ _ fun k hk => ?_
      have hk_lt : k < Kdim := Finset.mem_range.mp hk
      have hle : ckExp0 k ≤ DS := ckExp0_le_ckDS0 hk_lt
      refine le_trans (degZ2_mul_le _ _) ?_
      refine le_trans (Nat.add_le_add_right (degZ2_mul_le _ _) _) ?_
      have hc0 : degZ2 (C (C ((x - x₀) ^ k))) = 0 :=
        Nat.eq_zero_of_le_zero (le_trans (degZ2_C _) (by simp))
      rw [hc0, zero_add]
      have hUp := le_trans (degZ2_pow_le U₀ (DS - ckExp0 k)) (Nat.mul_le_mul_left _ hU_z)
      by_cases hk1 : 1 ≤ k
      · have hN := (hNk k hk1).1
        have hexp : ckExp0 k = 2 * k - 1 := by unfold ckExp0; rw [ite_eq_right (by omega)]
        rw [hexp] at hle hUp ⊢
        have hlin : (DS - (2 * k - 1)) * a + (2 * k - 1) * a = DS * a := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        omega
      · have hk0 : k = 0 := by omega
        subst hk0
        have hExp0 : ckExp0 0 = 0 := rfl
        rw [hExp0, Nat.sub_zero] at hUp ⊢
        rw [ckNum0_zero, degZ2_X, add_zero]
        omega
    · refine le_trans (degZ2_mul_le _ _) ?_
      have hUp := le_trans (degZ2_pow_le U₀ DS) (Nat.mul_le_mul_left _ hU_z)
      have hy := le_trans (degZ2_C y_x) hdy
      omega
  · change ((∑ k ∈ Finset.range Kdim,
      C (C ((x - x₀) ^ k)) * U₀ ^ (DS - ckExp0 k) * ckNum0 G₀ x₀ k) - U₀ ^ DS * C y_x).natDegree ≤
      DS * (ℓ - 1) + 1
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
      have hk_lt : k < Kdim := Finset.mem_range.mp hk
      have hle : ckExp0 k ≤ DS := ckExp0_le_ckDS0 hk_lt
      refine le_trans natDegree_mul_le ?_
      refine le_trans (Nat.add_le_add_right (natDegree_C_mul_le _ _) _) ?_
      have hUp := le_trans natDegree_pow_le (Nat.mul_le_mul_left (DS - ckExp0 k) hU_y0)
      by_cases hk1 : 1 ≤ k
      · have hN := (hNk k hk1).2
        have hexp : ckExp0 k = 2 * k - 1 := by unfold ckExp0; rw [ite_eq_right (by omega)]
        rw [hexp] at hle hUp ⊢
        have hlin : (DS - (2 * k - 1)) * (ℓ - 1) + (2 * k - 1) * (ℓ - 1) = DS * (ℓ - 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        dsimp only [degY0_2] at hUp hN ⊢
        omega
      · have hk0 : k = 0 := by omega
        subst hk0
        have hX : (ckNum0 G₀ x₀ 0).natDegree ≤ 1 := by rw [ckNum0_zero]; exact natDegree_X_le
        have hExp0 : ckExp0 0 = 0 := rfl
        rw [hExp0, Nat.sub_zero] at hUp ⊢
        omega
    · refine le_trans natDegree_mul_le ?_
      rw [natDegree_C, add_zero]
      have hUp := le_trans natDegree_pow_le (Nat.mul_le_mul_left DS hU_y0)
      omega

/-- **Lemma 3.3 Exact Evaluation Identity (`r = 0`):**
`P_{x,0}(z_0, f(x_0)) = u_0^{D_{S,0}} * (f(x) - y_x(z_0))`. -/
theorem ckEvalPoly0_eval_eq (G₀ : Poly3R0 K) (x₀ x z₀ : K) (y_x : Poly1 K) (f : K[X])
    {Kdim : ℕ} (hf : f.natDegree < Kdim) (hG : evalJet3R0 z₀ f G₀ = 0)
    (hu : eval2 z₀ (f.eval x₀) (evalX3R0 x₀ G₀).derivative ≠ 0) :
    eval2 z₀ (f.eval x₀) (ckEvalPoly0 G₀ x₀ x y_x Kdim) =
      (eval2 z₀ (f.eval x₀) (evalX3R0 x₀ G₀).derivative) ^ (ckDS0 Kdim) *
        (f.eval x - y_x.eval z₀) := by
  set y₀ := f.eval x₀
  set U₀ := (evalX3R0 x₀ G₀).derivative
  set u := eval2 z₀ y₀ U₀
  set DS := ckDS0 Kdim
  have hev := ckNum0_eval_eq G₀ x₀ z₀ f hG hu
  unfold ckEvalPoly0
  rw [← eval2Hom_apply, map_sub, map_sum, map_mul, map_pow]
  have hevU : eval2Hom z₀ y₀ U₀ = u := rfl
  have hevy : eval2Hom z₀ y₀ (C y_x) = y_x.eval z₀ := by simp [eval2Hom]
  rw [hevU, hevy]
  have hsum :
      (∑ k ∈ Finset.range Kdim,
        eval2Hom z₀ y₀ (C (C ((x - x₀) ^ k)) * U₀ ^ (DS - ckExp0 k) * ckNum0 G₀ x₀ k)) =
      u ^ DS * f.eval x := by
    have hterm : ∀ k ∈ Finset.range Kdim,
        eval2Hom z₀ y₀ (C (C ((x - x₀) ^ k)) * U₀ ^ (DS - ckExp0 k) * ckNum0 G₀ x₀ k) =
        u ^ DS * ((f.comp (Polynomial.X + C x₀)).coeff k * (x - x₀) ^ k) := by
      intro k hk
      have hk_lt : k < Kdim := Finset.mem_range.mp hk
      have hle := ckExp0_le_ckDS0 hk_lt
      rw [map_mul, map_mul]
      have hevc : eval2Hom z₀ y₀ (C (C ((x - x₀) ^ k))) = (x - x₀) ^ k := by simp [eval2Hom]
      rw [hevc, map_pow, hevU, eval2Hom_apply, ← hev k]
      have hpow : u ^ (DS - ckExp0 k) * u ^ ckExp0 k = u ^ DS := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      calc (x - x₀) ^ k * u ^ (DS - ckExp0 k) * (u ^ ckExp0 k * (f.comp (Polynomial.X +
        C x₀)).coeff k)
          = (u ^ (DS - ckExp0 k) * u ^ ckExp0 k) *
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

end LiftR0

/-! ## Section 7: Finite-Point Separant Avoidance (Lemma 3.4) -/

noncomputable section Avoidance

variable {K : Type*} [Field K] [Infinite K]

/-- Over an infinite field `K`, any finite set of nonzero univariate polynomials admits a common
non-root `x_0 in K`. -/
lemma exists_forall_eval_ne_zero (Ps : Finset K[X]) (hne : ∀ p ∈ Ps, p ≠ 0) :
    ∃ x₀ : K, ∀ p ∈ Ps, p.eval x₀ ≠ 0 := by
  classical
  let bad : Finset K := Ps.biUnion fun p => p.roots.toFinset
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset bad
  refine ⟨x₀, fun p hp h0 => ?_⟩
  apply hx₀
  rw [Finset.mem_biUnion]
  exact ⟨p, hp, Multiset.mem_toFinset.mpr ((mem_roots (hne p hp)).mpr h0)⟩

omit [Infinite K] in
/-- Extract a nonzero univariate `X`-polynomial from any nonzero `p ∈ (Poly1 K)[X]` by projecting
onto a nonzero `z`-coefficient index. -/
private lemma exists_xPoly_of_ZX_ne_zero {p : (Poly1 K)[X]} (hp : p ≠ 0) :
    ∃ q : K[X], q ≠ 0 ∧ ∀ x₀ : K, q.eval x₀ ≠ 0 → evalXZX x₀ p ≠ 0 := by
  obtain ⟨ix₀, hix₀⟩ := support_nonempty.mpr hp
  have hne_ix : p.coeff ix₀ ≠ 0 := mem_support_iff.mp hix₀
  obtain ⟨iz₀, hiz₀⟩ := support_nonempty.mpr hne_ix
  have hne_iz : (p.coeff ix₀).coeff iz₀ ≠ 0 := mem_support_iff.mp hiz₀
  let q' : K[X] := ∑ ix ∈ p.support, C ((p.coeff ix).coeff iz₀) * Polynomial.X ^ ix
  refine ⟨q', ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun r : K[X] => r.coeff ix₀) h0
    rw [coeff_zero, finsetSum_coeff] at hc
    have hterm : ∀ ix ∈ p.support,
        (C ((p.coeff ix).coeff iz₀) * Polynomial.X ^ ix).coeff ix₀ =
          if ix₀ = ix then (p.coeff ix).coeff iz₀ else 0 := fun ix _ => coeff_C_mul_X_pow _ _ _
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single ix₀] at hc
    · rw [ite_eq_left rfl] at hc; exact hne_iz hc
    · intro ix _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro hnot; exact (hnot hix₀).elim
  · intro x₀ hqx hzero
    apply hqx
    have hco : (evalXZX x₀ p).coeff iz₀ = q'.eval x₀ := by
      have hsup : evalXZX x₀ p = ∑ ix ∈ p.support, p.coeff ix * C (x₀ ^ ix) := by
        conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
        rw [map_sum]
        refine Finset.sum_congr rfl fun ix _ => ?_
        simp [evalXZX, C_pow]
      rw [hsup, finsetSum_coeff]
      dsimp only [q']
      rw [← coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun ix _ => ?_
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
      rw [mul_comm, coeff_C_mul, mul_comm]
    rw [← hco, hzero, coeff_zero]

/-- **Lemma 3.4 (`r = 1` Single-Basepoint Avoidance):**
For any nonzero `G ∈ Poly4 K` and any finite set `S` of regular pairs `(z_0, f)` (satisfying
`evalJet4 z_0 f G.derivative != 0`), there exists `x_0 ∈ K` such that:
1. `degY1P3 (evalX4 x_0 G) = degY1P4 G` (so `evalX4 x_0 G != 0` with no degree drop), and
2. `eval3 z_0 (f(x_0)) (f'(x_0)) (evalX4 x_0 G).derivative != 0` for every `(z_0, f) ∈ S`. -/
theorem exists_good_basepoint_r1 (G : Poly4 K) (hG : G ≠ 0)
    (S : Finset (K × K[X])) (hreg : ∀ p ∈ S, evalJet4 p.1 p.2 G.derivative ≠ 0) :
    ∃ x₀ : K,
      degY1P3 (evalX4 x₀ G) = degY1P4 G ∧
      ∀ p ∈ S, eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) (evalX4 x₀ G).derivative ≠ 0 := by
  classical
  have hlc : G.coeff G.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hG
  obtain ⟨i₀, hi₀⟩ := support_nonempty.mpr hlc
  obtain ⟨q_lc, hq_lc_ne, hq_lc⟩ := exists_xPoly_of_ZX_ne_zero (mem_support_iff.mp hi₀)
  let Ps : Finset K[X] := insert q_lc (S.image fun p => evalJet4 p.1 p.2 G.derivative)
  have hPs_ne : ∀ r ∈ Ps, r ≠ 0 := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hmem
    · exact hq_lc_ne
    · rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩
      exact hreg p hp
  obtain ⟨x₀, hx₀⟩ := exists_forall_eval_ne_zero Ps hPs_ne
  refine ⟨x₀, ?_, ?_⟩
  · apply le_antisymm (evalX4_degY1_3_le x₀ G)
    apply le_natDegree_of_ne_zero
    intro h0
    have hcoeff : ((evalX4 x₀ G).coeff G.natDegree).coeff i₀ =
        evalXZX x₀ ((G.coeff G.natDegree).coeff i₀) := by
      simp [evalX4, coeff_map]
    dsimp only [degY1P4] at h0
    rw [h0, coeff_zero] at hcoeff
    exact hq_lc x₀ (hx₀ q_lc (Finset.mem_insert_self _ _)) hcoeff.symm
  · intro p hp
    have hne := hx₀ (evalJet4 p.1 p.2 G.derivative)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    rwa [eval_evalJet4_eq_eval3_evalX4, evalX4_derivative] at hne

/-- **Lemma 3.4 (`r = 0` Single-Basepoint Avoidance):**
For any nonzero `G_0 ∈ Poly3R0 K` and any finite set `S` of regular pairs `(z_0, f)` (satisfying
`evalJet3R0 z_0 f G_0.derivative != 0`), there exists `x_0 ∈ K` preserving `degY0` and
nonvanishing of the separant at every `(z_0, f) ∈ S`. -/
theorem exists_good_basepoint_r0 (G₀ : Poly3R0 K) (hG : G₀ ≠ 0)
    (S : Finset (K × K[X])) (hreg : ∀ p ∈ S, evalJet3R0 p.1 p.2 G₀.derivative ≠ 0) :
    ∃ x₀ : K,
      degY0_2 (evalX3R0 x₀ G₀) = G₀.natDegree ∧
      ∀ p ∈ S, eval2 p.1 (p.2.eval x₀) (evalX3R0 x₀ G₀).derivative ≠ 0 := by
  classical
  have hlc : G₀.coeff G₀.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hG
  obtain ⟨q_lc, hq_lc_ne, hq_lc⟩ := exists_xPoly_of_ZX_ne_zero hlc
  let Ps : Finset K[X] := insert q_lc (S.image fun p => evalJet3R0 p.1 p.2 G₀.derivative)
  have hPs_ne : ∀ r ∈ Ps, r ≠ 0 := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hmem
    · exact hq_lc_ne
    · rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩
      exact hreg p hp
  obtain ⟨x₀, hx₀⟩ := exists_forall_eval_ne_zero Ps hPs_ne
  refine ⟨x₀, ?_, ?_⟩
  · apply le_antisymm (evalX3_r0_degY0_le x₀ G₀)
    apply le_natDegree_of_ne_zero
    intro h0
    have hcoeff : (evalX3R0 x₀ G₀).coeff G₀.natDegree = evalXZX x₀ (G₀.coeff G₀.natDegree) := by
      simp [evalX3R0, coeff_map]
    rw [h0] at hcoeff
    exact hq_lc x₀ (hx₀ q_lc (Finset.mem_insert_self _ _)) hcoeff.symm
  · intro p hp
    have hne := hx₀ (evalJet3R0 p.1 p.2 G₀.derivative)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    rwa [eval_evalJet3_r0_eq_eval2_evalX3_r0, evalX3_r0_derivative] at hne

end Avoidance

end Papers.grand_capacity_rs
