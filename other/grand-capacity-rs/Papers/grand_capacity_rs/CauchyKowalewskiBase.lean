module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.NestedCapRank

import Mathlib.Tactic

/-!
# Cauchy-Kowalewski Exponents, Coordinate Shifts, Linear Slope, and `X^k` Congruences

Defines the truncated-simplex degree parameters `(D_S, T_P, B_P, D_Pz)` for orders `r = 1`
and `r = 0`, coordinate shift homomorphisms, linear-slope degree propagation (`LinDegBound`),
and modular congruences modulo `X^k`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 1: Computable Cauchy-Kowalewski Degree Parameters -/

/-- Denominator exponent `d_k` for order `r = 1`: `0` for `k <= 1`, `2k - 3` for `k >= 2`. -/
@[expose] def ckExp1 (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else 2 * k - 3

/-- Maximum separant exponent `D_{S,1} = max(0, 2K - 5)` for order `r = 1`. -/
@[expose] def ckDS1 (Kdim : ℕ) : ℕ :=
  2 * Kdim - 5

/-- Total `(y_0, y_1)`-degree bound `T_P = D_{S,1}(L_0 - 1) + 1` of `P_x` at order `r = 1`. -/
@[expose] def ckTP1 (Kdim L₀ : ℕ) : ℕ :=
  ckDS1 Kdim * (L₀ - 1) + 1

/-- `y_1`-degree bound `B_P = min(T_P, D_{S,1}(B_1 - 1) + K - 1)` of `P_x` at order `r = 1`. -/
@[expose] def ckBP1 (Kdim L₀ B₁ : ℕ) : ℕ :=
  min (ckTP1 Kdim L₀) (ckDS1 Kdim * (B₁ - 1) + (Kdim - 1))

/-- `z`-degree bound `d_{P,z} = D_{S,1} A + 1` of `P_x` at order `r = 1` for affine lines. -/
@[expose] def ckDPz1 (Kdim A : ℕ) : ℕ :=
  ckDS1 Kdim * A + 1

/-- Denominator exponent `d_k` for order `r = 0`: `0` for `k = 0`, `2k - 1` for `k >= 1`. -/
@[expose] def ckExp0 (k : ℕ) : ℕ :=
  if k = 0 then 0 else 2 * k - 1

/-- Maximum separant exponent `D_{S,0} = max(0, 2K - 3)` for order `r = 0`. -/
@[expose] def ckDS0 (Kdim : ℕ) : ℕ :=
  2 * Kdim - 3

/-- `y_0`-degree bound `T_{P,0} = D_{S,0}(L_0 - 1) + 1` of `P_{x,0}` at order `r = 0`. -/
@[expose] def ckTP0 (Kdim L₀ : ℕ) : ℕ :=
  ckDS0 Kdim * (L₀ - 1) + 1

/-- `z`-degree bound `d_{P,z,0} = D_{S,0} A + 1` of `P_{x,0}` at order `r = 0` for affine lines. -/
@[expose] def ckDPz0 (Kdim A : ℕ) : ℕ :=
  ckDS0 Kdim * A + 1

lemma ckExp1_le_ckDS1 {Kdim k : ℕ} (hk : k < Kdim) : ckExp1 k ≤ ckDS1 Kdim := by
  unfold ckExp1 ckDS1
  split_ifs <;> omega

lemma ckExp0_le_ckDS0 {Kdim k : ℕ} (hk : k < Kdim) : ckExp0 k ≤ ckDS0 Kdim := by
  unfold ckExp0 ckDS0
  split_ifs <;> omega

/-! ## Section 2: Coordinate Shifts, Order-0 Polynomials, and Derivative Bounds -/

noncomputable section ShiftsAndDerivs

/-- Order-0 polynomial ring `R[z][X][Y_0]`, matching coefficients of `Poly4 R`. -/
abbrev Poly3R0 (R : Type*) [Semiring R] := ((Poly1 R)[X])[X]

variable {R : Type*} [CommRing R]

/-- `z`-degree of `G_0 in R[z][X][Y_0]`. -/
@[expose] def degZR0 (G₀ : Poly3R0 R) : ℕ :=
  G₀.support.sup fun i₀ => degZZX (G₀.coeff i₀)

lemma degZ_r0_le_iff {G₀ : Poly3R0 R} {d : ℕ} :
    degZR0 G₀ ≤ d ↔ ∀ i₀ ix, ((G₀.coeff i₀).coeff ix).natDegree ≤ d := by
  simp only [degZR0, degZZX, Finset.sup_le_iff, mem_support_iff, ne_eq]
  constructor
  · intro h i₀ ix
    by_cases h0 : G₀.coeff i₀ = 0
    · simp [h0]
    · by_cases hx : (G₀.coeff i₀).coeff ix = 0
      · simp [hx]
      · exact h i₀ h0 ix hx
  · intro h i₀ _ ix _; exact h i₀ ix

/-- Evaluate `X = x_0` inside `Poly3R0 R = R[z][X][Y_0]`, landing in `Poly2 R = R[z][y_0]`. -/
@[expose] def evalX3R0 (x₀ : R) : Poly3R0 R →+* Poly2 R :=
  mapRingHom (evalXZX x₀)

/-- Ring homomorphism evaluating `G_0 in R[z][X][Y_0]` on `(z_0, f)`, landing in `R[X]`. -/
@[expose] def evalJet3R0Hom (z₀ : R) (f : R[X]) : Poly3R0 R →+* R[X] :=
  (evalRingHom f).comp (mapRingHom (mapRingHom (evalRingHom z₀)))

/-- Evaluate `G_0 in R[z][X][Y_0]` on `(z_0, f)`, landing in `R[X]`. -/
@[expose] def evalJet3R0 (z₀ : R) (f : R[X]) (G₀ : Poly3R0 R) : R[X] :=
  evalJet3R0Hom z₀ f G₀

lemma evalJet3_r0_mul (z₀ : R) (f : R[X]) (A B : Poly3R0 R) :
    evalJet3R0 z₀ f (A * B) = evalJet3R0 z₀ f A * evalJet3R0 z₀ f B :=
  map_mul _ _ _

lemma evalX3_r0_derivative (x₀ : R) (G₀ : Poly3R0 R) :
    evalX3R0 x₀ G₀.derivative = (evalX3R0 x₀ G₀).derivative := by
  simp [evalX3R0, Polynomial.derivative_map]

lemma evalX3_r0_degZ2_le (x₀ : R) (G₀ : Poly3R0 R) :
    degZ2 (evalX3R0 x₀ G₀) ≤ degZR0 G₀ := by
  rw [degZ2_le_iff]
  intro i₀
  have hc : (evalX3R0 x₀ G₀).coeff i₀ = evalXZX x₀ (G₀.coeff i₀) := by
    simp [evalX3R0, coeff_map]
  rw [hc, evalXZX, coe_evalRingHom, eval_eq_sum_range]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro ix _
  dsimp only [Function.comp_apply]
  have hC : (C x₀ : Poly1 R) ^ ix = C (x₀ ^ ix) := by rw [C_pow]
  rw [hC]
  exact le_trans natDegree_mul_le
    (by rw [natDegree_C, add_zero]; exact degZ_r0_le_iff.mp (le_refl (degZR0 G₀)) i₀ ix)

lemma evalX3_r0_degY0_le (x₀ : R) (G₀ : Poly3R0 R) :
    degY0_2 (evalX3R0 x₀ G₀) ≤ G₀.natDegree :=
  natDegree_map_le

lemma eval_evalJet3_r0_eq_eval2_evalX3_r0 (z₀ x₀ : R) (f : R[X]) (G₀ : Poly3R0 R) :
    (evalJet3R0 z₀ f G₀).eval x₀ = eval2 z₀ (f.eval x₀) (evalX3R0 x₀ G₀) := by
  let lhs : Poly3R0 R →+* R := (evalRingHom x₀).comp (evalJet3R0Hom z₀ f)
  let rhs : Poly3R0 R →+* R := (eval2Hom z₀ (f.eval x₀)).comp (evalX3R0 x₀)
  change lhs G₀ = rhs G₀
  suffices h : lhs = rhs by rw [h]
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext c; simp [lhs, rhs, evalJet3R0Hom, eval2Hom, evalX3R0, evalXZX]
      · simp [lhs, rhs, evalJet3R0Hom, eval2Hom, evalX3R0, evalXZX]
    · simp [lhs, rhs, evalJet3R0Hom, eval2Hom, evalX3R0, evalXZX]
  · simp [lhs, rhs, evalJet3R0Hom, eval2Hom, evalX3R0, evalXZX]

lemma evalJet4_C_eq_evalJet3_r0 (z₀ : R) (f : R[X]) (G₀ : Poly3R0 R) :
    evalJet4 z₀ f (C G₀) = evalJet3R0 z₀ f G₀ := by
  simp [evalJet4, evalJet4Hom, evalJet3R0, evalJet3R0Hom]

/-- Shift `X -> X + x_0` inside `(Poly1 R)[X]`. -/
@[expose] def shiftXZX (x₀ : R) : (Poly1 R)[X] →+* (Poly1 R)[X] :=
  eval₂RingHom C (Polynomial.X + C (C x₀))

/-- Shift `X -> X + x_0` inside `Poly3R0 R`. -/
@[expose] def shiftX3R0 (x₀ : R) : Poly3R0 R →+* Poly3R0 R :=
  mapRingHom (shiftXZX x₀)

/-- Shift `X -> X + x_0` inside `Poly4 R`. -/
@[expose] def shiftX4 (x₀ : R) : Poly4 R →+* Poly4 R :=
  mapRingHom (mapRingHom (shiftXZX x₀))

lemma shiftX_ZX_degZ_le (x₀ : R) (p : (Poly1 R)[X]) (d : ℕ)
    (hp : ∀ ix, (p.coeff ix).natDegree ≤ d) :
    ∀ it, ((shiftXZX x₀ p).coeff it).natDegree ≤ d := by
  intro it
  rw [shiftXZX, coe_eval₂RingHom, eval₂_eq_sum_range, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro ix _
  dsimp only [Function.comp_apply]
  rw [add_pow (Polynomial.X : (Poly1 R)[X]) (C (C x₀)) ix, Finset.mul_sum, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro r _
  dsimp only [Function.comp_apply]
  have hterm : C (p.coeff ix) * (Polynomial.X ^ r * C (C x₀) ^ (ix - r) *
      ((ix.choose r : ℕ) : (Poly1 R)[X])) =
      C (p.coeff ix * C (x₀ ^ (ix - r)) * (ix.choose r : Poly1 R)) * Polynomial.X ^ r := by
    rw [← C_pow, ← C_pow]
    have hnat : ((ix.choose r : ℕ) : (Poly1 R)[X]) = C (ix.choose r : Poly1 R) := by simp
    rw [hnat, C_mul, C_mul]; ring
  rw [hterm, coeff_C_mul_X_pow]
  split_ifs
  · refine le_trans natDegree_mul_le ?_
    rw [natDegree_natCast, add_zero]
    refine le_trans natDegree_mul_le ?_
    rw [natDegree_C, add_zero]
    exact hp ix
  · simp

lemma shiftX4_degZ4_le (x₀ : R) (G : Poly4 R) : degZ4 (shiftX4 x₀ G) ≤ degZ4 G := by
  rw [degZ4_le_iff]
  intro i₁ i₀ it
  have hc : ((shiftX4 x₀ G).coeff i₁).coeff i₀ = shiftXZX x₀ ((G.coeff i₁).coeff i₀) := by
    simp [shiftX4, coeff_map]
  rw [hc]
  exact shiftX_ZX_degZ_le x₀ _ (degZ4 G) (fun ix => degZ4_le_iff.mp le_rfl i₁ i₀ ix) it

lemma shiftX4_degTot4_le (x₀ : R) (G : Poly4 R) : degTot4 (shiftX4 x₀ G) ≤ degTot4 G := by
  rw [degTot4_le_iff]
  intro i₁ i₀ hne
  have hc : ((shiftX4 x₀ G).coeff i₁).coeff i₀ = shiftXZX x₀ ((G.coeff i₁).coeff i₀) := by
    simp [shiftX4, coeff_map]
  rw [hc] at hne
  have hne0 : (G.coeff i₁).coeff i₀ ≠ 0 := fun hz => hne (by simp [hz])
  exact degTot4_le_iff.mp le_rfl i₁ i₀ hne0

lemma shiftX4_degY1_4_le (x₀ : R) (G : Poly4 R) : degY1P4 (shiftX4 x₀ G) ≤ degY1P4 G :=
  natDegree_map_le

lemma shiftX3_r0_degZ_le (x₀ : R) (G₀ : Poly3R0 R) :
    degZR0 (shiftX3R0 x₀ G₀) ≤ degZR0 G₀ := by
  rw [degZ_r0_le_iff]
  intro i₀ it
  have hc : (shiftX3R0 x₀ G₀).coeff i₀ = shiftXZX x₀ (G₀.coeff i₀) := by
    simp [shiftX3R0, coeff_map]
  rw [hc]
  exact shiftX_ZX_degZ_le x₀ _ (degZR0 G₀) (fun ix => degZ_r0_le_iff.mp le_rfl i₀ ix) it

lemma shiftX3_r0_degY0_le (x₀ : R) (G₀ : Poly3R0 R) :
    (shiftX3R0 x₀ G₀).natDegree ≤ G₀.natDegree :=
  natDegree_map_le

lemma shiftX_ZX_coeff_zero (x₀ : R) (p : (Poly1 R)[X]) :
    (shiftXZX x₀ p).coeff 0 = evalXZX x₀ p := by
  rw [coeff_zero_eq_eval_zero]
  let lhs : (Poly1 R)[X] →+* Poly1 R := (evalRingHom 0).comp (shiftXZX x₀)
  let rhs : (Poly1 R)[X] →+* Poly1 R := evalXZX x₀
  change lhs p = rhs p
  suffices h : lhs = rhs by rw [h]
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext c; simp [lhs, rhs, shiftXZX, evalXZX]
    · simp [lhs, rhs, shiftXZX, evalXZX]
  · simp [lhs, rhs, shiftXZX, evalXZX]

lemma shiftX4_coeff_zero (x₀ : R) (G : Poly4 R) (i₁ i₀ : ℕ) :
    (((shiftX4 x₀ G).coeff i₁).coeff i₀).coeff 0 = ((evalX4 x₀ G).coeff i₁).coeff i₀ := by
  simp [shiftX4, evalX4, coeff_map, shiftX_ZX_coeff_zero]

lemma shiftX3_r0_coeff_zero (x₀ : R) (G₀ : Poly3R0 R) (i₀ : ℕ) :
    ((shiftX3R0 x₀ G₀).coeff i₀).coeff 0 = (evalX3R0 x₀ G₀).coeff i₀ := by
  simp [shiftX3R0, evalX3R0, coeff_map, shiftX_ZX_coeff_zero]

lemma evalJet4_comp_shiftX (z₀ x₀ : R) (f : R[X]) (G : Poly4 R) :
    (evalJet4 z₀ f G).comp (Polynomial.X + C x₀) =
      evalJet4 z₀ (f.comp (Polynomial.X + C x₀)) (shiftX4 x₀ G) := by
  let lhs : Poly4 R →+* R[X] := (compRingHom (Polynomial.X + C x₀)).comp (evalJet4Hom z₀ f)
  let rhs : Poly4 R →+* R[X] :=
    (evalJet4Hom z₀ (f.comp (Polynomial.X + C x₀))).comp (shiftX4 x₀)
  change lhs G = rhs G
  suffices h : lhs = rhs by rw [h]
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c; simp [lhs, rhs, evalJet4Hom, shiftX4, shiftXZX]
        · simp [lhs, rhs, evalJet4Hom, shiftX4, shiftXZX]
      · simp [lhs, rhs, evalJet4Hom, shiftX4, shiftXZX]
    · simp [lhs, rhs, evalJet4Hom, shiftX4, shiftXZX]
  · simp [lhs, rhs, evalJet4Hom, shiftX4, shiftXZX, Polynomial.derivative_comp]

lemma evalJet3_r0_comp_shiftX (z₀ x₀ : R) (f : R[X]) (G₀ : Poly3R0 R) :
    (evalJet3R0 z₀ f G₀).comp (Polynomial.X + C x₀) =
      evalJet3R0 z₀ (f.comp (Polynomial.X + C x₀)) (shiftX3R0 x₀ G₀) := by
  let lhs : Poly3R0 R →+* R[X] :=
    (compRingHom (Polynomial.X + C x₀)).comp (evalJet3R0Hom z₀ f)
  let rhs : Poly3R0 R →+* R[X] :=
    (evalJet3R0Hom z₀ (f.comp (Polynomial.X + C x₀))).comp (shiftX3R0 x₀)
  change lhs G₀ = rhs G₀
  suffices h : lhs = rhs by rw [h]
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext c; simp [lhs, rhs, evalJet3R0Hom, shiftX3R0, shiftXZX]
      · simp [lhs, rhs, evalJet3R0Hom, shiftX3R0, shiftXZX]
    · simp [lhs, rhs, evalJet3R0Hom, shiftX3R0, shiftXZX]
  · simp [lhs, rhs, evalJet3R0Hom, shiftX3R0, shiftXZX]

/-- Degree bounds for the `y_1`-derivative `U = C_0.derivative` in `Poly3 R`. -/
lemma derivative_degZ3_le (P : Poly3 R) : degZ3 P.derivative ≤ degZ3 P := by
  rw [degZ3_le_iff]
  intro i₁ i₀
  rw [coeff_derivative, ← Nat.cast_add_one, coeff_mul_natCast]
  have hnat : ((P.coeff (i₁ + 1)).coeff i₀ * (i₁ + 1 : ℕ)) =
      (P.coeff (i₁ + 1)).coeff i₀ * ((i₁ + 1 : ℕ) : Poly1 R) := rfl
  rw [hnat]
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_natCast, add_zero]
  exact degZ3_le_iff.mp le_rfl (i₁ + 1) i₀

lemma derivative_degTot3_le (P : Poly3 R) : degTot3 P.derivative ≤ degTot3 P - 1 := by
  rw [degTot3_le_iff]
  intro i₁ i₀ hne
  rw [coeff_derivative, ← Nat.cast_add_one, coeff_mul_natCast] at hne
  have hne0 : (P.coeff (i₁ + 1)).coeff i₀ ≠ 0 := fun hz => hne (by simp [hz])
  have h := degTot3_le_iff.mp (le_refl (degTot3 P)) (i₁ + 1) i₀ hne0
  omega

lemma derivative_degY1_3_le (P : Poly3 R) : degY1P3 P.derivative ≤ degY1P3 P - 1 :=
  natDegree_derivative_le P

/-- Degree bounds for the `y_0`-derivative `U_0 = C_0.derivative` in `Poly2 R`. -/
lemma derivative_degZ2_le (H : Poly2 R) : degZ2 H.derivative ≤ degZ2 H := by
  rw [degZ2_le_iff]
  intro i₀
  rw [coeff_derivative, ← Nat.cast_add_one]
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_natCast, add_zero]
  exact degZ2_le_iff.mp le_rfl (i₀ + 1)

lemma derivative_degY0_2_le (H : Poly2 R) : degY0_2 H.derivative ≤ degY0_2 H - 1 :=
  natDegree_derivative_le H

lemma degZ2_C (p : Poly1 R) : degZ2 (C p) ≤ p.natDegree := by
  rw [degZ2_le_iff]
  intro i
  by_cases h : i = 0
  · subst h; simp
  · simp [coeff_C, h]

lemma degZ2_X : degZ2 (Polynomial.X : Poly2 R) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degZ2_le_iff]
  intro i
  by_cases h : i = 1
  · subst h; simp
  · simp [coeff_X, Ne.symm h]

lemma degZ2_pow_le (H : Poly2 R) (k : ℕ) : degZ2 (H ^ k) ≤ k * degZ2 H := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul, degZ2_le_iff]
    intro i
    by_cases h : i = 0
    · subst h; simp
    · simp [coeff_one, h]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (degZ2_mul_le _ _) (Nat.add_le_add_right ih _)

lemma degZ2_sum_le {ι : Type*} (s : Finset ι) (f : ι → Poly2 R) (d : ℕ)
    (h : ∀ i ∈ s, degZ2 (f i) ≤ d) : degZ2 (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp [degZ2_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (degZ2_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma degZ3_C_C (p : Poly1 R) : degZ3 (C (C p)) ≤ p.natDegree := by
  rw [degZ3_le_iff]
  intro i₁ i₀
  by_cases h1 : i₁ = 0
  · subst h1
    by_cases h0 : i₀ = 0
    · subst h0; simp
    · simp [coeff_C, h0]
  · simp [coeff_C, h1]

lemma degTot3_C_C (p : Poly1 R) : degTot3 (C (C p)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degTot3_le_iff]
  intro i₁ i₀ hne
  by_cases h1 : i₁ = 0
  · subst h1
    by_cases h0 : i₀ = 0
    · subst h0; simp
    · simp [coeff_C, h0] at hne
  · simp [coeff_C, h1] at hne

lemma degY1_3_C (p : Poly2 R) : degY1P3 (C p) = 0 := by
  simp [degY1P3]

lemma degZ3_y0 : degZ3 (C (Polynomial.X : Poly2 R)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degZ3_le_iff]
  intro i₁ i₀
  by_cases h1 : i₁ = 0
  · subst h1
    by_cases h0 : i₀ = 1
    · subst h0; simp
    · simp [coeff_C, coeff_X, Ne.symm h0]
  · simp [coeff_C, h1]

lemma degTot3_y0 : degTot3 (C (Polynomial.X : Poly2 R)) ≤ 1 := by
  rw [degTot3_le_iff]
  intro i₁ i₀ hne
  by_cases h1 : i₁ = 0
  · subst h1
    by_cases h0 : i₀ = 1
    · subst h0; simp
    · simp [coeff_C, coeff_X, Ne.symm h0] at hne
  · simp [coeff_C, h1] at hne

lemma degZ3_y1 : degZ3 (Polynomial.X : Poly3 R) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degZ3_le_iff]
  intro i₁ i₀
  by_cases h1 : i₁ = 1
  · subst h1
    by_cases h0 : i₀ = 0
    · subst h0; simp
    · simp [coeff_X, coeff_one, h0]
  · simp [coeff_X, Ne.symm h1]

lemma degTot3_y1 : degTot3 (Polynomial.X : Poly3 R) ≤ 1 := by
  rw [degTot3_le_iff]
  intro i₁ i₀ hne
  by_cases h1 : i₁ = 1
  · subst h1
    by_cases h0 : i₀ = 0
    · subst h0; simp
    · simp [coeff_X, coeff_one, h0] at hne
  · simp [coeff_X, Ne.symm h1] at hne

lemma degY1_3_y1 : degY1P3 (Polynomial.X : Poly3 R) ≤ 1 := natDegree_X_le

end ShiftsAndDerivs

/-! ## Section 3: Abstract Linear-Slope Degree Propagation on `R[t]` -/

section LinearSlope

/-- A polynomial `P in R[t]` has `(deg, slope α, minOrder m₀, shift β, slack γ)`-growth if
every nonzero coefficient `P.coeff m` satisfies `m₀ ≤ m` and `deg (P.coeff m) + γ ≤ α * m + β`. -/
@[expose] def LinDegBound {R : Type*} [Semiring R] (deg : R → ℕ)
    (α m₀ β γ : ℕ) (P : R[X]) : Prop :=
  ∀ m, P.coeff m ≠ 0 → m₀ ≤ m ∧ deg (P.coeff m) + γ ≤ α * m + β

lemma linDegBound_one {R : Type*} [Semiring R] (deg : R → ℕ)
    (h1 : deg 1 = 0) (α : ℕ) :
    LinDegBound deg α 0 0 0 (1 : R[X]) := by
  intro m hm
  by_cases hm0 : m = 0
  · subst hm0; simp [h1]
  · simp [coeff_one, hm0] at hm

lemma linDegBound_X_pow {R : Type*} [Semiring R] (deg : R → ℕ)
    (h1 : deg 1 = 0) (α it : ℕ) :
    LinDegBound deg α it 0 (α * it) (Polynomial.X ^ it : R[X]) := by
  intro m hm
  rw [coeff_X_pow] at hm
  split_ifs at hm with h
  · subst h
    refine ⟨le_rfl, ?_⟩
    rw [coeff_X_pow_self, h1, zero_add, add_zero]
  · exact (hm rfl).elim

lemma linDegBound_mul {R : Type*} [Semiring R] (deg : R → ℕ)
    (h0 : deg 0 = 0)
    (hadd : ∀ x y, deg (x + y) ≤ max (deg x) (deg y))
    (hmul : ∀ x y, deg (x * y) ≤ deg x + deg y)
    {α m₁ β₁ γ₁ m₂ β₂ γ₂ : ℕ} {P Q : R[X]}
    (hP : LinDegBound deg α m₁ β₁ γ₁ P) (hQ : LinDegBound deg α m₂ β₂ γ₂ Q) :
    LinDegBound deg α (m₁ + m₂) (β₁ + β₂) (γ₁ + γ₂) (P * Q) := by
  have hsum_le : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → R) (B : ℕ),
      (∀ i ∈ s, deg (f i) ≤ B) → deg (∑ i ∈ s, f i) ≤ B := by
    intro s f B hf
    induction s using Finset.induction with
    | empty => simp [h0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (hadd _ _)
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  intro m hm
  rw [coeff_mul] at hm
  obtain ⟨p₀, hp₀_mem, hp₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hm₁ := (hP p₀.1 (left_ne_zero_of_mul hp₀_ne)).1
  have hm₂ := (hQ p₀.2 (right_ne_zero_of_mul hp₀_ne)).1
  rw [Finset.mem_antidiagonal] at hp₀_mem
  have hm_ge : m₁ + m₂ ≤ m := by omega
  refine ⟨hm_ge, ?_⟩
  rw [coeff_mul]
  have hB : ∀ p ∈ Finset.antidiagonal m,
      deg (P.coeff p.1 * Q.coeff p.2) ≤ α * m + (β₁ + β₂) - (γ₁ + γ₂) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : P.coeff p.1 = 0
    · simp [h1, h0]
    · by_cases h2 : Q.coeff p.2 = 0
      · simp [h2, h0]
      · have hb1 := (hP p.1 h1).2
        have hb2 := (hQ p.2 h2).2
        have hmul_p := hmul (P.coeff p.1) (Q.coeff p.2)
        have hlin : α * p.1 + α * p.2 = α * m := by rw [← Nat.mul_add, hp]
        omega
  have htop := hsum_le (Finset.antidiagonal m) (fun p => P.coeff p.1 * Q.coeff p.2)
    (α * m + (β₁ + β₂) - (γ₁ + γ₂)) hB
  have hle_rhs : γ₁ + γ₂ ≤ α * m + (β₁ + β₂) := by
    have hb1 := (hP p₀.1 (left_ne_zero_of_mul hp₀_ne)).2
    have hb2 := (hQ p₀.2 (right_ne_zero_of_mul hp₀_ne)).2
    have hlin : α * p₀.1 + α * p₀.2 = α * m := by rw [← Nat.mul_add, hp₀_mem]
    omega
  omega

lemma linDegBound_pow {R : Type*} [Semiring R] (deg : R → ℕ)
    (h0 : deg 0 = 0) (h1 : deg 1 = 0)
    (hadd : ∀ x y, deg (x + y) ≤ max (deg x) (deg y))
    (hmul : ∀ x y, deg (x * y) ≤ deg x + deg y)
    {α m₀ β γ : ℕ} {P : R[X]} (hP : LinDegBound deg α m₀ β γ P) (r : ℕ) :
    LinDegBound deg α (r * m₀) (r * β) (r * γ) (P ^ r) := by
  induction r with
  | zero => simpa using linDegBound_one deg h1 α
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact linDegBound_mul deg h0 hadd hmul ih hP

lemma linDegBound_triple {R : Type*} [Semiring R] (deg : R → ℕ)
    (h0 : deg 0 = 0) (h1 : deg 1 = 0)
    (hadd : ∀ x y, deg (x + y) ≤ max (deg x) (deg y))
    (hmul : ∀ x y, deg (x * y) ≤ deg x + deg y)
    {α β₀ γ₀ β₁ γ₁ : ℕ} {A₀ A₁ : R[X]}
    (hA0 : LinDegBound deg α 1 β₀ γ₀ A₀) (hA1 : LinDegBound deg α 1 β₁ γ₁ A₁)
    (it r₀ r₁ m : ℕ) (hne : (Polynomial.X ^ it * A₀ ^ r₀ * A₁ ^ r₁).coeff m ≠ 0) :
    it + r₀ + r₁ ≤ m ∧
    deg ((Polynomial.X ^ it * A₀ ^ r₀ * A₁ ^ r₁).coeff m) +
      (α * it + r₀ * γ₀ + r₁ * γ₁) ≤ α * m + (r₀ * β₀ + r₁ * β₁) := by
  have hP := linDegBound_mul deg h0 hadd hmul
    (linDegBound_mul deg h0 hadd hmul
      (linDegBound_X_pow deg h1 α it)
      (linDegBound_pow deg h0 h1 hadd hmul hA0 r₀))
    (linDegBound_pow deg h0 h1 hadd hmul hA1 r₁)
  obtain ⟨h1, h2⟩ := hP m hne
  exact ⟨by omega, by omega⟩

end LinearSlope

/-! ## Section 4: Congruence Modulo `X^k` Helpers for Taylor Extraction -/

section ModXk

variable {R : Type*} [CommRing R]

lemma dvd_X_pow_sub_of_coeff_eq {k : ℕ} {p q : R[X]}
    (h : ∀ m < k, p.coeff m = q.coeff m) :
    (Polynomial.X : R[X]) ^ k ∣ p - q := by
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [coeff_sub, h m hm, sub_self]

lemma coeff_eq_of_X_pow_dvd_sub {k m : ℕ} {p q : R[X]}
    (hdvd : (Polynomial.X : R[X]) ^ k ∣ p - q) (hm : m < k) :
    p.coeff m = q.coeff m := by
  have hz := (Polynomial.X_pow_dvd_iff.mp hdvd) m hm
  rw [coeff_sub] at hz
  exact sub_eq_zero.mp hz

lemma X_pow_dvd_mul_sub_mul {k : ℕ} {p₁ q₁ p₂ q₂ : R[X]}
    (h₁ : (Polynomial.X : R[X]) ^ k ∣ p₁ - q₁)
    (h₂ : (Polynomial.X : R[X]) ^ k ∣ p₂ - q₂) :
    (Polynomial.X : R[X]) ^ k ∣ p₁ * p₂ - q₁ * q₂ := by
  have hid : p₁ * p₂ - q₁ * q₂ = (p₁ - q₁) * p₂ + q₁ * (p₂ - q₂) := by ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_left h₁ p₂) (dvd_mul_of_dvd_right h₂ q₁)

lemma X_pow_dvd_pow_sub_pow {k : ℕ} {p q : R[X]}
    (h : (Polynomial.X : R[X]) ^ k ∣ p - q) (n : ℕ) :
    (Polynomial.X : R[X]) ^ k ∣ p ^ n - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact X_pow_dvd_mul_sub_mul ih h

lemma comp_C_mul_X_coeff (p : R[X]) (c : R) (m : ℕ) :
    (p.comp (C c * Polynomial.X)).coeff m = p.coeff m * c ^ m := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  rw [Polynomial.sum_comp, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
      ((C (p.coeff i) * Polynomial.X ^ i).comp (C c * Polynomial.X)).coeff m =
        if m = i then p.coeff i * c ^ i else 0 := by
    intro i _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hm)
  · rw [Finset.sum_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · intro i hi
      have hi' : i < p.natDegree + 1 := Finset.mem_range.mp hi
      have hne : m ≠ i := by omega
      simp [hne]

end ModXk

end Papers.grand_capacity_rs
