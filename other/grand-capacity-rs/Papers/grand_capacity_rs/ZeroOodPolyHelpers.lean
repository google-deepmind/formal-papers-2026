module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.ScalarListR1

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# Unified Pair-CA Formulas (`r0Bound`, `verRPStar`) and Derivative-Drop Conservation

Defines the order-0 bound `r0Bound`, the unified regular pair count `verRPStar`, and
proves Lemma 4.4 factor-splitting and derivative-drop conservation under
`(2 * B_1 - 1) * L_0 < K < char(F_q)`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 1: Computable Order-1 Correlated Agreement Bounds and Arithmetic Helpers -/

lemma mul_cdiv_ge (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ b * cdiv a b := by
  unfold cdiv
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

lemma le_cdiv_add_of_mul_le {x a₁ a₂ a₃ d : ℕ} (hd : 0 < d)
    (h : x * (d * d) ≤ a₁ + d * a₂ + d * a₃) :
    x ≤ cdiv a₁ (d * d) + cdiv a₂ d + cdiv a₃ d := by
  have hd2 : 0 < d * d := Nat.mul_pos hd hd
  have h1 : a₁ ≤ (d * d) * cdiv a₁ (d * d) := mul_cdiv_ge a₁ hd2
  have h2 : d * a₂ ≤ (d * d) * cdiv a₂ d := by
    calc d * a₂ ≤ d * (d * cdiv a₂ d) := Nat.mul_le_mul_left d (mul_cdiv_ge a₂ hd)
      _ = (d * d) * cdiv a₂ d := by ring
  have h3 : d * a₃ ≤ (d * d) * cdiv a₃ d := by
    calc d * a₃ ≤ d * (d * cdiv a₃ d) := Nat.mul_le_mul_left d (mul_cdiv_ge a₃ hd)
      _ = (d * d) * cdiv a₃ d := by ring
  have htot : x * (d * d) ≤ (cdiv a₁ (d * d) + cdiv a₂ d + cdiv a₃ d) * (d * d) := by
    have hmul : (cdiv a₁ (d * d) + cdiv a₂ d + cdiv a₃ d) * (d * d) =
        (d * d) * cdiv a₁ (d * d) + (d * d) * cdiv a₂ d + (d * d) * cdiv a₃ d := by ring
    omega
  exact Nat.le_of_mul_le_mul_right htot hd2

lemma list_sum_mul_le_mul_sum {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x * g x).sum ≤ (l.map f).sum * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hexp : (f a + (t.map f).sum) * (g a + (t.map g).sum) =
        f a * g a + (t.map f).sum * (t.map g).sum +
          f a * (t.map g).sum + (t.map f).sum * g a := by ring
    omega

/-- Elementary order-0 affine-line pair bound `P^(0)(A, L_0)`. -/
@[expose] def r0Bound (n K T A L₀ : ℕ) : ℕ :=
  let e := n - T
  let h := T - K
  let D_S0 := ckDS0 K
  if L₀ = 0 then 2 * A
  else
    2 * A + (e + 1) * L₀ + (2 * L₀ - 1) * A +
      cdiv (n * (A * (D_S0 * (L₀ - 1) + 1) + L₀ * (D_S0 * A + 1))) (h + 1)

lemma r0_bound_mono {n₁ n₂ K T A₁ A₂ L₁ L₂ : ℕ}
    (hn : n₁ ≤ n₂) (hA : A₁ ≤ A₂) (hL : L₁ ≤ L₂) :
    r0Bound n₁ K T A₁ L₁ ≤ r0Bound n₂ K T A₂ L₂ := by
  unfold r0Bound
  dsimp only
  split_ifs with h1 h2 h2
  · omega
  · omega
  · omega
  · have he : n₁ - T ≤ n₂ - T := Nat.sub_le_sub_right hn T
    have hterm1 : (n₁ - T + 1) * L₁ ≤ (n₂ - T + 1) * L₂ :=
      Nat.mul_le_mul (by omega) hL
    have hterm2 : (2 * L₁ - 1) * A₁ ≤ (2 * L₂ - 1) * A₂ :=
      Nat.mul_le_mul (by omega) hA
    have hnum1 : A₁ * (ckDS0 K * (L₁ - 1) + 1) ≤ A₂ * (ckDS0 K * (L₂ - 1) + 1) :=
      Nat.mul_le_mul hA (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
    have hnum2 : L₁ * (ckDS0 K * A₁ + 1) ≤ L₂ * (ckDS0 K * A₂ + 1) :=
      Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.mul_le_mul_left _ hA) 1)
    have hnum : n₁ * (A₁ * (ckDS0 K * (L₁ - 1) + 1) + L₁ * (ckDS0 K * A₁ + 1)) ≤
        n₂ * (A₂ * (ckDS0 K * (L₂ - 1) + 1) + L₂ * (ckDS0 K * A₂ + 1)) :=
      Nat.mul_le_mul hn (Nat.add_le_add hnum1 hnum2)
    have hc := cdiv_mono_left (b := T - K + 1) hnum
    omega

/-- Parametric `z`-degree `d_{P,z} = D_{S,1} * A_* + 1` under bilateral triangular `A_*`. -/
@[expose] def verRDPzStar (n K T m B₁ : ℕ) : ℕ :=
  ckDS1 K * gu1ParamAStar n K T m B₁ + 1

/-- Lemma 4.1 `z`-resultant degree `r_z = A_* * B_P + B_1 * d_{P,z}`. -/
@[expose] def verRRzStar (n K T m B₁ : ℕ) : ℕ :=
  let A := gu1ParamAStar n K T m B₁
  let L₀ := gu1L0 K T m B₁
  let BP := ckBP1 K L₀ B₁
  let dPz := ckDS1 K * A + 1
  A * BP + B₁ * dPz

/-- Unified order-1 zero-extra-sample affine-line correlated agreement bound `P_*`
(bilateral triangular `A_*`, unified regular branch count without leading-coefficient peeling). -/
@[expose] def verRPStar (n K T m B₁ : ℕ) : ℕ :=
  let A := gu1ParamAStar n K T m B₁
  let L₀ := gu1L0 K T m B₁
  let e := n - T
  let d := T - K + 1
  let rz := verRRzStar n K T m B₁
  let ry := verRRy K T m B₁
  let mult := 2 * B₁ - 1
  r0Bound n K T A L₀ + r0Bound n K T (mult * A) (mult * L₀) +
    cdiv ((n - K + 1) * ((rz + (e + 1) * B₁ * ry) * d + 2 * n * rz * ry)) (d * d)

/-! ## Section 2: UFD Helpers, Multiplicative Gradings, and Lemma 4.4 Tree Conservation -/

section PolyHelpers

variable {K : Type*} [Field K]

theorem ufd_exists_irred_factors_poly2 (H : Poly2 K) (hH : H ≠ 0) :
    ∃ (u : Poly2 K) (fs : List (Poly2 K)),
      IsUnit u ∧ (∀ g ∈ fs, Irreducible g) ∧ H = u * fs.prod :=
  ufd_exists_irred_factors H hH

theorem ufd_exists_irred_factors_poly3_r0 (G₀ : Poly3R0 K) (hG₀ : G₀ ≠ 0) :
    ∃ (u : Poly3R0 K) (fs : List (Poly3R0 K)),
      IsUnit u ∧ (∀ g ∈ fs, Irreducible g) ∧ G₀ = u * fs.prod := by
  let _ : CommRing (Poly1 K) := inferInstance
  let _ : IsDomain (Poly1 K) := inferInstance
  let _ : UniqueFactorizationMonoid (Poly1 K) := inferInstance
  let _ : CommRing (Poly1 K)[X] := inferInstance
  let _ : IsDomain (Poly1 K)[X] := inferInstance
  let _ : UniqueFactorizationMonoid (Poly1 K)[X] := inferInstance
  let _ : CommRing ((Poly1 K)[X])[X] := inferInstance
  let _ : IsDomain ((Poly1 K)[X])[X] := inferInstance
  let _ : UniqueFactorizationMonoid ((Poly1 K)[X])[X] := inferInstance
  exact ufd_exists_irred_factors (R := ((Poly1 K)[X])[X]) G₀ hG₀

theorem ufd_exists_irred_factors_poly3 (C₀ : Poly3 K) (hC₀ : C₀ ≠ 0) :
    ∃ (u : Poly3 K) (fs : List (Poly3 K)),
      IsUnit u ∧ (∀ g ∈ fs, Irreducible g) ∧ C₀ = u * fs.prod := by
  let _ : CommRing (Poly1 K) := inferInstance
  let _ : IsDomain (Poly1 K) := inferInstance
  let _ : UniqueFactorizationMonoid (Poly1 K) := inferInstance
  let _ : CommRing (Poly2 K) := inferInstance
  let _ : IsDomain (Poly2 K) := inferInstance
  let _ : UniqueFactorizationMonoid (Poly2 K) := inferInstance
  let _ : CommRing (Poly3 K) := inferInstance
  let _ : IsDomain (Poly3 K) := inferInstance
  let _ : UniqueFactorizationMonoid (Poly3 K) := inferInstance
  exact ufd_exists_irred_factors (R := Poly3 K) C₀ hC₀

lemma degZ2_one : degZ2 (1 : Poly2 K) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using degZ2_C (1 : Poly1 K))

lemma degZ4_one : degZ4 (1 : Poly4 K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degZ4_le_iff]
  intro i₁ i₀ ix
  by_cases h1 : i₁ = 0
  · subst h1
    simp only [Polynomial.coeff_one, ite_true]
    by_cases h0 : i₀ = 0
    · subst h0
      simp only [Polynomial.coeff_one, ite_true]
      by_cases hx : ix = 0
      · subst hx; simp
      · simp [hx]
    · simp [h0]
  · simp [Polynomial.coeff_one, h1]

lemma degZ_r0_one : degZR0 (1 : Poly3R0 K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degZ_r0_le_iff]
  intro i₀ ix
  by_cases h0 : i₀ = 0
  · subst h0
    simp only [Polynomial.coeff_one, ite_true]
    by_cases hx : ix = 0
    · subst hx; simp
    · simp [hx]
  · simp [Polynomial.coeff_one, h0]

lemma degZ3_one : degZ3 (1 : Poly3 K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degZ3_le_iff]
  intro i₁ i₀
  by_cases h1 : i₁ = 0
  · subst h1
    simp only [Polynomial.coeff_one, ite_true]
    by_cases h0 : i₀ = 0
    · subst h0; simp
    · simp [h0]
  · simp [Polynomial.coeff_one, h1]

lemma degTot3_one : degTot3 (1 : Poly3 K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degTot3_le_iff]
  intro i₁ i₀ hne
  by_cases h1 : i₁ = 0
  · subst h1
    simp only [Polynomial.coeff_one, ite_true] at hne
    by_cases h0 : i₀ = 0
    · omega
    · simp [h0] at hne
  · simp [Polynomial.coeff_one, h1] at hne

lemma degZ_r0_mul_eq {A B : Poly3R0 K} (hA : A ≠ 0) (hB : B ≠ 0) :
    degZR0 (A * B) = degZR0 A + degZR0 B := by
  have hdeg : ∀ P : Poly3R0 K, degZ4 (Polynomial.C P) = degZR0 P := by
    intro P
    apply le_antisymm
    · rw [degZ4_le_iff]
      intro i₁ i₀ ix
      by_cases h1 : i₁ = 0
      · subst h1; simpa using degZ_r0_le_iff.mp le_rfl i₀ ix
      · simp [Polynomial.coeff_C, h1]
    · rw [degZ_r0_le_iff]
      intro i₀ ix
      have h := degZ4_le_iff.mp (le_refl (degZ4 (Polynomial.C P))) 0 i₀ ix
      simpa using h
  have hCA : (Polynomial.C A : Poly4 K) ≠ 0 := by simpa using hA
  have hCB : (Polynomial.C B : Poly4 K) ≠ 0 := by simpa using hB
  rw [← hdeg (A * B), map_mul, degZ4_mul_eq hCA hCB, hdeg A, hdeg B]

/-- Embed `Poly3 K` into `Poly4 K` as `X`-constant polynomials. -/
@[expose] noncomputable def liftPoly3ToPoly4 : Poly3 K →+* Poly4 K :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C : Poly1 K →+* (Poly1 K)[X]))

lemma liftPoly3ToPoly4_injective : Function.Injective (liftPoly3ToPoly4 (K := K)) := by
  apply Polynomial.map_injective
  apply Polynomial.map_injective
  exact Polynomial.C_injective

lemma liftPoly3ToPoly4_degZ4 (P : Poly3 K) : degZ4 (liftPoly3ToPoly4 P) = degZ3 P := by
  apply le_antisymm
  · rw [degZ4_le_iff]
    intro i₁ i₀ ix
    have hcoeff : ((liftPoly3ToPoly4 P).coeff i₁).coeff i₀ =
      Polynomial.C ((P.coeff i₁).coeff i₀) := by
      simp [liftPoly3ToPoly4, Polynomial.coeff_map]
    rw [hcoeff, Polynomial.coeff_C]
    split_ifs
    · exact degZ3_le_iff.mp le_rfl i₁ i₀
    · simp
  · rw [degZ3_le_iff]
    intro i₁ i₀
    have h := degZ4_le_iff.mp (le_refl (degZ4 (liftPoly3ToPoly4 P))) i₁ i₀ 0
    have hcoeff : (((liftPoly3ToPoly4 P).coeff i₁).coeff i₀).coeff 0 = (P.coeff i₁).coeff i₀ := by
      simp [liftPoly3ToPoly4, Polynomial.coeff_map]
    rwa [hcoeff] at h

lemma liftPoly3ToPoly4_degTot4 (P : Poly3 K) : degTot4 (liftPoly3ToPoly4 P) = degTot3 P := by
  apply le_antisymm
  · rw [degTot4_le_iff]
    intro i₁ i₀ hne
    have hcoeff : ((liftPoly3ToPoly4 P).coeff i₁).coeff i₀ =
      Polynomial.C ((P.coeff i₁).coeff i₀) := by
      simp [liftPoly3ToPoly4, Polynomial.coeff_map]
    rw [hcoeff] at hne
    have hne' : (P.coeff i₁).coeff i₀ ≠ 0 := fun h0 => hne (by simp [h0])
    exact degTot3_le_iff.mp le_rfl i₁ i₀ hne'
  · rw [degTot3_le_iff]
    intro i₁ i₀ hne
    have hne' : ((liftPoly3ToPoly4 P).coeff i₁).coeff i₀ ≠ 0 := by
      have hcoeff : ((liftPoly3ToPoly4 P).coeff i₁).coeff i₀ =
        Polynomial.C ((P.coeff i₁).coeff i₀) := by
        simp [liftPoly3ToPoly4, Polynomial.coeff_map]
      rw [hcoeff]
      exact fun h0 => hne (Polynomial.C_injective (by simpa using h0))
    exact degTot4_le_iff.mp le_rfl i₁ i₀ hne'

lemma liftPoly3ToPoly4_degY1_4 (P : Poly3 K) : degY1P4 (liftPoly3ToPoly4 P) = degY1P3 P := by
  unfold degY1P4 degY1P3 liftPoly3ToPoly4
  exact Polynomial.natDegree_map_eq_of_injective
    (Polynomial.map_injective _ Polynomial.C_injective) P

lemma degZ3_mul_eq {A B : Poly3 K} (hA : A ≠ 0) (hB : B ≠ 0) :
    degZ3 (A * B) = degZ3 A + degZ3 B := by
  have hA4 : liftPoly3ToPoly4 A ≠ 0 :=
    fun h0 => hA (liftPoly3ToPoly4_injective (by rw [h0, map_zero]))
  have hB4 : liftPoly3ToPoly4 B ≠ 0 :=
    fun h0 => hB (liftPoly3ToPoly4_injective (by rw [h0, map_zero]))
  rw [← liftPoly3ToPoly4_degZ4 (A * B), map_mul, degZ4_mul_eq hA4 hB4,
    liftPoly3ToPoly4_degZ4, liftPoly3ToPoly4_degZ4]

lemma degTot3_mul_eq {A B : Poly3 K} (hA : A ≠ 0) (hB : B ≠ 0) :
    degTot3 (A * B) = degTot3 A + degTot3 B := by
  have hA4 : liftPoly3ToPoly4 A ≠ 0 :=
    fun h0 => hA (liftPoly3ToPoly4_injective (by rw [h0, map_zero]))
  have hB4 : liftPoly3ToPoly4 B ≠ 0 :=
    fun h0 => hB (liftPoly3ToPoly4_injective (by rw [h0, map_zero]))
  rw [← liftPoly3ToPoly4_degTot4 (A * B), map_mul, degTot4_mul_eq hA4 hB4,
    liftPoly3ToPoly4_degTot4, liftPoly3ToPoly4_degTot4]

lemma degY1_3_mul_eq {A B : Poly3 K} (hA : A ≠ 0) (hB : B ≠ 0) :
    degY1P3 (A * B) = degY1P3 A + degY1P3 B :=
  Polynomial.natDegree_mul hA hB

lemma degZ2_list_prod_le (u : Poly2 K) (hu : u ≠ 0) (fs : List (Poly2 K))
    (hfs : ∀ g ∈ fs, g ≠ 0) : (fs.map degZ2).sum ≤ degZ2 (u * fs.prod) := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [degZ2_mul_eq hu hprod_ne]
  suffices h : (fs.map degZ2).sum = degZ2 fs.prod by omega
  clear hprod_ne
  induction fs with
  | nil => simp [degZ2_one]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degZ2_mul_eq ha ht_ne, ih ht]

lemma degZ_r0_list_prod_le (u : Poly3R0 K) (hu : u ≠ 0) (fs : List (Poly3R0 K))
    (hfs : ∀ g ∈ fs, g ≠ 0) : (fs.map degZR0).sum ≤ degZR0 (u * fs.prod) := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [degZ_r0_mul_eq hu hprod_ne]
  suffices h : (fs.map degZR0).sum = degZR0 fs.prod by omega
  clear hprod_ne
  induction fs with
  | nil => simp [degZ_r0_one]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degZ_r0_mul_eq ha ht_ne, ih ht]

lemma degZ3_list_prod_le (u : Poly3 K) (hu : u ≠ 0) (fs : List (Poly3 K))
    (hfs : ∀ g ∈ fs, g ≠ 0) : (fs.map degZ3).sum ≤ degZ3 (u * fs.prod) := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [degZ3_mul_eq hu hprod_ne]
  suffices h : (fs.map degZ3).sum = degZ3 fs.prod by omega
  clear hprod_ne
  induction fs with
  | nil => simp [degZ3_one]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degZ3_mul_eq ha ht_ne, ih ht]

lemma degTot3_list_prod_le (u : Poly3 K) (hu : u ≠ 0) (fs : List (Poly3 K))
    (hfs : ∀ g ∈ fs, g ≠ 0) : (fs.map degTot3).sum ≤ degTot3 (u * fs.prod) := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [degTot3_mul_eq hu hprod_ne]
  suffices h : (fs.map degTot3).sum = degTot3 fs.prod by omega
  clear hprod_ne
  induction fs with
  | nil => simp [degTot3_one]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degTot3_mul_eq ha ht_ne, ih ht]

lemma degY1_3_list_prod_le (u : Poly3 K) (hu : u ≠ 0) (fs : List (Poly3 K))
    (hfs : ∀ g ∈ fs, g ≠ 0) : (fs.map degY1P3).sum ≤ degY1P3 (u * fs.prod) := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [degY1_3_mul_eq hu hprod_ne]
  suffices h : (fs.map degY1P3).sum = degY1P3 fs.prod by omega
  clear hprod_ne
  induction fs with
  | nil => simp [degY1P3]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degY1_3_mul_eq ha ht_ne, ih ht]

lemma degZ4_list_prod_le (u : Poly4 K) (hu : u ≠ 0) (fs : List (Poly4 K))
    (hfs : ∀ g ∈ fs, g ≠ 0) : (fs.map degZ4).sum ≤ degZ4 (u * fs.prod) := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [degZ4_mul_eq hu hprod_ne]
  suffices h : (fs.map degZ4).sum = degZ4 fs.prod by omega
  clear hprod_ne
  induction fs with
  | nil => simp [degZ4_one]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degZ4_mul_eq ha ht_ne, ih ht]

/-- Helper: `degZR0 (fs.prod) = (fs.map degZR0).sum` for nonzero factors. -/
lemma degZ_r0_list_prod_eq (fs : List (Poly3R0 K)) (hfs : ∀ g ∈ fs, g ≠ 0) :
    degZR0 fs.prod = (fs.map degZR0).sum := by
  induction fs with
  | nil => simp [degZ_r0_one]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degZ_r0_mul_eq ha ht_ne, ih ht]

lemma natDegree_list_prod_eq {R : Type*} [CommRing R] [IsDomain R] (fs : List R[X])
    (hfs : ∀ g ∈ fs, g ≠ 0) : fs.prod.natDegree = (fs.map Polynomial.natDegree).sum := by
  induction fs with
  | nil => simp
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [Polynomial.natDegree_mul ha ht_ne, ih ht]

/-- Pure `(z, X)` zero bound: any nonzero `R : (Poly1 K)[X]` vanishes identically in `X` at
at most `degZZX R` specializations `z_0 in K`. -/
lemma card_vanish_ZX_le (R : (Poly1 K)[X]) (hR : R ≠ 0) (Z : Finset K)
    (hvan : ∀ z₀ ∈ Z, R.map (Polynomial.evalRingHom z₀) = 0) :
    Z.card ≤ degZZX R := by
  classical
  obtain ⟨ix, hix⟩ := Polynomial.support_nonempty.mpr hR
  have hc_ne : R.coeff ix ≠ 0 := mem_support_iff.mp hix
  have hsub : Z ⊆ (R.coeff ix).roots.toFinset := by
    intro z₀ hz₀
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hc_ne, Polynomial.IsRoot.def]
    have h0 := congrArg (fun p : K[X] => p.coeff ix) (hvan z₀ hz₀)
    simpa [Polynomial.coeff_map] using h0
  calc Z.card
      ≤ (R.coeff ix).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (R.coeff ix).roots.card := Multiset.toFinset_card_le _
    _ ≤ (R.coeff ix).natDegree := Polynomial.card_roots' _
    _ ≤ degZZX R := Finset.le_sup (f := fun ix => (R.coeff ix).natDegree) hix

/-- Vertical `Poly2 K` zero bound: if `H != 0` and `H.natDegree = 0`, at most `degZ2 H`
values `z_0` satisfy `eval2 z_0 y_0 H = 0` for any `y_0`. -/
lemma card_vanish_Poly2_vert_le (H : Poly2 K) (hH : H ≠ 0) (hd0 : H.natDegree = 0)
    (S : Finset (K × K[X])) (hinj : Set.InjOn Prod.fst (S : Set (K × K[X]))) (x₀ : K)
    (hvan : ∀ p ∈ S, eval2 p.1 (p.2.eval x₀) H = 0) :
    S.card ≤ degZ2 H := by
  classical
  have hHC : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc_ne : H.coeff 0 ≠ 0 := fun h0 => hH (by rw [hHC, h0, map_zero])
  have hsub : S.image Prod.fst ⊆ (H.coeff 0).roots.toFinset := by
    intro z₀ hz₀
    rcases Finset.mem_image.mp hz₀ with ⟨p, hp, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hc_ne, Polynomial.IsRoot.def]
    have hv := hvan p hp
    rw [hHC] at hv
    simpa [eval2] using hv
  calc S.card
      = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (H.coeff 0).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (H.coeff 0).roots.card := Multiset.toFinset_card_le _
    _ ≤ (H.coeff 0).natDegree := Polynomial.card_roots' _
    _ ≤ degZ2 H := degZ2_le_iff.mp le_rfl 0

/-- Derivative degree bounds on `Poly4 K` (used in Lemma 4.4). -/
lemma derivative_degZ4_le (G : Poly4 K) : degZ4 G.derivative ≤ degZ4 G := by
  rw [degZ4_le_iff]
  intro i₁ i₀ ix
  have h1 : ((G.derivative.coeff i₁).coeff i₀).coeff ix =
      (((G.coeff (i₁ + 1)).coeff i₀).coeff ix) * ((i₁ + 1 : ℕ) : Poly1 K) := by
    rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
    have hC1 : ((i₁ + 1 : ℕ) : (Poly1 K)[X][X]) =
        Polynomial.C (Polynomial.C ((i₁ + 1 : ℕ) : Poly1 K)) := by simp
    rw [hC1, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
  rw [h1]
  refine le_trans Polynomial.natDegree_mul_le ?_
  simp only [Polynomial.natDegree_natCast, add_zero]
  exact degZ4_le_iff.mp le_rfl (i₁ + 1) i₀ ix

lemma derivative_degTot4_le (G : Poly4 K) : degTot4 G.derivative ≤ degTot4 G - 1 := by
  rw [degTot4_le_iff]
  intro i₁ i₀ hne
  have hne' : (G.coeff (i₁ + 1)).coeff i₀ ≠ 0 := by
    intro h0
    apply hne
    rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
    have hC1 : ((i₁ + 1 : ℕ) : (Poly1 K)[X][X]) =
        Polynomial.C ((i₁ + 1 : ℕ) : (Poly1 K)[X]) := by simp
    rw [hC1, Polynomial.coeff_mul_C, h0, zero_mul]
  have h := degTot4_le_iff.mp (le_refl (degTot4 G)) (i₁ + 1) i₀ hne'
  omega

/-- **Lemma 4.4 (`B_1`-step Derivative-Drop Tree Conservation Law on `Poly4 K`):**
Starting from any nonzero `Q : Poly4 K` with `degZ4 Q <= A`, `degTot4 Q <= L_0`,
`degY1P4 Q <= B_1` and `CharGt K (B_1 + 1)`, recursively factoring into irreducibles,
collecting order-0 leaves (`degY1P4 = 0`), and differentiating order-1 factors (`degY1P4 >= 1`)
by `Y_1` yields at most `B_1` active levels `levels : Fin B_1 -> List (Poly4 K)` and a finite
list `leaves : List (Poly4 K)` of order-0 (`degY1P4 = 0`) irreducible factors such that:
1. Every `(z_0, f)` vanishing on `Q` either vanishes on some order-0 leaf `g in leaves`
   or is a regular root (`g = 0` and `g.derivative != 0`) of some irreducible `g` at some
   level `j : Fin B_1`.
2. At every level `j`, `(levels j).map degZ4 |>.sum <= A`,
   `(levels j).map degTot4 |>.sum <= L_0 - j`, `(levels j).map degY1P4 |>.sum <= B_1 - j`.
3. Across all leaves combined, `leaves.map degZ4 |>.sum <= A` and
   `leaves.map degTot4 |>.sum <= L_0`. -/
theorem derivative_drop_tree_conservation (Q : Poly4 K) (hQ : Q ≠ 0) {A L₀ B₁ : ℕ}
    (hQz : degZ4 Q ≤ A) (hQtot : degTot4 Q ≤ L₀) (hQy1 : degY1P4 Q ≤ B₁)
    (hchar : CharGt K (B₁ + 1)) :
    ∃ (levels : Fin B₁ → List (Poly4 K)) (leaves : List (Poly4 K)),
      (∀ g ∈ leaves, Irreducible (g : ((Poly1 K)[X][X])[X]) ∧ degY1P4 g = 0) ∧
      (∀ j : Fin B₁, ∀ g ∈ levels j, Irreducible (g : ((Poly1 K)[X][X])[X]) ∧ 1 ≤ degY1P4 g) ∧
      (∀ j : Fin B₁,
        ((levels j).map degZ4).sum ≤ A ∧
        ((levels j).map degTot4).sum ≤ L₀ - j.1 ∧
        ((levels j).map degY1P4).sum ≤ B₁ - j.1) ∧
      ((leaves.map degZ4).sum ≤ A ∧ (leaves.map degTot4).sum ≤ L₀) ∧
      (∀ (z₀ : K) (f : K[X]), evalJet4 z₀ f Q = 0 →
        (∃ g ∈ leaves, evalJet4 z₀ f g = 0) ∨
        (∃ (j : Fin B₁) (g : Poly4 K), g ∈ levels j ∧
          evalJet4 z₀ f g = 0 ∧ evalJet4 z₀ f g.derivative ≠ 0)) := by
  -- Induction on `B₁` on a frontier `active : List (Poly4 K)` of nonzero polynomials.
  have hgen : ∀ (B : ℕ) (active : List (Poly4 K)) (A' L' : ℕ),
      (∀ g ∈ active, g ≠ 0) →
      (active.map degZ4).sum ≤ A' →
      (active.map degTot4).sum ≤ L' →
      (active.map degY1P4).sum ≤ B →
      CharGt K (B + 1) →
      ∃ (levels : Fin B → List (Poly4 K)) (leaves : List (Poly4 K)),
        (∀ g ∈ leaves, Irreducible (g : ((Poly1 K)[X][X])[X]) ∧ degY1P4 g = 0) ∧
        (∀ j : Fin B, ∀ g ∈ levels j, Irreducible (g : ((Poly1 K)[X][X])[X]) ∧ 1 ≤ degY1P4 g) ∧
        (∀ j : Fin B,
          ((levels j).map degZ4).sum ≤ A' ∧
          ((levels j).map degTot4).sum ≤ L' - j.1 ∧
          ((levels j).map degY1P4).sum ≤ B - j.1) ∧
        ((leaves.map degZ4).sum ≤ A' ∧ (leaves.map degTot4).sum ≤ L') ∧
        (∀ (z₀ : K) (f : K[X]), (∃ g ∈ active, evalJet4 z₀ f g = 0) →
          (∃ g ∈ leaves, evalJet4 z₀ f g = 0) ∨
          (∃ (j : Fin B) (g : Poly4 K), g ∈ levels j ∧
            evalJet4 z₀ f g = 0 ∧ evalJet4 z₀ f g.derivative ≠ 0)) := by
    intro B
    induction B with
    | zero =>
      intro active A' L' hne hz htot hy1 _
      -- Factor each `g ∈ active` into irreducibles; all have `degY1P4 = 0`.
      have hfac_list : ∀ l : List (Poly4 K), (∀ g ∈ l, g ≠ 0) → (l.map degY1P4).sum = 0 →
          ∃ irrs : List (Poly4 K),
            (∀ h ∈ irrs, Irreducible (h : ((Poly1 K)[X][X])[X]) ∧ degY1P4 h = 0) ∧
            (irrs.map degZ4).sum ≤ (l.map degZ4).sum ∧
            (irrs.map degTot4).sum ≤ (l.map degTot4).sum ∧
            (∀ (z₀ : K) (f : K[X]), (∃ g ∈ l, evalJet4 z₀ f g = 0) →
              ∃ h ∈ irrs, evalJet4 z₀ f h = 0) := by
        intro l hl hy0
        induction l with
        | nil => exact ⟨[], by simp, by simp, by simp, fun _ _ ⟨_, h, _⟩ => by simp at h⟩
        | cons a t ih =>
          have ha : a ≠ 0 := hl a (List.mem_cons_self ..)
          have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hl g (List.mem_cons_of_mem a hg)
          simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hy0
          obtain ⟨u, fs, hu, hfs_irr, ha_fac⟩ := ufd_exists_irred_factors_poly4 a ha
          have hfs_ne : ∀ h ∈ fs, h ≠ 0 := fun h hh => (hfs_irr h hh).ne_zero
          have hfs_y1 : (fs.map degY1P4).sum ≤ 0 := by
            have h := degY1_4_list_prod_le u hu.ne_zero fs hfs_ne
            rw [← ha_fac, hy0.1] at h; exact h
          have hfs_z : (fs.map degZ4).sum ≤ degZ4 a := by
            have h := degZ4_list_prod_le u hu.ne_zero fs hfs_ne; rwa [← ha_fac] at h
          have hfs_tot : (fs.map degTot4).sum ≤ degTot4 a := by
            have h := degTot4_list_prod_le u hu.ne_zero fs hfs_ne; rwa [← ha_fac] at h
          obtain ⟨irrs_t, ht_irr, ht_z, ht_tot, ht_cov⟩ := ih ht hy0.2
          refine ⟨fs ++ irrs_t, ?_, ?_, ?_, ?_⟩
          · intro h hh
            rcases List.mem_append.mp hh with h1 | h2
            · refine ⟨hfs_irr h h1, ?_⟩
              have hle : degY1P4 h ≤ (fs.map degY1P4).sum :=
                List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨h, h1, rfl⟩)
              omega
            · exact ht_irr h h2
          · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
          · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
          · intro z₀ f ⟨g, hg, hgv⟩
            rcases List.mem_cons.mp hg with rfl | hgt
            · have hprod0 : evalJet4Hom z₀ f fs.prod = 0 := by
                have hmul0 : evalJet4Hom z₀ f u * evalJet4Hom z₀ f fs.prod = 0 := by
                  rw [← map_mul, ← ha_fac]; exact hgv
                exact (mul_eq_zero.mp hmul0).resolve_left (hu.map (evalJet4Hom z₀ f)).ne_zero
              rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hprod0
              obtain ⟨h, hh, hhv⟩ := hprod0
              exact ⟨h, List.mem_append_left _ hh, hhv⟩
            · obtain ⟨h, hh, hhv⟩ := ht_cov z₀ f ⟨g, hgt, hgv⟩
              exact ⟨h, List.mem_append_right _ hh, hhv⟩
      obtain ⟨leaves, hleaves_irr, hleaves_z, hleaves_tot, hleaves_cov⟩ :=
        hfac_list active hne (Nat.eq_zero_of_le_zero hy1)
      refine ⟨Fin.elim0, leaves, hleaves_irr, fun j => j.elim0, fun j => j.elim0,
        ⟨le_trans hleaves_z hz, le_trans hleaves_tot htot⟩,
        fun z₀ f hex => Or.inl (hleaves_cov z₀ f hex)⟩
    | succ B ih =>
      intro active A' L' hne hz htot hy1 hcharB
      -- Factor all `active` polynomials into irreducibles.
      have hfac_all : ∀ l : List (Poly4 K), (∀ g ∈ l, g ≠ 0) →
          ∃ irrs : List (Poly4 K),
            (∀ h ∈ irrs, Irreducible (h : ((Poly1 K)[X][X])[X])) ∧
            (irrs.map degZ4).sum ≤ (l.map degZ4).sum ∧
            (irrs.map degTot4).sum ≤ (l.map degTot4).sum ∧
            (irrs.map degY1P4).sum ≤ (l.map degY1P4).sum ∧
            (∀ (z₀ : K) (f : K[X]), (∃ g ∈ l, evalJet4 z₀ f g = 0) →
              ∃ h ∈ irrs, evalJet4 z₀ f h = 0) := by
        intro l hl
        induction l with
        | nil => exact ⟨[], by simp, by simp, by simp, by simp, fun _ _ ⟨_, h, _⟩ => by simp at h⟩
        | cons a t iht =>
          have ha : a ≠ 0 := hl a (List.mem_cons_self ..)
          have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hl g (List.mem_cons_of_mem a hg)
          obtain ⟨u, fs, hu, hfs_irr, ha_fac⟩ := ufd_exists_irred_factors_poly4 a ha
          have hfs_ne : ∀ h ∈ fs, h ≠ 0 := fun h hh => (hfs_irr h hh).ne_zero
          have hfs_z : (fs.map degZ4).sum ≤ degZ4 a := by
            have h := degZ4_list_prod_le u hu.ne_zero fs hfs_ne; rwa [← ha_fac] at h
          have hfs_tot : (fs.map degTot4).sum ≤ degTot4 a := by
            have h := degTot4_list_prod_le u hu.ne_zero fs hfs_ne; rwa [← ha_fac] at h
          have hfs_y1 : (fs.map degY1P4).sum ≤ degY1P4 a := by
            have h := degY1_4_list_prod_le u hu.ne_zero fs hfs_ne; rwa [← ha_fac] at h
          obtain ⟨irrs_t, ht_irr, ht_z, ht_tot, ht_y1, ht_cov⟩ := iht ht
          refine ⟨fs ++ irrs_t, ?_, ?_, ?_, ?_, ?_⟩
          · intro h hh; rcases List.mem_append.mp hh with h1 | h2
            · exact hfs_irr h h1
            · exact ht_irr h h2
          · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
          · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
          · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
          · intro z₀ f ⟨g, hg, hgv⟩
            rcases List.mem_cons.mp hg with rfl | hgt
            · have hprod0 : evalJet4Hom z₀ f fs.prod = 0 := by
                have hmul0 : evalJet4Hom z₀ f u * evalJet4Hom z₀ f fs.prod = 0 := by
                  rw [← map_mul, ← ha_fac]; exact hgv
                exact (mul_eq_zero.mp hmul0).resolve_left (hu.map (evalJet4Hom z₀ f)).ne_zero
              rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hprod0
              obtain ⟨h, hh, hhv⟩ := hprod0
              exact ⟨h, List.mem_append_left _ hh, hhv⟩
            · obtain ⟨h, hh, hhv⟩ := ht_cov z₀ f ⟨g, hgt, hgv⟩
              exact ⟨h, List.mem_append_right _ hh, hhv⟩
      obtain ⟨irrs, hirrs_irr, hirrs_z, hirrs_tot, hirrs_y1, hirrs_cov⟩ := hfac_all active hne
      let leaves0 := irrs.filter (fun g => decide (degY1P4 g = 0))
      let act0 := irrs.filter (fun g => decide (0 < degY1P4 g))
      -- Partition sums between `leaves0` and `act0`.
      have hpart_sum : ∀ (f : Poly4 K → ℕ),
          (leaves0.map f).sum + (act0.map f).sum = (irrs.map f).sum := by
        intro f
        have haux : ∀ l : List (Poly4 K),
            ((l.filter (fun g => decide (degY1P4 g = 0))).map f).sum +
            ((l.filter (fun g => decide (0 < degY1P4 g))).map f).sum = (l.map f).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a t ihp =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases ha0 : degY1P4 a = 0
            · have hnotpos : ¬ (0 < degY1P4 a) := by omega
              simp only [decide_eq_true ha0, decide_eq_false hnotpos, ite_true, ite_false,
                Bool.false_eq_true, List.map_cons, List.sum_cons]
              omega
            · have hpos : 0 < degY1P4 a := Nat.pos_of_ne_zero ha0
              simp only [decide_eq_false ha0, decide_eq_true hpos, ite_true, ite_false,
                Bool.false_eq_true, List.map_cons, List.sum_cons]
              omega
        exact haux irrs
      have hpart_z := hpart_sum degZ4
      have hpart_tot := hpart_sum degTot4
      have hpart_y1 := hpart_sum degY1P4
      -- Next frontier: derivatives of `act0`.
      let nextAct := act0.map Polynomial.derivative
      have hact0_pos : ∀ g ∈ act0, 1 ≤ degY1P4 g := fun g hg =>
        of_decide_eq_true (List.mem_filter.mp hg).2
      have hact0_irr : ∀ g ∈ act0, Irreducible (g : ((Poly1 K)[X][X])[X]) := fun g hg =>
        hirrs_irr g (List.mem_filter.mp hg).1
      have hnext_ne : ∀ d ∈ nextAct, d ≠ 0 := by
        intro d hd
        rcases List.mem_map.mp hd with ⟨g, hg, rfl⟩
        have hg_pos : 0 < degY1P4 g := hact0_pos g hg
        have hg_le : degY1P4 g ≤ B + 1 := by
          have h1 : degY1P4 g ≤ (act0.map degY1P4).sum :=
            List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
          omega
        have hchar_g : CharGt K (degY1P4 g + 1) := hcharB.mono (by omega)
        intro hder0
        have hc := congrArg (fun p : ((Poly1 K)[X][X])[X] => p.coeff (g.natDegree - 1)) hder0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
        have hsub : g.natDegree - 1 + 1 = g.natDegree := by dsimp only [degY1P4] at hg_pos; omega
        have hcast : ((g.natDegree - 1 : ℕ) : (Poly1 K)[X][X]) + 1 =
            (g.natDegree : (Poly1 K)[X][X]) := by
          have h1 : ((g.natDegree - 1 : ℕ) : (Poly1 K)[X][X]) +
              ((1 : ℕ) : (Poly1 K)[X][X]) = (g.natDegree : (Poly1 K)[X][X]) := by
            rw [← Nat.cast_add, hsub]
          simpa only [Nat.cast_one] using h1
        rw [hsub, hcast] at hc
        have hne_lc : g.coeff g.natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (hact0_irr g hg).ne_zero
        have hnat_ne : (g.natDegree : K) ≠ 0 :=
          hchar_g.natCast_ne_zero hg_pos (Nat.lt_succ_self g.natDegree)
        have hmul0 : g.coeff g.natDegree *
            Polynomial.C (Polynomial.C (Polynomial.C (g.natDegree : K))) = 0 := by
          simpa [Polynomial.C_eq_natCast] using hc
        have hc_ne : (Polynomial.C (Polynomial.C (Polynomial.C (g.natDegree : K))) :
            (Poly1 K)[X][X]) ≠ 0 := by
          intro hz0
          have := congrArg (fun p : (Poly1 K)[X][X] => ((p.coeff 0).coeff 0).coeff 0) hz0
          simp [hnat_ne] at this
        exact (mul_eq_zero.mp hmul0).elim hne_lc hc_ne
      have hnext_z : (nextAct.map degZ4).sum ≤ (act0.map degZ4).sum := by
        dsimp only [nextAct]; rw [List.map_map]
        have haux : ∀ l : List (Poly4 K), (l.map (degZ4 ∘ Polynomial.derivative)).sum ≤
          (l.map degZ4).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t iht =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply]
            exact Nat.add_le_add (derivative_degZ4_le a) iht
        exact haux act0
      -- If `act0 = []`, then `nextAct = []`; otherwise every `g ∈ act0` drops `degTot4` and
      -- `degY1P4` by >= 1.
      by_cases hact_nil : act0 = []
      · -- All factors are already leaves.
        refine ⟨fun _ => [], leaves0, ?_, fun _ _ h => by simp at h, ?_, ?_, ?_⟩
        · intro g hg
          exact ⟨hirrs_irr g (List.mem_filter.mp hg).1, of_decide_eq_true (List.mem_filter.mp hg).2⟩
        · intro j; simp
        · exact ⟨by omega, by omega⟩
        · intro z₀ f hex
          obtain ⟨h, hh, hhv⟩ := hirrs_cov z₀ f hex
          by_cases hh0 : degY1P4 h = 0
          · exact Or.inl ⟨h, List.mem_filter.mpr ⟨hh, decide_eq_true hh0⟩, hhv⟩
          · exfalso
            have hmem : h ∈ act0 :=
              List.mem_filter.mpr ⟨hh, decide_eq_true (Nat.pos_of_ne_zero hh0)⟩
            rw [hact_nil] at hmem; simp at hmem
      · have hact_len : 1 ≤ act0.length := by
          cases hact : act0 with
          | nil => exact (hact_nil hact).elim
          | cons _ _ => simp
        have hnext_tot : (nextAct.map degTot4).sum + act0.length ≤ (act0.map degTot4).sum := by
          dsimp only [nextAct]; rw [List.map_map]
          have haux : ∀ l : List (Poly4 K), (∀ g ∈ l, 1 ≤ degTot4 g) →
              (l.map (degTot4 ∘ Polynomial.derivative)).sum + l.length ≤ (l.map degTot4).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t iht =>
              have ha1 := hl a (List.mem_cons_self ..)
              have ht1 := iht (fun g hg => hl g (List.mem_cons_of_mem a hg))
              have hd := derivative_degTot4_le a
              simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
              omega
          exact haux act0 (fun g hg => le_trans (hact0_pos g hg) (degY1_4_le_degTot4 g))
        have hnext_y1 : (nextAct.map degY1P4).sum + act0.length ≤ (act0.map degY1P4).sum := by
          dsimp only [nextAct]; rw [List.map_map]
          have haux : ∀ l : List (Poly4 K), (∀ g ∈ l, 1 ≤ degY1P4 g) →
              (l.map (degY1P4 ∘ Polynomial.derivative)).sum + l.length ≤ (l.map degY1P4).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t iht =>
              have ha1 := hl a (List.mem_cons_self ..)
              have ht1 := iht (fun g hg => hl g (List.mem_cons_of_mem a hg))
              have hd : degY1P4 a.derivative ≤ degY1P4 a - 1 := Polynomial.natDegree_derivative_le a
              simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
              omega
          exact haux act0 hact0_pos
        set A_rem := A' - (leaves0.map degZ4).sum
        set L_rem := L' - (leaves0.map degTot4).sum - 1
        have hnext_z' : (nextAct.map degZ4).sum ≤ A_rem := by omega
        have hnext_tot' : (nextAct.map degTot4).sum ≤ L_rem := by omega
        have hnext_y1' : (nextAct.map degY1P4).sum ≤ B := by omega
        obtain ⟨levels_sub, leaves_sub, hls_irr, hlv_irr, hlv_deg, hls_deg, hsub_cov⟩ :=
          ih nextAct A_rem L_rem hnext_ne hnext_z' hnext_tot' hnext_y1' (hcharB.mono (by omega))
        let levels' : Fin (B + 1) → List (Poly4 K) := Fin.cases act0 levels_sub
        refine ⟨levels', leaves0 ++ leaves_sub, ?_, ?_, ?_, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with h1 | h2
          · exact ⟨hirrs_irr g (List.mem_filter.mp h1).1,
            of_decide_eq_true (List.mem_filter.mp h1).2⟩
          · exact hls_irr g h2
        · intro j g hg
          refine Fin.cases ?_ ?_ j g hg
          · intro g hg; exact ⟨hact0_irr g hg, hact0_pos g hg⟩
          · intro j' g hg; exact hlv_irr j' g hg
        · intro j
          refine Fin.cases ?_ ?_ j
          · simp only [levels', Fin.cases_zero, Fin.val_zero, Nat.sub_zero]
            exact ⟨by omega, by omega, by omega⟩
          · intro j'
            have h := hlv_deg j'
            simp only [levels', Fin.cases_succ, Fin.val_succ]
            exact ⟨by omega, by omega, by omega⟩
        · simp only [List.map_append, List.sum_append]
          exact ⟨by omega, by omega⟩
        · intro z₀ f hex
          obtain ⟨h, hh, hhv⟩ := hirrs_cov z₀ f hex
          by_cases hh0 : degY1P4 h = 0
          · exact Or.inl ⟨h, List.mem_append_left _ (List.mem_filter.mpr ⟨hh, decide_eq_true hh0⟩),
            hhv⟩
          · have hh_act : h ∈ act0 :=
              List.mem_filter.mpr ⟨hh, decide_eq_true (Nat.pos_of_ne_zero hh0)⟩
            by_cases hder : evalJet4 z₀ f h.derivative = 0
            · have hex_next : ∃ g ∈ nextAct, evalJet4 z₀ f g = 0 :=
                ⟨h.derivative, List.mem_map.mpr ⟨h, hh_act, rfl⟩, hder⟩
              rcases hsub_cov z₀ f hex_next with ⟨g, hg, hgv⟩ | ⟨j', g, hg, hgv, hgd⟩
              · exact Or.inl ⟨g, List.mem_append_right _ hg, hgv⟩
              · exact Or.inr ⟨j'.succ, g, hg, hgv, hgd⟩
            · exact Or.inr ⟨0, h, hh_act, hhv, hder⟩
  obtain ⟨levels, leaves, h1, h2, h3, h4, h5⟩ := hgen B₁ [Q] A L₀
    (by simp [hQ]) (by simpa using hQz) (by simpa using hQtot) (by simpa using hQy1) hchar
  exact ⟨levels, leaves, h1, h2, h3, h4, fun z₀ f hv => h5 z₀ f ⟨Q, List.mem_cons_self .., hv⟩⟩

end PolyHelpers

end Papers.grand_capacity_rs
