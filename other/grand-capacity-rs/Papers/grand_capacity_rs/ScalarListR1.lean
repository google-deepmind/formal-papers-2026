module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.SylvesterShaveR1
public import Mathlib.Data.Set.Card

import Mathlib.Tactic

/-!
# Theorem 4.5 and Remark 4.6: Elementary Order-1 Scalar List Bound and Error-Set Slicing

Proves the elementary order-1 scalar list decoding bound `verRL`
(`rsList_finset_card_le_verR`) and the Error-Set Slicing sharpening `verRLErrset`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 1: Ceiling Division and Order-1 Scalar List Bounds -/

/-- Integer ceiling division `ceil(a / b)` for `b >= 1` (`0` when `a = 0`). -/
@[expose] def cdiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

lemma cdiv_zero_left (b : ℕ) : cdiv 0 b = 0 := by
  unfold cdiv
  cases b with
  | zero => simp
  | succ b' =>
    have h1 : 0 + (b' + 1) - 1 = b' := by omega
    rw [h1]
    exact Nat.div_eq_of_lt (Nat.lt_succ_self b')

lemma div_le_cdiv (a b : ℕ) : a / b ≤ cdiv a b := by
  unfold cdiv
  cases b with
  | zero => simp
  | succ b' =>
    exact Nat.div_le_div_right (by omega)

lemma le_cdiv_of_mul_le {x a b : ℕ} (hb : 0 < b) (h : x * b ≤ a) : x ≤ cdiv a b :=
  le_trans ((Nat.le_div_iff_mul_le hb).mpr h) (div_le_cdiv a b)

lemma cdiv_mono_left {a₁ a₂ b : ℕ} (h : a₁ ≤ a₂) : cdiv a₁ b ≤ cdiv a₂ b := by
  unfold cdiv
  exact Nat.div_le_div_right (by omega)

lemma sum_div_le_div_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    (∑ i ∈ s, f i / d) ≤ (∑ i ∈ s, f i) / d := by
  classical
  cases d with
  | zero => simp
  | succ d' =>
    have hd : 0 < d' + 1 := Nat.succ_pos d'
    rw [Nat.le_div_iff_mul_le hd, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.div_mul_le_self (f i) (d' + 1)

lemma list_sum_div_le_div_sum {α : Type*} (l : List α) (f : α → ℕ) (d : ℕ) :
    (l.map (fun x => f x / d)).sum ≤ (l.map f).sum / d := by
  cases d with
  | zero =>
    induction l with
    | nil => simp
    | cons a t _ => simp
  | succ d' =>
    have hd : 0 < d' + 1 := Nat.succ_pos d'
    rw [Nat.le_div_iff_mul_le hd]
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self (f a) (d' + 1)) ih

/-- Lemma 4.1 `y_0`-resultant degree `r_y = L_0 * B_P + B_1 * T_P - B_1 * B_P`. -/
@[expose] def verRRy (K T m B₁ : ℕ) : ℕ :=
  let L₀ := gu1L0 K T m B₁
  let TP := ckTP1 K L₀
  let BP := ckBP1 K L₀ B₁
  L₀ * BP + B₁ * TP - B₁ * BP

/-- Order-1 scalar list bound `L = 2 * B_1 * L_0 + ceil(n * r_y / (T - K + 1))`. -/
@[expose] def verRL (n K T m B₁ : ℕ) : ℕ :=
  2 * B₁ * gu1L0 K T m B₁ + cdiv (n * verRRy K T m B₁) (T - K + 1)

/-- Error-Set Slicing sharpened scalar list bound
`L_err^(R) = 2 * B_1 * L_0 + ceil((n - T) * r_y / (T - K + 1))`. -/
@[expose] def verRLErrset (n K T m B₁ : ℕ) : ℕ :=
  2 * B₁ * gu1L0 K T m B₁ + cdiv ((n - T) * verRRy K T m B₁) (T - K + 1)

lemma verR_L_errset_le_verR_L (n K T m B₁ : ℕ) :
    verRLErrset n K T m B₁ ≤ verRL n K T m B₁ := by
  unfold verRLErrset verRL
  exact Nat.add_le_add_left (cdiv_mono_left (Nat.mul_le_mul_right _ (Nat.sub_le n T))) _

/-- Domain-puncturing monotonicity of `verRL` and `verRLErrset` in `n`. -/
lemma verR_L_mono_n {n₁ n₂ K T m B₁ : ℕ} (hn : n₁ ≤ n₂) :
    verRL n₁ K T m B₁ ≤ verRL n₂ K T m B₁ ∧
    verRLErrset n₁ K T m B₁ ≤ verRLErrset n₂ K T m B₁ := by
  constructor
  · unfold verRL
    exact Nat.add_le_add_left (cdiv_mono_left (Nat.mul_le_mul_right _ hn)) _
  · unfold verRLErrset
    exact Nat.add_le_add_left
      (cdiv_mono_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hn T))) _

/-! ## Section 2: Reusable UFD Factorization and Bivariate Total Degree Helpers -/

/-- Any nonzero element `p` of a UFD factors as `p = u * fs.prod` where `u` is a unit
and every `g ∈ fs` is irreducible. -/
theorem ufd_exists_irred_factors {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (p : R) (hp : p ≠ 0) :
    ∃ (u : R) (fs : List R), IsUnit u ∧ (∀ g ∈ fs, Irreducible g) ∧ p = u * fs.prod := by
  obtain ⟨m, hm_prime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  obtain ⟨u, hu⟩ := hassoc
  refine ⟨(u : R), m.toList, u.isUnit, ?_, ?_⟩
  · intro g hg
    rw [Multiset.mem_toList] at hg
    exact (hm_prime g hg).irreducible
  · rw [← hu, Multiset.prod_toList, mul_comm]

/-- Total degree of a bivariate polynomial `P ∈ (K[X])[X]`. -/
@[expose] noncomputable def degTot2 {K : Type*} [Semiring K] (P : (K[X])[X]) : ℕ :=
  P.support.sup fun j => (P.coeff j).natDegree + j

lemma degTot2_le_iff {K : Type*} [Semiring K] {P : (K[X])[X]} {L : ℕ} :
    degTot2 P ≤ L ↔ ∀ j i₀, (P.coeff j).coeff i₀ ≠ 0 → i₀ + j ≤ L := by
  constructor
  · intro h j i₀ hne
    have hj_ne : P.coeff j ≠ 0 := by
      intro h0; exact hne (by simp [h0])
    have hj_mem : j ∈ P.support := mem_support_iff.mpr hj_ne
    have hsup := le_trans (Finset.le_sup (f := fun j => (P.coeff j).natDegree + j) hj_mem) h
    have hi_le : i₀ ≤ (P.coeff j).natDegree := Polynomial.le_natDegree_of_ne_zero hne
    omega
  · intro h
    refine Finset.sup_le fun j hj => ?_
    have hj_ne : P.coeff j ≠ 0 := mem_support_iff.mp hj
    exact h j (P.coeff j).natDegree (Polynomial.leadingCoeff_ne_zero.mpr hj_ne)

lemma list_filter_map_sum_le {α : Type*} (p : α → Bool) (f : α → ℕ) (l : List α) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hpa : p a <;> simp only [ite_true, ite_false, Bool.false_eq_true, List.map_cons,
      List.sum_cons] <;> omega

lemma finset_toFinset_sum_le_list_sum {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) :
    (∑ x ∈ l.toFinset, f x) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

lemma list_map_const_mul_sum {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

lemma list_map_add_sum {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

lemma list_map_mul_const_sum {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

/-- UFD factorization specialized to `Poly4 K` (stepped one polynomial layer at a time so
typeclass synthesis depth stays small). -/
theorem ufd_exists_irred_factors_poly4 {K : Type*} [Field K] (Q : Poly4 K) (hQ : Q ≠ 0) :
    ∃ (u : Poly4 K) (fs : List (Poly4 K)),
      IsUnit (u : ((Poly1 K)[X][X])[X]) ∧
      (∀ g ∈ fs, Irreducible (g : ((Poly1 K)[X][X])[X])) ∧
      Q = u * fs.prod := by
  let _ : CommRing (Poly1 K) := inferInstance
  let _ : IsDomain (Poly1 K) := inferInstance
  let _ : UniqueFactorizationMonoid (Poly1 K) := inferInstance
  let _ : CommRing (Poly1 K)[X] := inferInstance
  let _ : IsDomain (Poly1 K)[X] := inferInstance
  let _ : UniqueFactorizationMonoid (Poly1 K)[X] := inferInstance
  let _ : CommRing ((Poly1 K)[X])[X] := inferInstance
  let _ : IsDomain ((Poly1 K)[X])[X] := inferInstance
  let _ : UniqueFactorizationMonoid ((Poly1 K)[X])[X] := inferInstance
  let _ : CommRing (((Poly1 K)[X])[X])[X] := inferInstance
  let _ : IsDomain (((Poly1 K)[X])[X])[X] := inferInstance
  let _ : UniqueFactorizationMonoid (((Poly1 K)[X])[X])[X] := inferInstance
  exact ufd_exists_irred_factors (R := (((Poly1 K)[X])[X])[X]) Q hQ

lemma poly4_dvd_mul_list_prod {K : Type*} [Field K] {u g : Poly4 K} {fs : List (Poly4 K)}
    (hg : g ∈ fs) : g ∣ u * fs.prod := by
  let _ : CommRing (Poly1 K) := inferInstance
  let _ : CommRing (Poly1 K)[X] := inferInstance
  let _ : CommRing ((Poly1 K)[X])[X] := inferInstance
  let _ : CommRing (((Poly1 K)[X])[X])[X] := inferInstance
  exact dvd_mul_of_dvd_right (List.dvd_prod hg) u

lemma eval_zero_evalX_ZX {K : Type*} [CommRing K] (x₀ : K) (p : (Poly1 K)[X]) :
    (evalXZX x₀ p).eval 0 = (p.map (Polynomial.evalRingHom 0)).eval x₀ := by
  unfold evalXZX
  simp only [Polynomial.coe_evalRingHom]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp [Polynomial.eval_monomial, Polynomial.map_monomial]

lemma degTot2_zero {K : Type*} [Semiring K] : degTot2 (0 : (K[X])[X]) = 0 := by
  simp [degTot2]

lemma degTot2_one {K : Type*} [Semiring K] : degTot2 (1 : (K[X])[X]) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degTot2_le_iff]
  intro j i₀ hne
  by_cases hj : j = 0
  · subst hj
    simp only [Polynomial.coeff_one, ite_true] at hne
    by_cases hi : i₀ = 0
    · omega
    · simp [hi] at hne
  · simp [Polynomial.coeff_one, hj] at hne

lemma degTot4_one {K : Type*} [CommRing K] : degTot4 (1 : Poly4 K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degTot4_le_iff]
  intro j i₀ hne
  by_cases hj : j = 0
  · subst hj
    simp only [Polynomial.coeff_one, ite_true] at hne
    by_cases hi : i₀ = 0
    · omega
    · simp [hi] at hne
  · simp [Polynomial.coeff_one, hj] at hne

lemma natDegree_le_degTot2 {K : Type*} [Semiring K] (P : (K[X])[X]) :
    P.natDegree ≤ degTot2 P := by
  by_cases hP : P = 0
  · simp [hP, degTot2_zero]
  · have hmem : P.natDegree ∈ P.support :=
      mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
    have hsup := Finset.le_sup (f := fun j => (P.coeff j).natDegree + j) hmem
    dsimp only [degTot2]
    omega

/-- Lift `P : (K[X])[X]` to `Poly3 K` with `z`-degree 0 (`C` on inner coefficients). -/
@[expose] noncomputable def liftToPoly3 {K : Type*} [CommRing K] : (K[X])[X] →+* Poly3 K :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C : K →+* Poly1 K))

/-- Project `P : Poly3 K` to `(K[X])[X]` by evaluating `z = 0`. -/
@[expose] noncomputable def evalZ0Poly3 {K : Type*} [CommRing K] : Poly3 K →+* (K[X])[X] :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom (0 : K)))

/-- Evaluate `P : (K[X])[X]` at `(y_0, y_1)`. -/
@[expose] noncomputable def eval2Y01 {K : Type*} [CommRing K] (y₀ y₁ : K) (P : (K[X])[X]) : K :=
  (P.map (Polynomial.evalRingHom y₀)).eval y₁

/-- Ring homomorphism version of `eval2Y01`. -/
@[expose] noncomputable def eval2Y01Hom {K : Type*} [CommRing K] (y₀ y₁ : K) : (K[X])[X] →+* K :=
  (Polynomial.evalRingHom y₁).comp (Polynomial.mapRingHom (Polynomial.evalRingHom y₀))

lemma eval2_y01Hom_apply {K : Type*} [CommRing K] (y₀ y₁ : K) (P : (K[X])[X]) :
    eval2Y01Hom y₀ y₁ P = eval2Y01 y₀ y₁ P := rfl

lemma eval2_y01_evalZ0Poly3 {K : Type*} [CommRing K] (y₀ y₁ : K) (P : Poly3 K) :
    eval2Y01 y₀ y₁ (evalZ0Poly3 P) = eval3 0 y₀ y₁ P := by
  unfold eval2Y01 evalZ0Poly3 eval3
  simp only [Polynomial.coe_mapRingHom]
  rw [Polynomial.map_map]
  rfl

lemma evalZ0Poly3_derivative {K : Type*} [CommRing K] (P : Poly3 K) :
    evalZ0Poly3 P.derivative = (evalZ0Poly3 P).derivative := by
  unfold evalZ0Poly3
  exact (Polynomial.derivative_map P _).symm

lemma evalZ0Poly3_degTot2_le {K : Type*} [CommRing K] (P : Poly3 K) :
    degTot2 (evalZ0Poly3 P) ≤ degTot3 P := by
  rw [degTot2_le_iff]
  intro j i₀ hne
  have hcoeff : ((evalZ0Poly3 P).coeff j).coeff i₀ = ((P.coeff j).coeff i₀).eval 0 := by
    simp [evalZ0Poly3, Polynomial.coeff_map]
  rw [hcoeff] at hne
  have hne' : (P.coeff j).coeff i₀ ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  exact degTot3_le_iff.mp le_rfl j i₀ hne'

lemma evalZ0Poly3_natDegree_le {K : Type*} [CommRing K] (P : Poly3 K) :
    (evalZ0Poly3 P).natDegree ≤ degY1P3 P :=
  Polynomial.natDegree_map_le

/-- Strict additivity of `degTot2` on nonzero polynomials in `(K[X])[X]` over a field `K`.
Proved by lifting to `Poly4 K` (constant in `z` and `X`) and invoking `degTot4_mul_eq`! -/
lemma degTot2_mul_eq {K : Type*} [Field K] {A B : (K[X])[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    degTot2 (A * B) = degTot2 A + degTot2 B := by
  let lift4 : (K[X])[X] →+* Poly4 K :=
    Polynomial.mapRingHom (Polynomial.mapRingHom
      ((Polynomial.C : Poly1 K →+* (Poly1 K)[X]).comp (Polynomial.C : K →+* Poly1 K)))
  have hlift_inj : Function.Injective lift4 := by
    apply Polynomial.map_injective
    apply Polynomial.map_injective
    exact Polynomial.C_injective.comp Polynomial.C_injective
  have hdeg : ∀ P : (K[X])[X], degTot4 (lift4 P) = degTot2 P := by
    intro P
    apply le_antisymm
    · rw [degTot4_le_iff]
      intro j i₀ hne
      have hcoeff : ((lift4 P).coeff j).coeff i₀ =
          Polynomial.C (Polynomial.C ((P.coeff j).coeff i₀)) := by
        simp [lift4, Polynomial.coeff_map]
      rw [hcoeff] at hne
      have hne' : (P.coeff j).coeff i₀ ≠ 0 := by
        intro h0; exact hne (by simp [h0])
      exact degTot2_le_iff.mp le_rfl j i₀ hne'
    · rw [degTot2_le_iff]
      intro j i₀ hne
      have hne' : ((lift4 P).coeff j).coeff i₀ ≠ 0 := by
        have hcoeff : ((lift4 P).coeff j).coeff i₀ =
            Polynomial.C (Polynomial.C ((P.coeff j).coeff i₀)) := by
          simp [lift4, Polynomial.coeff_map]
        rw [hcoeff]
        intro h0
        exact hne (Polynomial.C_injective (Polynomial.C_injective (by simpa using h0)))
      exact degTot4_le_iff.mp le_rfl j i₀ hne'
  have hA4 : lift4 A ≠ 0 := fun h0 => hA (hlift_inj (by rw [h0, map_zero]))
  have hB4 : lift4 B ≠ 0 := fun h0 => hB (hlift_inj (by rw [h0, map_zero]))
  rw [← hdeg (A * B), map_mul, degTot4_mul_eq hA4 hB4, hdeg A, hdeg B]

lemma degTot2_list_prod_le {K : Type*} [Field K] (u : (K[X])[X]) (hu : u ≠ 0)
    (fs : List (K[X])[X]) (hfs : ∀ g ∈ fs, g ≠ 0) :
    (fs.map degTot2).sum ≤ degTot2 (u * fs.prod) := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [degTot2_mul_eq hu hprod_ne]
  suffices h : (fs.map degTot2).sum = degTot2 fs.prod by omega
  clear hprod_ne
  induction fs with
  | nil => simp [degTot2_one]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degTot2_mul_eq ha ht_ne, ih ht]

lemma natDegree_list_prod_le {R : Type*} [CommRing R] [IsDomain R] (u : R[X]) (hu : u ≠ 0)
    (fs : List R[X]) (hfs : ∀ g ∈ fs, g ≠ 0) :
    (fs.map Polynomial.natDegree).sum ≤ (u * fs.prod).natDegree := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [Polynomial.natDegree_mul hu hprod_ne]
  suffices h : (fs.map Polynomial.natDegree).sum = fs.prod.natDegree by omega
  clear hprod_ne
  induction fs with
  | nil => simp
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [Polynomial.natDegree_mul ha ht_ne, ih ht]

lemma degTot4_list_prod_le {K : Type*} [Field K] (u : Poly4 K) (hu : u ≠ 0)
    (fs : List (Poly4 K)) (hfs : ∀ g ∈ fs, g ≠ 0) :
    (fs.map degTot4).sum ≤ degTot4 (u * fs.prod) := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [degTot4_mul_eq hu hprod_ne]
  suffices h : (fs.map degTot4).sum = degTot4 fs.prod by omega
  clear hprod_ne
  induction fs with
  | nil => simp [degTot4_one]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degTot4_mul_eq ha ht_ne, ih ht]

lemma degY1_4_list_prod_le {K : Type*} [Field K] (u : Poly4 K) (hu : u ≠ 0)
    (fs : List (Poly4 K)) (hfs : ∀ g ∈ fs, g ≠ 0) :
    (fs.map degY1P4).sum ≤ degY1P4 (u * fs.prod) := by
  have hprod_ne : fs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hfs 0 h0 rfl)
  rw [degY1_4_mul_eq hu hprod_ne]
  suffices h : (fs.map degY1P4).sum = degY1P4 fs.prod by omega
  clear hprod_ne
  induction fs with
  | nil => simp [degY1P4]
  | cons a t ih =>
    have ha : a ≠ 0 := hfs a (List.mem_cons_self ..)
    have ht : ∀ g ∈ t, g ≠ 0 := fun g hg => hfs g (List.mem_cons_of_mem a hg)
    have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [degY1_4_mul_eq ha ht_ne, ih ht]

lemma degZ4_eq_zero_of_dvd {K : Type*} [Field K] {G Q : Poly4 K}
    (hQ : Q ≠ 0) (hz : degZ4 Q = 0) (hd : G ∣ Q) : degZ4 G = 0 := by
  obtain ⟨R, rfl⟩ := hd
  have hG : G ≠ 0 := left_ne_zero_of_mul hQ
  have hR : R ≠ 0 := right_ne_zero_of_mul hQ
  have h := degZ4_mul_eq hG hR
  omega

/-! ## Section 3: Order-0 Root Bound for Scalar `Poly3R0` -/

section ScalarBounds

variable {K : Type*} [Field K] [DecidableEq K] [Infinite K]

omit [DecidableEq K] in
/-- If `G_0 : Poly3R0 K` is nonzero with `degZR0 G_0 = 0`, then at most `G_0.natDegree`
polynomials `f : K[X]` satisfy `evalJet3R0 0 f G_0 = 0`. -/
theorem card_vanish_Poly3_r0_le (G₀ : Poly3R0 K) (hG₀ : G₀ ≠ 0) (hz : degZR0 G₀ = 0)
    (S : Finset K[X]) (hvan : ∀ f ∈ S, evalJet3R0 0 f G₀ = 0) :
    S.card ≤ G₀.natDegree := by
  classical
  -- Leading coefficient of `G_0` evaluated at `z = 0` is a nonzero polynomial in `X`.
  let lcX : K[X] := (G₀.coeff G₀.natDegree).map (Polynomial.evalRingHom 0)
  have hlcX_ne : lcX ≠ 0 := by
    have hlc_ne : G₀.coeff G₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG₀
    obtain ⟨it, hit⟩ := Polynomial.support_nonempty.mpr hlc_ne
    have hcoeff_ne : (G₀.coeff G₀.natDegree).coeff it ≠ 0 := mem_support_iff.mp hit
    have hdeg0 : ((G₀.coeff G₀.natDegree).coeff it).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (by rw [← hz]; exact degZ_r0_le_iff.mp le_rfl G₀.natDegree it)
    have hev_ne : ((G₀.coeff G₀.natDegree).coeff it).eval 0 ≠ 0 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [hC, Polynomial.eval_C]
      intro hc0; exact hcoeff_ne (by rw [hC, hc0, map_zero])
    intro h0
    have := congrArg (fun p : K[X] => p.coeff it) h0
    simp only [lcX, Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero] at this
    exact hev_ne this
  let diffs : Finset K[X] :=
    (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2) |>.image (fun pq => pq.1 - pq.2)
  let Ps : Finset K[X] := insert lcX diffs
  have hPs_ne : ∀ p ∈ Ps, p ≠ 0 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hmem
    · exact hlcX_ne
    · rcases Finset.mem_image.mp hmem with ⟨⟨f₁, f₂⟩, hflt, rfl⟩
      exact sub_ne_zero.mpr (Finset.mem_filter.mp hflt).2
  obtain ⟨x₀, hx₀⟩ := exists_forall_eval_ne_zero Ps hPs_ne
  let h : K[X] := (evalX3R0 x₀ G₀).map (Polynomial.evalRingHom 0)
  have hh_ne : h ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : K[X] => p.coeff G₀.natDegree) h0
    have hce : h.coeff G₀.natDegree = lcX.eval x₀ := by
      have h1 : h.coeff G₀.natDegree = (evalXZX x₀ (G₀.coeff G₀.natDegree)).eval 0 := by
        simp [h, evalX3R0, Polynomial.coeff_map]
      rw [h1, eval_zero_evalX_ZX]
    rw [hce, Polynomial.coeff_zero] at hc
    exact hx₀ lcX (Finset.mem_insert_self _ _) hc
  have hinj : Set.InjOn (fun f : K[X] => f.eval x₀) (S : Set K[X]) := by
    intro f₁ hf₁ f₂ hf₂ heq
    by_contra hne
    have hmem : f₁ - f₂ ∈ Ps := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(f₁, f₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf₁, hf₂⟩,
        hne⟩, rfl⟩)
    exact hx₀ (f₁ - f₂) hmem (by simp [heq])
  have himg_sub : S.image (fun f : K[X] => f.eval x₀) ⊆ h.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hh_ne, Polynomial.IsRoot.def]
    have hev := eval_evalJet3_r0_eq_eval2_evalX3_r0 0 x₀ f G₀
    rw [hvan f hf, Polynomial.eval_zero] at hev
    exact hev.symm
  calc S.card
      = (S.image (fun f : K[X] => f.eval x₀)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ h.roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ h.roots.card := Multiset.toFinset_card_le h.roots
    _ ≤ h.natDegree := Polynomial.card_roots' h
    _ ≤ (evalX3R0 x₀ G₀).natDegree := Polynomial.natDegree_map_le
    _ ≤ G₀.natDegree := evalX3_r0_degY0_le x₀ G₀

omit [DecidableEq K] in
/-- Corollary: any nonzero `G : Poly4 K` with `degZ4 G = 0` and `degY1P4 G = 0` vanishes on at most
`degTot4 G` polynomials `f : K[X]`. -/
theorem card_vanish_Poly4_order0_le (G : Poly4 K) (hG : G ≠ 0)
    (hz : degZ4 G = 0) (hy1 : degY1P4 G = 0)
    (S : Finset K[X]) (hvan : ∀ f ∈ S, evalJet4 0 f G = 0) :
    S.card ≤ degTot4 G := by
  have hG_eq : G = Polynomial.C (G.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hy1
  have hG₀_ne : G.coeff 0 ≠ 0 := by
    intro h0; exact hG (by rw [hG_eq, h0, map_zero])
  have hG₀_z : degZR0 (G.coeff 0) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [degZ_r0_le_iff]
    intro i₀ it
    exact degZ4_le_iff.mp (le_of_eq hz) 0 i₀ it
  have hG₀_van : ∀ f ∈ S, evalJet3R0 0 f (G.coeff 0) = 0 := by
    intro f hf
    have h := hvan f hf
    rw [hG_eq, evalJet4_C_eq_evalJet3_r0] at h
    exact h
  have hcard := card_vanish_Poly3_r0_le (G.coeff 0) hG₀_ne hG₀_z S hG₀_van
  have hdeg : (G.coeff 0).natDegree ≤ degTot4 G := by
    have hnd : (G.coeff 0).coeff (G.coeff 0).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hG₀_ne
    have h := degTot4_le_iff.mp (le_refl (degTot4 G)) 0 (G.coeff 0).natDegree hnd
    omega
  omega

/-! ## Section 4: Irreducible Order-1 Scalar Error-Set Slicing -/

/-- Helper: two distinct polynomials of degree `< K` agree on at most `K - 1` points of `D`. -/
lemma agreeSet_inter_card_le {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (u : F → F) {K : ℕ} {f₁ f₂ : F[X]}
    (hne : f₁ ≠ f₂) (hf₁ : f₁.natDegree < K) (hf₂ : f₂.natDegree < K) :
    (agreeSet D u f₁ ∩ agreeSet D u f₂).card ≤ K - 1 := by
  have hsub_ne : f₁ - f₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (f₁ - f₂).natDegree ≤ K - 1 := by
    have hle := Polynomial.natDegree_sub_le f₁ f₂
    omega
  have hsub_roots : agreeSet D u f₁ ∩ agreeSet D u f₂ ⊆ (f₁ - f₂).roots.toFinset := by
    intro x hx
    rw [Finset.mem_inter, agreeSet, agreeSet, Finset.mem_filter, Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hx.1.2, hx.2.2, sub_self]
  calc (agreeSet D u f₁ ∩ agreeSet D u f₂).card
      ≤ (f₁ - f₂).roots.toFinset.card := Finset.card_le_card hsub_roots
    _ ≤ (f₁ - f₂).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f₁ - f₂).natDegree := Polynomial.card_roots' _
    _ ≤ K - 1 := hsub_deg

/-- Helper: if `f₁ ≠ f₂` both agree with `u` on `>= T` points of `D` and have degree `< K`,
then `f₁` agrees with `u` on at least `T - K + 1` points of `D \ agreeSet D u f₂`. -/
lemma agreeSet_sdiff_card_ge {F : Type*} [Field F] [DecidableEq F]
    (D : Finset F) (u : F → F) {K T : ℕ} (hKT : K ≤ T) {f₁ f₂ : F[X]}
    (hne : f₁ ≠ f₂) (hf₁ : f₁.natDegree < K) (hf₂ : f₂.natDegree < K)
    (hag₁ : T ≤ (agreeSet D u f₁).card) :
    T - K + 1 ≤ (agreeSet D u f₁ ∩ (D \ agreeSet D u f₂)).card := by
  have hsplit : agreeSet D u f₁ =
      (agreeSet D u f₁ ∩ agreeSet D u f₂) ∪ (agreeSet D u f₁ ∩ (D \ agreeSet D u f₂)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, agreeSet, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (agreeSet D u f₁ ∩ agreeSet D u f₂)
      (agreeSet D u f₁ ∩ (D \ agreeSet D u f₂)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  have hcard_eq : (agreeSet D u f₁).card =
      (agreeSet D u f₁ ∩ agreeSet D u f₂).card +
      (agreeSet D u f₁ ∩ (D \ agreeSet D u f₂)).card := by
    conv_lhs => rw [hsplit]
    exact Finset.card_union_of_disjoint hdisj
  have hinter := agreeSet_inter_card_le D u hne hf₁ hf₂
  have hK1 : 1 ≤ K := by omega
  omega

/-- Helper: double-counting bound for a bipartite relation between `S` and `E`. -/
lemma double_count_card_mul_le {α β : Type*}
    (S : Finset α) (E : Finset β) (R : α → β → Prop) [DecidableRel R]
    {a b : ℕ}
    (hleft : ∀ x ∈ S, a ≤ (E.filter (fun y => R x y)).card)
    (hright : ∀ y ∈ E, (S.filter (fun x => R x y)).card ≤ b) :
    S.card * a ≤ E.card * b := by
  have h1 : S.card * a ≤ ∑ x ∈ S, (E.filter (fun y => R x y)).card := by
    calc S.card * a = ∑ _x ∈ S, a := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, (E.filter (fun y => R x y)).card := Finset.sum_le_sum hleft
  have h2 : ∑ x ∈ S, (E.filter (fun y => R x y)).card =
      ∑ y ∈ E, (S.filter (fun x => R x y)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∑ y ∈ E, (S.filter (fun x => R x y)).card ≤ E.card * b := by
    calc ∑ y ∈ E, (S.filter (fun x => R x y)).card
        ≤ ∑ _y ∈ E, b := Finset.sum_le_sum hright
      _ = E.card * b := by rw [Finset.sum_const, smul_eq_mul]
  omega

/-- **Irreducible order-1 scalar Error-Set Slicing bound:**
For an irreducible `G : Poly4 K` with `degZ4 G = 0`, `degTot4 G <= l`, `degY1P4 G = b_1 >= 1`,
`b_1 < K`, `CharGt K K`, `2 <= K <= T <= D.card`:
every finite set `S` of codewords `f` (`deg f < K`, `|agree(f, u)| >= T`, `evalJet4 0 f G = 0`)
satisfies
`S.card <= (2 * b_1 - 1) * l + ((D.card - T) * (l * BP + b_1 * TP - b_1 * BP)) / (T - K + 1)`
where `TP = ckTP1 K l`, `BP = ckBP1 K l b_1`. -/
theorem card_vanish_irred_order1_scalar_le
    (D : Finset K) (u : K → K) {Kdim T ℓ b₁ : ℕ}
    (hchar : CharGt K Kdim) (hK : 2 ≤ Kdim) (hKT : Kdim ≤ T) (hTD : T ≤ D.card)
    (G : Poly4 K) (hG_irr : Irreducible (G : ((Poly1 K)[X][X])[X]))
    (hGz : degZ4 G = 0) (hGtot : degTot4 G ≤ ℓ) (hGb1 : degY1P4 G = b₁)
    (hb1_pos : 1 ≤ b₁) (hb1_lt : b₁ < Kdim)
    (S : Finset K[X])
    (hS : ∀ f ∈ S, f.natDegree < Kdim ∧ T ≤ (agreeSet D u f).card ∧ evalJet4 0 f G = 0) :
    S.card ≤ (2 * b₁ - 1) * ℓ +
      ((D.card - T) * (ℓ * ckBP1 Kdim ℓ b₁ + b₁ * ckTP1 Kdim ℓ - b₁ * ckBP1 Kdim ℓ b₁)) /
        (T - Kdim + 1) := by
  classical
  have hb1_le_ℓ : b₁ ≤ ℓ := by
    rw [← hGb1]
    exact le_trans (degY1_4_le_degTot4 G) hGtot
  have hℓ_pos : 1 ≤ ℓ := le_trans hb1_pos hb1_le_ℓ
  -- Split `S` into singular (`G.derivative = 0`) and regular (`G.derivative ≠ 0`) solutions.
  let S_sing : Finset K[X] := S.filter (fun f => evalJet4 0 f G.derivative = 0)
  let S_reg : Finset K[X] := S.filter (fun f => evalJet4 0 f G.derivative ≠ 0)
  have hS_card : S.card = S_sing.card + S_reg.card := by
    have hu : S = S_sing ∪ S_reg := by
      ext f; simp only [S_sing, S_reg, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint S_sing S_reg := by
      rw [Finset.disjoint_left]; intro f h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    conv_lhs => rw [hu]
    exact Finset.card_union_of_disjoint hd
  -- Step 1: Singular bound `S_sing.card + b_1 <= (2 * b_1 - 1) * l`.
  have hsing_bound : S_sing.card + b₁ ≤ (2 * b₁ - 1) * ℓ := by
    let R₁ : Poly3R0 K := resultantY1Deriv G b₁
    have hchar_b1 : CharGt K (degY1P4 G + 1) := hchar.mono (by omega)
    have hR₁_ne : R₁ ≠ 0 := by
      dsimp only [R₁]; rw [← hGb1]
      exact resultantY1Deriv_ne_zero hG_irr (by omega) hchar_b1
    have hR₁_z : degZR0 R₁ = 0 := by
      have hz' := (resultant_Y1_deriv_deg_bounds G (le_of_eq hGz) hGtot (le_of_eq hGb1)
        hb1_pos hb1_le_ℓ).1
      simpa using hz'
    have hR₁_deg : R₁.natDegree + b₁ ≤ (2 * b₁ - 1) * ℓ :=
      resultant_Y1_deriv_natDegree_add_le G hGtot hb1_pos hb1_le_ℓ
    have hR₁_van : ∀ f ∈ S_sing, evalJet3R0 0 f R₁ = 0 := by
      intro f hf
      have hfS := (Finset.mem_filter.mp hf).1
      have hfder := (Finset.mem_filter.mp hf).2
      exact resultantY1Deriv_evalJet3_eq_zero G 0 f hb1_pos (le_of_eq hGb1) (hS f hfS).2.2 hfder
    have hc := card_vanish_Poly3_r0_le R₁ hR₁_ne hR₁_z S_sing hR₁_van
    omega
  -- Step 2: Pick a generic basepoint `x_0 ∈ K` avoiding `C_0' = 0`, `U(f(x_0), f'(x_0)) = 0`,
  -- and pairwise collisions `f_1(x_0) = f_2(x_0)` on `S_reg`.
  let TP := ckTP1 Kdim ℓ
  let BP := ckBP1 Kdim ℓ b₁
  have hBP_le_TP : BP ≤ TP := Nat.min_le_left _ _
  have hreg_bound : S_reg.card ≤
    b₁ + ((D.card - T) * (ℓ * BP + b₁ * TP - b₁ * BP)) / (T - Kdim + 1) := by
    -- Extract a nonzero `X`-polynomial from `G.coeff b_1` at `z = 0`.
    have hG_ne : G ≠ 0 := hG_irr.ne_zero
    have hGb1_ne : G.coeff b₁ ≠ 0 := by
      rw [← hGb1]; exact Polynomial.leadingCoeff_ne_zero.mpr hG_ne
    obtain ⟨i₀_lc, hi₀_lc⟩ := Polynomial.support_nonempty.mpr hGb1_ne
    let lcX : K[X] := ((G.coeff b₁).coeff i₀_lc).map (Polynomial.evalRingHom 0)
    have hlcX_ne : lcX ≠ 0 := by
      have hne0 : (G.coeff b₁).coeff i₀_lc ≠ 0 := mem_support_iff.mp hi₀_lc
      obtain ⟨it, hit⟩ := Polynomial.support_nonempty.mpr hne0
      have hcoeff_ne : ((G.coeff b₁).coeff i₀_lc).coeff it ≠ 0 := mem_support_iff.mp hit
      have hdeg0 : (((G.coeff b₁).coeff i₀_lc).coeff it).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (by rw [← hGz]; exact degZ4_le_iff.mp le_rfl b₁ i₀_lc it)
      have hev_ne : (((G.coeff b₁).coeff i₀_lc).coeff it).eval 0 ≠ 0 := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        rw [hC, Polynomial.eval_C]
        intro hc0; exact hcoeff_ne (by rw [hC, hc0, map_zero])
      intro h0
      have := congrArg (fun p : K[X] => p.coeff it) h0
      simp only [lcX, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
        Polynomial.coeff_zero] at this
      exact hev_ne this
    let derPolys : Finset K[X] := S_reg.image (fun f => evalJet4 0 f G.derivative)
    let diffs : Finset K[X] :=
      ((S_reg ×ˢ S_reg).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => pq.1 - pq.2)
    let Ps : Finset K[X] := insert lcX (derPolys ∪ diffs)
    have hPs_ne : ∀ p ∈ Ps, p ≠ 0 := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hmem
      · exact hlcX_ne
      · rcases Finset.mem_union.mp hmem with hd | hdif
        · rcases Finset.mem_image.mp hd with ⟨f, hf, rfl⟩
          exact (Finset.mem_filter.mp hf).2
        · rcases Finset.mem_image.mp hdif with ⟨⟨f₁, f₂⟩, hflt, rfl⟩
          exact sub_ne_zero.mpr (Finset.mem_filter.mp hflt).2
    obtain ⟨x₀, hx₀⟩ := exists_forall_eval_ne_zero Ps hPs_ne
    have hinj : Set.InjOn (fun f : K[X] => f.eval x₀) (S_reg : Set K[X]) := by
      intro f₁ hf₁ f₂ hf₂ heq
      by_contra hne
      have hmem : f₁ - f₂ ∈ Ps := Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(f₁, f₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf₁, hf₂⟩, hne⟩, rfl⟩))
      exact hx₀ (f₁ - f₂) hmem (by simp [heq])
    have hU_ne : ∀ f ∈ S_reg, eval3 0 (f.eval x₀) (f.derivative.eval x₀) (evalX4 x₀ G).derivative ≠
      0 := by
      intro f hf
      rw [← evalX4_derivative, ← eval_evalJet4_eq_eval3_evalX4]
      exact hx₀ (evalJet4 0 f G.derivative)
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, hf, rfl⟩)))
    -- Form `C_0' := evalZ0Poly3 (evalX4 x_0 G) : (K[X])[X]`.
    let C₀' : (K[X])[X] := evalZ0Poly3 (evalX4 x₀ G)
    have hC₀'_ne : C₀' ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : (K[X])[X] => (p.coeff b₁).coeff i₀_lc) h0
      have hce : (C₀'.coeff b₁).coeff i₀_lc = lcX.eval x₀ := by
        have h1 : (C₀'.coeff b₁).coeff i₀_lc = (evalXZX x₀ ((G.coeff b₁).coeff i₀_lc)).eval 0 := by
          simp [C₀', evalZ0Poly3, evalX4, Polynomial.coeff_map]
        rw [h1, eval_zero_evalX_ZX]
      rw [hce, Polynomial.coeff_zero, Polynomial.coeff_zero] at hc
      exact hx₀ lcX (Finset.mem_insert_self _ _) hc
    have hC₀'_deg : C₀'.natDegree ≤ b₁ :=
      le_trans (evalZ0Poly3_natDegree_le _) (le_trans (evalX4_degY1_3_le x₀ G) (le_of_eq hGb1))
    have hC₀'_tot : degTot2 C₀' ≤ ℓ :=
      le_trans (evalZ0Poly3_degTot2_le _) (le_trans (evalX4_degTot3_le x₀ G) hGtot)
    -- Factor `C_0' = u_c * fs.prod` into irreducibles in `(K[X])[X]`.
    obtain ⟨u_c, fs, hu_c, hfs_irr, hC₀'_fac⟩ := ufd_exists_irred_factors C₀' hC₀'_ne
    have hfs_ne : ∀ g ∈ fs, g ≠ 0 := fun g hg => (hfs_irr g hg).ne_zero
    let fs_pos : List (K[X])[X] := fs.filter (fun g => decide (0 < g.natDegree))
    -- Degree sums over `fs_pos`.
    have hsum_deg : (fs_pos.map Polynomial.natDegree).sum ≤ b₁ := by
      have hsub : (fs_pos.map Polynomial.natDegree).sum ≤ (fs.map Polynomial.natDegree).sum :=
        list_filter_map_sum_le
          (fun g : (K[X])[X] => decide (0 < g.natDegree)) Polynomial.natDegree fs
      have hle := natDegree_list_prod_le u_c hu_c.ne_zero fs hfs_ne
      rw [← hC₀'_fac] at hle
      omega
    have hlen_pos : fs_pos.length ≤ b₁ := by
      have hle : fs_pos.length ≤ (fs_pos.map Polynomial.natDegree).sum := by
        have haux : ∀ l : List (K[X])[X], (∀ g ∈ l, 1 ≤ g.natDegree) →
            l.length ≤ (l.map Polynomial.natDegree).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t ih =>
            have ha := hl a (List.mem_cons_self ..)
            have ht := ih (fun g hg => hl g (List.mem_cons_of_mem a hg))
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
        exact haux fs_pos (fun g hg => of_decide_eq_true (List.mem_filter.mp hg).2)
      omega
    have hsum_tot : (fs_pos.map degTot2).sum ≤ ℓ := by
      have hsub : (fs_pos.map degTot2).sum ≤ (fs.map degTot2).sum :=
        list_filter_map_sum_le (fun g : (K[X])[X] => decide (0 < g.natDegree)) degTot2 fs
      have hle := degTot2_list_prod_le u_c hu_c.ne_zero fs hfs_ne
      rw [← hC₀'_fac] at hle
      omega
    -- Every `f ∈ S_reg` vanishes on some `g ∈ fs_pos`.
    have hcover : ∀ f ∈ S_reg, ∃ g ∈ fs_pos, eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g =
      0 := by
      intro f hf
      have hC₀'_f0 : eval2Y01 (f.eval x₀) (f.derivative.eval x₀) C₀' = 0 := by
        rw [eval2_y01_evalZ0Poly3, ← eval_evalJet4_eq_eval3_evalX4,
          (hS f (Finset.mem_filter.mp hf).1).2.2,
          Polynomial.eval_zero]
      have hC₀'_fder : eval2Y01 (f.eval x₀) (f.derivative.eval x₀) C₀'.derivative ≠ 0 := by
        rw [← evalZ0Poly3_derivative, eval2_y01_evalZ0Poly3]
        exact hU_ne f hf
      have hprod0 : eval2Y01Hom (f.eval x₀) (f.derivative.eval x₀) fs.prod = 0 := by
        have hmul0 : eval2Y01Hom (f.eval x₀) (f.derivative.eval x₀) u_c *
            eval2Y01Hom (f.eval x₀) (f.derivative.eval x₀) fs.prod = 0 := by
          rw [← map_mul, ← hC₀'_fac]; exact hC₀'_f0
        have hu_ev_ne : eval2Y01Hom (f.eval x₀) (f.derivative.eval x₀) u_c ≠ 0 :=
          (hu_c.map (eval2Y01Hom (f.eval x₀) (f.derivative.eval x₀))).ne_zero
        exact (mul_eq_zero.mp hmul0).resolve_left hu_ev_ne
      rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hprod0
      obtain ⟨g, hg_mem, hg_ev0⟩ := hprod0
      refine ⟨g, List.mem_filter.mpr ⟨hg_mem, decide_eq_true ?_⟩, hg_ev0⟩
      -- Show `0 < g.natDegree`: if `g.natDegree = 0`, then `g = C c` divides `C_0'`, hence
      -- `C_0'.derivative`, contradiction.
      by_contra hnotpos
      have hg0 : g.natDegree = 0 := by omega
      have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
      have hgdvd : g ∣ C₀' := by
        rw [hC₀'_fac]
        exact dvd_mul_of_dvd_right (List.dvd_prod hg_mem) u_c
      obtain ⟨q, hq⟩ := hgdvd
      have hder_eq : C₀'.derivative = g * q.derivative := by
        rw [hq, hgC, Polynomial.derivative_C_mul]
      have hder0 : eval2Y01 (f.eval x₀) (f.derivative.eval x₀) C₀'.derivative = 0 := by
        change eval2Y01Hom (f.eval x₀) (f.derivative.eval x₀) C₀'.derivative = 0
        rw [hder_eq, map_mul, hg_ev0, zero_mul]
      exact hC₀'_fder hder0
    -- Error-Set Slicing bound for each single irreducible `g ∈ fs_pos`.
    have hslice_g : ∀ g ∈ fs_pos,
        (S_reg.filter (fun f => eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g = 0)).card ≤
          1 + ((D.card - T) * (degTot2 g * BP + g.natDegree * TP - g.natDegree * BP)) /
            (T - Kdim + 1) := by
      intro g hg
      have hg_irr : Irreducible g := hfs_irr g (List.mem_filter.mp hg).1
      have hg_pos : 0 < g.natDegree := of_decide_eq_true (List.mem_filter.mp hg).2
      have hg_deg_le : g.natDegree ≤ degTot2 g := natDegree_le_degTot2 g
      let S_g := S_reg.filter (fun f => eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g = 0)
      change S_g.card ≤
        1 + ((D.card - T) * (degTot2 g * BP + g.natDegree * TP - g.natDegree * BP)) /
        (T - Kdim + 1)
      by_cases hcard1 : S_g.card ≤ 1
      · exact le_trans hcard1 (Nat.le_add_right 1 _)
      · push Not at hcard1
        have hne_Sg : S_g.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨f₀, hf₀⟩ := hne_Sg
        let S_rest := S_g.erase f₀
        have hrest_card : S_g.card = S_rest.card + 1 :=
          (Finset.card_erase_add_one hf₀).symm
        let E₀ : Finset K := D \ agreeSet D u f₀
        have hf₀_reg : f₀ ∈ S_reg := (Finset.mem_filter.mp hf₀).1
        have hf₀_S : f₀ ∈ S := (Finset.mem_filter.mp hf₀_reg).1
        have hE₀_card : E₀.card ≤ D.card - T := by
          have hsub : agreeSet D u f₀ ⊆ D := Finset.filter_subset _ D
          rw [Finset.card_sdiff_of_subset hsub]
          have := (hS f₀ hf₀_S).2.1
          omega
        let ry_g := degTot2 g * BP + g.natDegree * TP - g.natDegree * BP
        -- For every `x ∈ E_0`, `¬ (g ∣ P_x')`, so `Res_{y_1}(g, P_x') ≠ 0` has degree `≤ ry_g`.
        have hright : ∀ x ∈ E₀,
            (S_rest.filter (fun f => f.eval x = u x)).card ≤ ry_g := by
          intro x hx
          have hxD : x ∈ D := (Finset.mem_sdiff.mp hx).1
          have hxf₀ : f₀.eval x ≠ u x := by
            intro heq
            exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxD, heq⟩)
          let P_x : Poly3 K := ckEvalPoly1 G x₀ x (Polynomial.C (u x)) Kdim
          let P_x' : (K[X])[X] := evalZ0Poly3 P_x
          have hP_deg := ckEvalPoly1_deg_bounds G x₀ x (Polynomial.C (u x))
            (Kdim := Kdim) (a := 0) (ℓ := ℓ) (b₁ := b₁) (dy := 0) hK
            (le_of_eq hGz) hGtot (le_of_eq hGb1) hℓ_pos hb1_pos (by simp)
          have hP'_tot : degTot2 P_x' ≤ TP :=
            le_trans (evalZ0Poly3_degTot2_le P_x) hP_deg.2.1
          have hP'_deg : P_x'.natDegree ≤ BP :=
            le_trans (evalZ0Poly3_natDegree_le P_x) hP_deg.2.2
          have hP'_f₀_ne : eval2Y01 (f₀.eval x₀) (f₀.derivative.eval x₀) P_x' ≠ 0 := by
            rw [eval2_y01_evalZ0Poly3]
            have hev := ckEvalPoly1_eval_eq hchar G x₀ x 0 (Polynomial.C (u x)) f₀
              (hS f₀ hf₀_S).1 (hS f₀ hf₀_S).2.2 (hU_ne f₀ hf₀_reg)
            rw [hev, Polynomial.eval_C]
            exact mul_ne_zero (pow_ne_zero _ (hU_ne f₀ hf₀_reg)) (sub_ne_zero.mpr hxf₀)
          have hg_ndvd : ¬ (g ∣ P_x') := by
            intro hd
            obtain ⟨q, hq⟩ := hd
            apply hP'_f₀_ne
            change eval2Y01Hom (f₀.eval x₀) (f₀.derivative.eval x₀) P_x' = 0
            rw [hq, map_mul, eval2_y01Hom_apply, (Finset.mem_filter.mp hf₀).2, zero_mul]
          let R_x : K[X] := Polynomial.resultant g P_x' g.natDegree BP
          have hR_ne : R_x ≠ 0 :=
            resultant_ne_zero_of_irreducible_not_dvd hg_irr hg_pos hg_ndvd hP'_deg
          have hR_deg : R_x.natDegree ≤ ry_g := by
            have hshave := resultant_deg_shave_le (Polynomial.natDegree (R := K))
              natDegree_zero natDegree_one natDegree_add_le
              (fun p => le_of_eq (natDegree_neg p)) (fun _ _ => natDegree_mul_le)
              g P_x' g.natDegree BP (degTot2 g) TP
              (fun k hk => by
                by_cases h0 : g.coeff k = 0
                · simp [h0]; omega
                · exact degTot2_le_iff.mp le_rfl k (g.coeff k).natDegree
                    (Polynomial.leadingCoeff_ne_zero.mpr h0))
              (fun k hk => by
                by_cases h0 : P_x'.coeff k = 0
                · simp [h0]; omega
                · exact degTot2_le_iff.mp hP'_tot k (P_x'.coeff k).natDegree
                    (Polynomial.leadingCoeff_ne_zero.mpr h0))
            have hcomm : BP * degTot2 g + g.natDegree * TP = degTot2 g * BP + g.natDegree * TP := by
              ring
            dsimp only [R_x, ry_g]
            omega
          -- Map `S_rest.filter (f.eval x = u x)` injectively into `R_x.roots.toFinset`.
          let S_hit := S_rest.filter (fun f => f.eval x = u x)
          have hsub_reg : (S_hit : Set K[X]) ⊆ (S_reg : Set K[X]) := by
            intro f hf
            exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hf).1)).1
          have hinj_hit : Set.InjOn (fun f : K[X] => f.eval x₀) (S_hit : Set K[X]) :=
            hinj.mono hsub_reg
          have himg_sub : S_hit.image (fun f : K[X] => f.eval x₀) ⊆ R_x.roots.toFinset := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
            have hf_g : f ∈ S_g := Finset.mem_of_mem_erase (Finset.mem_filter.mp hf).1
            have hf_reg : f ∈ S_reg := (Finset.mem_filter.mp hf_g).1
            have hf_S : f ∈ S := (Finset.mem_filter.mp hf_reg).1
            have hfx : f.eval x = u x := (Finset.mem_filter.mp hf).2
            have hgf : (g.map (Polynomial.evalRingHom (f.eval x₀))).eval (f.derivative.eval x₀) =
              0 :=
              (Finset.mem_filter.mp hf_g).2
            have hPf : (P_x'.map (Polynomial.evalRingHom (f.eval x₀))).eval (f.derivative.eval x₀) =
              0 := by
              change eval2Y01 (f.eval x₀) (f.derivative.eval x₀) P_x' = 0
              rw [eval2_y01_evalZ0Poly3]
              have hev := ckEvalPoly1_eval_eq hchar G x₀ x 0 (Polynomial.C (u x)) f
                (hS f hf_S).1 (hS f hf_S).2.2 (hU_ne f hf_reg)
              rw [hev, Polynomial.eval_C, hfx, sub_self, mul_zero]
            exact resultant_map_eq_zero_of_common_root (Polynomial.evalRingHom (f.eval x₀))
              g P_x' le_rfl hP'_deg (Or.inl (Nat.ne_of_gt hg_pos)) hgf hPf
          calc S_hit.card
              = (S_hit.image (fun f : K[X] => f.eval x₀)).card :=
                (Finset.card_image_of_injOn hinj_hit).symm
            _ ≤ R_x.roots.toFinset.card := Finset.card_le_card himg_sub
            _ ≤ R_x.roots.card := Multiset.toFinset_card_le _
            _ ≤ R_x.natDegree := Polynomial.card_roots' _
            _ ≤ ry_g := hR_deg
        have hleft : ∀ f ∈ S_rest, T - Kdim + 1 ≤ (E₀.filter (fun x => f.eval x = u x)).card := by
          intro f hf
          have hne_f : f ≠ f₀ := (Finset.mem_erase.mp hf).1
          have hf_g : f ∈ S_g := Finset.mem_of_mem_erase hf
          have hf_S : f ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hf_g).1).1
          have hge := agreeSet_sdiff_card_ge D u hKT hne_f (hS f hf_S).1 (hS f₀ hf₀_S).1
            (hS f hf_S).2.1
          have heq_f : E₀.filter (fun x => f.eval x = u x) = agreeSet D u f ∩ E₀ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_inter, agreeSet, E₀, Finset.mem_sdiff]
            tauto
          rw [heq_f]; exact hge
        have hdc := double_count_card_mul_le S_rest E₀ (fun f x => f.eval x = u x) hleft hright
        have hdc' : S_rest.card * (T - Kdim + 1) ≤ (D.card - T) * ry_g :=
          le_trans hdc (Nat.mul_le_mul_right ry_g hE₀_card)
        have hdiv : S_rest.card ≤ ((D.card - T) * ry_g) / (T - Kdim + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hdc'
        dsimp only [ry_g] at hdiv
        omega
    -- Sum `hslice_g` across all `g ∈ fs_pos`.
    have hcard_cover : S_reg.card ≤
        (fs_pos.map fun g =>
          (S_reg.filter (fun f => eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g =
            0)).card).sum := by
      have hsub : S_reg ⊆ fs_pos.toFinset.biUnion (fun g =>
          S_reg.filter (fun f => eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g = 0)) := by
        intro f hf
        obtain ⟨g, hg, hgf⟩ := hcover f hf
        exact Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, Finset.mem_filter.mpr ⟨hf, hgf⟩⟩
      calc S_reg.card
          ≤ (fs_pos.toFinset.biUnion (fun g =>
              S_reg.filter (fun f => eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g = 0))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ g ∈ fs_pos.toFinset,
              (S_reg.filter (fun f => eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g = 0)).card :=
            Finset.card_biUnion_le
        _ ≤ (fs_pos.map fun g =>
              (S_reg.filter (fun f => eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g =
                0)).card).sum :=
            finset_toFinset_sum_le_list_sum fs_pos _
    have hsum_slice :
        (fs_pos.map fun g =>
          (S_reg.filter (fun f => eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g = 0)).card).sum ≤
        fs_pos.length +
          (fs_pos.map fun g =>
            ((D.card - T) * (degTot2 g * BP + g.natDegree * TP - g.natDegree * BP)) /
              (T - Kdim + 1)).sum := by
      have hle : ∀ l : List (K[X])[X], (∀ g ∈ l, g ∈ fs_pos) →
          (l.map fun g =>
            (S_reg.filter (fun f => eval2Y01 (f.eval x₀) (f.derivative.eval x₀) g = 0)).card).sum ≤
          l.length +
            (l.map fun g =>
              ((D.card - T) * (degTot2 g * BP + g.natDegree * TP - g.natDegree * BP)) /
                (T - Kdim + 1)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          have ha := hslice_g a (hl a (List.mem_cons_self ..))
          have ht := ih (fun g hg => hl g (List.mem_cons_of_mem a hg))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      exact hle fs_pos (fun _ h => h)
    have hdiv_sum := list_sum_div_le_div_sum fs_pos
      (fun g => (D.card - T) * (degTot2 g * BP + g.natDegree * TP - g.natDegree * BP))
      (T - Kdim + 1)
    have hry_sum :
        (fs_pos.map fun g =>
          (D.card - T) * (degTot2 g * BP + g.natDegree * TP - g.natDegree * BP)).sum ≤
        (D.card - T) * (ℓ * BP + b₁ * TP - b₁ * BP) := by
      have hpull : ∀ l : List (K[X])[X],
          (l.map fun g =>
            (D.card - T) * (degTot2 g * BP + g.natDegree * TP - g.natDegree * BP)).sum =
          (D.card - T) *
            (l.map fun g => degTot2 g * BP + g.natDegree * (TP - BP)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          rw [← mul_add]
          congr 1
          congr 1
          have h1 : a.natDegree * TP - a.natDegree * BP = a.natDegree * (TP - BP) :=
            (Nat.mul_sub_left_distrib a.natDegree TP BP).symm
          have h2 : a.natDegree * BP ≤ a.natDegree * TP := Nat.mul_le_mul_left _ hBP_le_TP
          omega
      rw [hpull fs_pos]
      have hsplit_sum :
          (fs_pos.map fun g => degTot2 g * BP + g.natDegree * (TP - BP)).sum =
          (fs_pos.map degTot2).sum * BP + (fs_pos.map Polynomial.natDegree).sum * (TP - BP) := by
        rw [list_map_add_sum, list_map_mul_const_sum, list_map_mul_const_sum]
      rw [hsplit_sum]
      refine Nat.mul_le_mul_left (D.card - T) ?_
      have h1 : (fs_pos.map degTot2).sum * BP ≤ ℓ * BP := Nat.mul_le_mul_right BP hsum_tot
      have h2 : (fs_pos.map Polynomial.natDegree).sum * (TP - BP) ≤ b₁ * (TP - BP) :=
        Nat.mul_le_mul_right (TP - BP) hsum_deg
      have h3 : b₁ * TP - b₁ * BP = b₁ * (TP - BP) :=
        (Nat.mul_sub_left_distrib b₁ TP BP).symm
      have h4 : b₁ * BP ≤ b₁ * TP := Nat.mul_le_mul_left b₁ hBP_le_TP
      omega
    have hdiv_mono :
        (fs_pos.map fun g =>
          (D.card - T) * (degTot2 g * BP + g.natDegree * TP - g.natDegree * BP)).sum /
            (T - Kdim + 1) ≤
        ((D.card - T) * (ℓ * BP + b₁ * TP - b₁ * BP)) / (T - Kdim + 1) :=
      Nat.div_le_div_right hry_sum
    omega
  dsimp only [TP, BP] at hreg_bound
  omega

/-! ## Section 5: Factor-Splitting Superadditivity and Theorem 4.5 -/

/-- Monotonicity of `ckTP1` and `ckBP1` in `(ℓ, b₁)`. -/
lemma ckTP1_mono {Kdim ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) : ckTP1 Kdim ℓ₁ ≤ ckTP1 Kdim ℓ₂ := by
  unfold ckTP1
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h 1)) 1

lemma ckBP1_mono {Kdim ℓ₁ ℓ₂ b₁ b₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (hb : b₁ ≤ b₂) :
    ckBP1 Kdim ℓ₁ b₁ ≤ ckBP1 Kdim ℓ₂ b₂ := by
  unfold ckBP1
  exact min_le_min (ckTP1_mono hℓ)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hb 1)) _)

/-- **Factor-splitting superadditivity for `r = 1` scalar list decoding:**
For any nonzero `Q : Poly4 K` with `degZ4 Q = 0`, `degTot4 Q <= L_0`, `degY1P4 Q <= B_1`,
`1 <= B_1 < K`, `CharGt K K`, `2 <= K <= T <= D.card`, every finite `S` of codewords
vanishing on `Q` obeys
`S.card <= 2 * B_1 * L_0 + ((D.card - T) * (L_0 * BP + B_1 * TP - B_1 * BP)) / (T - K + 1)`. -/
theorem card_vanish_Poly4_scalar_le
    (D : Finset K) (u : K → K) {Kdim T L₀ B₁ : ℕ}
    (hchar : CharGt K Kdim) (hK : 2 ≤ Kdim) (hKT : Kdim ≤ T) (hTD : T ≤ D.card)
    (hB1_pos : 1 ≤ B₁) (hB1_lt : B₁ < Kdim)
    (Q : Poly4 K) (hQ : Q ≠ 0) (hQz : degZ4 Q = 0)
    (hQtot : degTot4 Q ≤ L₀) (hQy1 : degY1P4 Q ≤ B₁)
    (S : Finset K[X])
    (hS : ∀ f ∈ S, f.natDegree < Kdim ∧ T ≤ (agreeSet D u f).card ∧ evalJet4 0 f Q = 0) :
    S.card ≤ 2 * B₁ * L₀ +
      ((D.card - T) * (L₀ * ckBP1 Kdim L₀ B₁ + B₁ * ckTP1 Kdim L₀ - B₁ * ckBP1 Kdim L₀ B₁)) /
        (T - Kdim + 1) := by
  classical
  -- Factor `Q = u_Q * fs.prod` into irreducibles in `Poly4 K = ((Poly1 K)[X][X])[X]` (UFD).
  obtain ⟨u_Q, fs, hu_Q, hfs_irr, hQ_fac⟩ := ufd_exists_irred_factors_poly4 Q hQ
  have hfs_ne : ∀ g ∈ fs, (g : Poly4 K) ≠ 0 := fun g hg => (hfs_irr g hg).ne_zero
  have hsum_tot : (fs.map (fun g : ((Poly1 K)[X][X])[X] => degTot4 g)).sum ≤ L₀ := by
    have h := degTot4_list_prod_le u_Q hu_Q.ne_zero fs hfs_ne
    rw [← hQ_fac] at h
    exact le_trans h hQtot
  have hsum_y1 : (fs.map (fun g : ((Poly1 K)[X][X])[X] => degY1P4 g)).sum ≤ B₁ := by
    have h := degY1_4_list_prod_le u_Q hu_Q.ne_zero fs hfs_ne
    rw [← hQ_fac] at h
    exact le_trans h hQy1
  -- Every `f ∈ S` vanishes on some `g ∈ fs`.
  have hcover : ∀ f ∈ S, ∃ g ∈ fs, evalJet4 0 f g = 0 := by
    intro f hf
    have hprod0 : evalJet4Hom 0 f fs.prod = 0 := by
      have hmul0 : evalJet4Hom 0 f u_Q * evalJet4Hom 0 f fs.prod = 0 := by
        rw [← map_mul, ← hQ_fac]; exact (hS f hf).2.2
      have hu_ne : evalJet4Hom 0 f u_Q ≠ 0 := (hu_Q.map (evalJet4Hom 0 f)).ne_zero
      exact (mul_eq_zero.mp hmul0).resolve_left hu_ne
    rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hprod0
    obtain ⟨g, hg_mem, hg_ev0⟩ := hprod0
    exact ⟨g, hg_mem, hg_ev0⟩
  let TP := ckTP1 Kdim L₀
  let BP := ckBP1 Kdim L₀ B₁
  have hBP_le_TP : BP ≤ TP := Nat.min_le_left _ _
  -- Bound each irreducible factor `g ∈ fs` uniformly.
  have hbound_g : ∀ g ∈ fs,
      (S.filter (fun f => evalJet4 0 f g = 0)).card ≤
        2 * B₁ * degTot4 g +
          ((D.card - T) * (degTot4 g * BP + degY1P4 g * (TP - BP))) / (T - Kdim + 1) := by
    intro g hg
    have hg_irr := hfs_irr g hg
    have hg_ne : (g : Poly4 K) ≠ 0 := hg_irr.ne_zero
    have hg_dvd : (g : Poly4 K) ∣ Q := by
      rw [hQ_fac]
      exact poly4_dvd_mul_list_prod hg
    have hg_z : degZ4 (g : Poly4 K) = 0 := degZ4_eq_zero_of_dvd hQ hQz hg_dvd
    have hg_tot_le : degTot4 (g : Poly4 K) ≤ L₀ := by
      have hmem : degTot4 (g : Poly4 K) ≤
        (fs.map (fun x : ((Poly1 K)[X][X])[X] => degTot4 x)).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
      exact le_trans hmem hsum_tot
    have hg_y1_le : degY1P4 (g : Poly4 K) ≤ B₁ := by
      have hmem : degY1P4 (g : Poly4 K) ≤
        (fs.map (fun x : ((Poly1 K)[X][X])[X] => degY1P4 x)).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
      exact le_trans hmem hsum_y1
    let S_g := S.filter (fun f => evalJet4 0 f g = 0)
    change S_g.card ≤ 2 * B₁ * degTot4 g +
      ((D.card - T) * (degTot4 g * BP + degY1P4 g * (TP - BP))) / (T - Kdim + 1)
    by_cases hgy0 : degY1P4 (g : Poly4 K) = 0
    · have hc := card_vanish_Poly4_order0_le g hg_ne hg_z hgy0 S_g
        (fun f hf => (Finset.mem_filter.mp hf).2)
      have h1 : degTot4 (g : Poly4 K) ≤ 2 * B₁ * degTot4 (g : Poly4 K) := by
        have : 1 ≤ 2 * B₁ := by omega
        calc degTot4 (g : Poly4 K) = 1 * degTot4 (g : Poly4 K) := (one_mul _).symm
          _ ≤ (2 * B₁) * degTot4 (g : Poly4 K) := Nat.mul_le_mul_right _ this
      exact le_trans hc (le_trans h1 (Nat.le_add_right _ _))
    · have hb_pos : 1 ≤ degY1P4 (g : Poly4 K) := Nat.pos_of_ne_zero hgy0
      have hb_lt : degY1P4 (g : Poly4 K) < Kdim := lt_of_le_of_lt hg_y1_le hB1_lt
      have hc := card_vanish_irred_order1_scalar_le D u hchar hK hKT hTD g hg_irr hg_z
        le_rfl rfl hb_pos hb_lt S_g
        (fun f hf => ⟨(hS f (Finset.mem_filter.mp hf).1).1,
          (hS f (Finset.mem_filter.mp hf).1).2.1, (Finset.mem_filter.mp hf).2⟩)
      have h1 : (2 * degY1P4 (g : Poly4 K) - 1) * degTot4 (g : Poly4 K) ≤
          2 * B₁ * degTot4 (g : Poly4 K) :=
        Nat.mul_le_mul_right _ (by omega)
      -- Show `r_y(ℓ_g, b_g) ≤ ℓ_g * BP + b_g * (TP - BP)`.
      set ℓ_g := degTot4 (g : Poly4 K)
      set b_g := degY1P4 (g : Poly4 K)
      set TP_g := ckTP1 Kdim ℓ_g
      set BP_g := ckBP1 Kdim ℓ_g b_g
      have hTP_le : TP_g ≤ TP := ckTP1_mono hg_tot_le
      have hBP_le : BP_g ≤ BP := ckBP1_mono hg_tot_le hg_y1_le
      have hBPg_le_TPg : BP_g ≤ TP_g := Nat.min_le_left _ _
      have hb_le_ℓg : b_g ≤ ℓ_g := degY1_4_le_degTot4 g
      have hry_le : ℓ_g * BP_g + b_g * TP_g - b_g * BP_g ≤ ℓ_g * BP + b_g * (TP - BP) := by
        have hrew1 : ℓ_g * BP_g + b_g * TP_g - b_g * BP_g =
            (ℓ_g - b_g) * BP_g + b_g * TP_g := by
          have ha : (ℓ_g - b_g) * BP_g + b_g * BP_g = ℓ_g * BP_g := by
            rw [← add_mul, Nat.sub_add_cancel hb_le_ℓg]
          have hb : b_g * BP_g ≤ b_g * TP_g := Nat.mul_le_mul_left _ hBPg_le_TPg
          omega
        have hrew2 : ℓ_g * BP + b_g * (TP - BP) = (ℓ_g - b_g) * BP + b_g * TP := by
          have ha : (ℓ_g - b_g) * BP + b_g * BP = ℓ_g * BP := by
            rw [← add_mul, Nat.sub_add_cancel hb_le_ℓg]
          have hb : b_g * (TP - BP) + b_g * BP = b_g * TP := by
            rw [← mul_add, Nat.sub_add_cancel hBP_le_TP]
          omega
        rw [hrew1, hrew2]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hBP_le) (Nat.mul_le_mul_left _ hTP_le)
      have hdiv_le := Nat.div_le_div_right (c := T - Kdim + 1)
        (Nat.mul_le_mul_left (D.card - T) hry_le)
      exact le_trans hc (Nat.add_le_add h1 hdiv_le)
  -- Sum over `fs`.
  have hcard_cover : S.card ≤
      (fs.map fun g : ((Poly1 K)[X][X])[X] => (S.filter (fun f => evalJet4 0 f g =
        0)).card).sum := by
    have hsub : S ⊆ fs.toFinset.biUnion (fun g => S.filter (fun f => evalJet4 0 f g = 0)) := by
      intro f hf
      obtain ⟨g, hg, hgf⟩ := hcover f hf
      exact Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, Finset.mem_filter.mpr ⟨hf, hgf⟩⟩
    calc S.card
        ≤ (fs.toFinset.biUnion (fun g => S.filter (fun f => evalJet4 0 f g = 0))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ g ∈ fs.toFinset, (S.filter (fun f => evalJet4 0 f g = 0)).card := Finset.card_biUnion_le
      _ ≤ (fs.map fun g : ((Poly1 K)[X][X])[X] => (S.filter (fun f => evalJet4 0 f g =
        0)).card).sum :=
          finset_toFinset_sum_le_list_sum fs _
  have hsum_bound :
      (fs.map fun g : ((Poly1 K)[X][X])[X] => (S.filter (fun f => evalJet4 0 f g = 0)).card).sum ≤
      (fs.map fun g : ((Poly1 K)[X][X])[X] => 2 * B₁ * degTot4 g).sum +
        (fs.map fun g : ((Poly1 K)[X][X])[X] =>
          ((D.card - T) * (degTot4 g * BP + degY1P4 g * (TP - BP))) / (T - Kdim + 1)).sum := by
    have hle : ∀ l : List ((Poly1 K)[X][X])[X], (∀ g ∈ l, g ∈ fs) →
        (l.map fun g => (S.filter (fun f => evalJet4 0 f g = 0)).card).sum ≤
        (l.map fun g => 2 * B₁ * degTot4 g).sum +
          (l.map fun g =>
            ((D.card - T) * (degTot4 g * BP + degY1P4 g * (TP - BP))) / (T - Kdim + 1)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha := hbound_g a (hl a (List.mem_cons_self ..))
        have ht := ih (fun g hg => hl g (List.mem_cons_of_mem a hg))
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hle fs (fun _ h => h)
  have hterm1 : (fs.map fun g : ((Poly1 K)[X][X])[X] => 2 * B₁ * degTot4 g).sum ≤ 2 * B₁ * L₀ := by
    rw [list_map_const_mul_sum fs (2 * B₁) degTot4]
    exact Nat.mul_le_mul_left _ hsum_tot
  have hdiv_sum := list_sum_div_le_div_sum fs
    (fun g : ((Poly1 K)[X][X])[X] => (D.card - T) * (degTot4 g * BP + degY1P4 g * (TP - BP)))
    (T - Kdim + 1)
  have hterm2_num :
      (fs.map fun g : ((Poly1 K)[X][X])[X] =>
        (D.card - T) * (degTot4 g * BP + degY1P4 g * (TP - BP))).sum ≤
      (D.card - T) * (L₀ * BP + B₁ * TP - B₁ * BP) := by
    rw [list_map_const_mul_sum fs (D.card - T),
      list_map_add_sum fs (fun g => degTot4 g * BP) (fun g => degY1P4 g * (TP - BP)),
      list_map_mul_const_sum, list_map_mul_const_sum]
    refine Nat.mul_le_mul_left (D.card - T) ?_
    have h1 : (fs.map degTot4).sum * BP ≤ L₀ * BP :=
      Nat.mul_le_mul_right BP hsum_tot
    have h2 : (fs.map degY1P4).sum * (TP - BP) ≤ B₁ * (TP - BP) :=
      Nat.mul_le_mul_right (TP - BP) hsum_y1
    have h3 : B₁ * TP - B₁ * BP = B₁ * (TP - BP) := (Nat.mul_sub_left_distrib B₁ TP BP).symm
    have h4 : B₁ * BP ≤ B₁ * TP := Nat.mul_le_mul_left B₁ hBP_le_TP
    omega
  have hterm2 := le_trans hdiv_sum (Nat.div_le_div_right hterm2_num)
  exact le_trans hcard_cover (le_trans hsum_bound (Nat.add_le_add hterm1 hterm2))

end ScalarBounds

section MainTheorem1

/-- Lifting `Poly4 F` along an injective field homomorphism preserves degree bounds. -/
lemma mapPoly4_deg_bounds {F E : Type*} [Field F] [Field E] (ι : F →+* E) (Q : Poly4 F) :
    degZ4 (mapPoly4 ι Q) ≤ degZ4 Q ∧
    degTot4 (mapPoly4 ι Q) ≤ degTot4 Q ∧
    degY1P4 (mapPoly4 ι Q) ≤ degY1P4 Q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [degZ4_le_iff]
    intro i₁ i₀ ix
    have h1 : (((mapPoly4 ι Q).coeff i₁).coeff i₀).coeff ix =
        (((Q.coeff i₁).coeff i₀).coeff ix).map ι := by
      simp [mapPoly4, Polynomial.coeff_map]
    rw [h1]
    exact le_trans Polynomial.natDegree_map_le (degZ4_le_iff.mp le_rfl i₁ i₀ ix)
  · rw [degTot4_le_iff]
    intro i₁ i₀ hne
    have hne' : (Q.coeff i₁).coeff i₀ ≠ 0 := by
      intro h0
      apply hne
      have h1 : ((mapPoly4 ι Q).coeff i₁).coeff i₀ =
          ((Q.coeff i₁).coeff i₀).map (mapPoly1 ι) := by
        simp [mapPoly4, Polynomial.coeff_map]; rfl
      rw [h1, h0, Polynomial.map_zero]
    exact degTot4_le_iff.mp le_rfl i₁ i₀ hne'
  · exact Polynomial.natDegree_map_le

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Theorem 4.5 and Remark 4.6 (Error-Set Slicing, Finset Form):**
Over ANY field `F` with `CharGt F K`, for any evaluation domain `D : Finset F`,
`2 <= K <= T <= D.card`, `1 <= m`, `1 <= B_1 < K`, and `GU_1` surplus
`D.card * gu1LocalRank K T m B_1 < gu1Dim K T m B_1`:
every finite subset `S` of `rsList D K T u` satisfies `S.card <= verRLErrset D.card K T m B_1`. -/
theorem rsList_finset_card_le_verR_errset
    (D : Finset F) (K T m B₁ : ℕ)
    (hchar : CharGt F K) (hK : 2 ≤ K) (hKT : K ≤ T) (hTD : T ≤ D.card)
    (hm : 1 ≤ m) (hB1_pos : 1 ≤ B₁) (hB1_lt : B₁ < K)
    (hsurplus : D.card * gu1LocalRank K T m B₁ < gu1Dim K T m B₁)
    (u : F → F) (S : Finset F[X]) (hS : ∀ f ∈ S, f ∈ rsList D K T u) :
    S.card ≤ verRLErrset D.card K T m B₁ := by
  classical
  have hmT : 1 ≤ m * T := by
    have hT1 : 1 ≤ T := by omega
    exact le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hm hT1)
  obtain ⟨Q, hQne, hQz, hQtot, hQy1, _, hQvan⟩ :=
    exists_gu1_scalar_interpolant D K T m B₁ hK hmT hsurplus u
  -- Lift to `E := AlgebraicClosure F` (which is infinite and preserves `CharGt`).
  let E := AlgebraicClosure F
  let ι : F →+* E := algebraMap F E
  have hι : Function.Injective ι := RingHom.injective ι
  have hcharE : CharGt E K := hchar.algebraicClosure
  let Q_E : Poly4 E := mapPoly4 ι Q
  have hQ_E_ne : Q_E ≠ 0 := fun h0 => hQne (mapPoly4_injective hι (by rw [map_zero]; exact h0))
  obtain ⟨hQEz, hQEtot, hQEy1⟩ := mapPoly4_deg_bounds ι Q
  have hQEz0 : degZ4 Q_E = 0 := Nat.eq_zero_of_le_zero (le_trans hQEz (le_of_eq hQz))
  let D_E : Finset E := D.image ι
  have hD_E_card : D_E.card = D.card := Finset.card_image_of_injective D hι
  let u_E : E → E := fun y =>
    if h : ∃ x ∈ D, ι x = y then ι (u (Classical.choose h)) else 0
  have hu_E_apply : ∀ x ∈ D, u_E (ι x) = ι (u x) := by
    intro x hx
    have hex : ∃ x' ∈ D, ι x' = ι x := ⟨x, hx, rfl⟩
    simp only [u_E, dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [hι hspec.2]
  let S_E : Finset E[X] := S.image (Polynomial.map ι)
  have hS_E_card : S_E.card = S.card :=
    Finset.card_image_of_injective S (Polynomial.map_injective ι hι)
  have hS_E : ∀ f' ∈ S_E,
      f'.natDegree < K ∧ T ≤ (agreeSet D_E u_E f').card ∧ evalJet4 0 f' Q_E = 0 := by
    intro f' hf'
    rcases Finset.mem_image.mp hf' with ⟨f, hf, rfl⟩
    have hfm := hS f hf
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hι]; exact hfm.1
    · have hsub : (agreeSet D u f).image ι ⊆ agreeSet D_E u_E (f.map ι) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
        have hfx : f.eval x = u x := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxD, rfl⟩, ?_⟩
        rw [Polynomial.eval_map, Polynomial.eval₂_hom, hfx, hu_E_apply x hxD]
      have hcard_img : ((agreeSet D u f).image ι).card = (agreeSet D u f).card :=
        Finset.card_image_of_injective _ hι
      exact le_trans hfm.2 (hcard_img ▸ Finset.card_le_card hsub)
    · have hvan := hQvan f hfm.1 hfm.2
      have hmap := map_evalJet4_eq ι 0 f Q
      rw [map_zero] at hmap
      rw [← hmap, hvan, Polynomial.map_zero]
  have hbound := card_vanish_Poly4_scalar_le D_E u_E hcharE hK hKT (hD_E_card ▸ hTD)
    hB1_pos hB1_lt Q_E hQ_E_ne hQEz0 (le_trans hQEtot hQtot) (le_trans hQEy1 hQy1) S_E hS_E
  rw [hS_E_card, hD_E_card] at hbound
  unfold verRLErrset verRRy
  exact le_trans hbound (Nat.add_le_add_left (div_le_cdiv _ _) _)

/-- **Theorem 4.5 (Order-1 Scalar List Bound, Finset Form):**
Every finite subset `S` of `rsList D K T u` satisfies `S.card <= verRL D.card K T m B_1`. -/
theorem rsList_finset_card_le_verR
    (D : Finset F) (K T m B₁ : ℕ)
    (hchar : CharGt F K) (hK : 2 ≤ K) (hKT : K ≤ T) (hTD : T ≤ D.card)
    (hm : 1 ≤ m) (hB1_pos : 1 ≤ B₁) (hB1_lt : B₁ < K)
    (hsurplus : D.card * gu1LocalRank K T m B₁ < gu1Dim K T m B₁)
    (u : F → F) (S : Finset F[X]) (hS : ∀ f ∈ S, f ∈ rsList D K T u) :
    S.card ≤ verRL D.card K T m B₁ :=
  le_trans (rsList_finset_card_le_verR_errset D K T m B₁ hchar hK hKT hTD hm hB1_pos hB1_lt
    hsurplus u S hS) (verR_L_errset_le_verR_L D.card K T m B₁)

/-- **Theorem 4.5 (Order-1 Scalar List Bound, Set.Finite and Set.ncard Form):**
Under the `GU_1` surplus condition and `CharGt F K`, `rsList D K T u` is finite and
satisfies `Set.ncard (rsList D K T u) <= verRLErrset D.card K T m B_1 <= verRL D.card K T m B_1`.
-/
theorem rsList_finite_and_ncard_le_verR
    (D : Finset F) (K T m B₁ : ℕ)
    (hchar : CharGt F K) (hK : 2 ≤ K) (hKT : K ≤ T) (hTD : T ≤ D.card)
    (hm : 1 ≤ m) (hB1_pos : 1 ≤ B₁) (hB1_lt : B₁ < K)
    (hsurplus : D.card * gu1LocalRank K T m B₁ < gu1Dim K T m B₁)
    (u : F → F) :
    (rsList D K T u).Finite ∧
    (rsList D K T u).ncard ≤ verRLErrset D.card K T m B₁ ∧
    (rsList D K T u).ncard ≤ verRL D.card K T m B₁ := by
  have hfin : (rsList D K T u).Finite := by
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (verRLErrset D.card K T m B₁ + 1)
    have hle := rsList_finset_card_le_verR_errset D K T m B₁ hchar hK hKT hTD hm hB1_pos hB1_lt
      hsurplus u S (fun f hf => hSsub hf)
    omega
  have hncard : (rsList D K T u).ncard ≤ verRLErrset D.card K T m B₁ := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact rsList_finset_card_le_verR_errset D K T m B₁ hchar hK hKT hTD hm hB1_pos hB1_lt
      hsurplus u hfin.toFinset (fun f hf => (Set.Finite.mem_toFinset hfin).mp hf)
  exact ⟨hfin, hncard, le_trans hncard (verR_L_errset_le_verR_L D.card K T m B₁)⟩

end MainTheorem1

end Papers.grand_capacity_rs
