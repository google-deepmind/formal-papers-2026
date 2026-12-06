module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.bhargava_ho_line2180_disproof.AdjugateInvariants
public import Papers.bhargava_ho_line2180_disproof.DerivA4

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mod-`p^2` Linear Expansion at Rank-1 Normal Form, Nodal Locus `Z_p`, and `SL_3(ZMod p) → SL_3(ℤ)`

This submodule establishes:
1. `derivA4_rank1_normalForm` and `a4Int_mod_p2_rank1_linear` at normal form
   `M_2 = diag(0, 0, u) + p E`.
2. The codimension-2 nodal locus `IsInNodalCodim2` (`Z_k`), exact formula
   `fourA2Int_on_nodalCodim2_normalForm` (`= u^2 * disc2x2 (M 0) (M 1)`), and the
   at-most-3 nodal lines bound `at_most_three_nodal_lines_of_fourA2Int_ne_zero`.
3. Constructive `SL_3(ZMod p) → SL_3(ℤ)` lifting (`exists_sl3_int_lift`) and
   `a4Int_on_nodalCodim2_mod_p_reasons` (`p^2 ∣ a4Int (M' + p • W)` on `Z_p`).
-/

public section

namespace Papers.bhargava_ho_line2180_disproof

open scoped BigOperators Matrix

private lemma inv_det_ne_zero {k : Type*} [Field k] {A : Matrix (Fin 3) (Fin 3) k}
    (h : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero h

private lemma mul_inv_of_det_ne_zero {k : Type*} [Field k] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) k} (h : A.det ≠ 0) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h)

private lemma inv_mul_of_det_ne_zero {k : Type*} [Field k] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) k} (h : A.det ≠ 0) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h)

/-! ### Section 3: Mod-`p^2` Linear Expansion at Rank-1 Normal Form & Nodal Locus `Z_p` -/

/-- Determinant of the `3 × 3` matrix formed by the upper-left `2 × 2` symmetric blocks of
`(E, A, B)`. -/
@[expose] def det3Block {R : Type*} [CommRing R] (E A B : Matrix (Fin 3) (Fin 3) R) : R :=
  (Matrix.of ![![E 0 0, E 0 1, E 1 1], ![A 0 0, A 0 1, A 1 1], ![B 0 0, B 0 1, B 1 1]]).det

/-- The apolar quadratic form `A(M_0, M_1)` controlling the mod-`p^2` linear term of `a4Int` at
rank-1 normal form `M_2 = diag(0, 0, u)`. -/
@[expose] def apolarForm {R : Type*} [CommRing R] (M : MatTriple R) : R :=
  let A00 := M 0 0 0; let A01 := M 0 0 1; let A11 := M 0 1 1
  let B00 := M 1 0 0; let B01 := M 1 0 1; let B11 := M 1 1 1
  let c1 := M 0 0 2; let e1 := M 0 1 2
  let c2 := M 1 0 2; let e2 := M 1 1 2
  let w0x := A11 * c1 - A01 * e1
  let w0y := -A01 * c1 + A00 * e1
  let w1x := A11 * c2 - A01 * e2 + B11 * c1 - B01 * e1
  let w1y := -A01 * c2 + A00 * e2 - B01 * c1 + B00 * e1
  let w2x := B11 * c2 - B01 * e2
  let w2y := -B01 * c2 + B00 * e2
  let d0 := A00 * A11 - A01 ^ 2
  let d1 := A00 * B11 + A11 * B00 - 2 * A01 * B01
  let d2 := B00 * B11 - B01 ^ 2
  d0 * (w1x * w2y - w1y * w2x) - d1 * (w0x * w2y - w0y * w2x) +
    d2 * (w0x * w1y - w0y * w1x)

/-- Discriminant of the pencil of upper-left `2 × 2` symmetric blocks `(A[:2,:2], B[:2,:2])`. -/
@[expose] def disc2x2 {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) : R :=
  (A 0 0 * B 1 1 + A 1 1 * B 0 0 - 2 * A 0 1 * B 0 1) ^ 2 -
    4 * (A 0 0 * A 1 1 - A 0 1 ^ 2) * (B 0 0 * B 1 1 - B 0 1 ^ 2)

/-- Ring-homomorphism naturality of `det3Block`. -/
theorem map_det3Block {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E A B : Matrix (Fin 3) (Fin 3) R) :
    f (det3Block E A B) = det3Block (E.map f) (A.map f) (B.map f) := by
  simp [det3Block, Matrix.det_fin_three, Matrix.map_apply]

/-- Ring-homomorphism naturality of `apolarForm`. -/
theorem map_apolarForm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : MatTriple R) :
    f (apolarForm M) = apolarForm (mapTriple f M) := by
  simp [apolarForm, mapTriple, Matrix.map_apply, map_ofNat]

/-- Ring-homomorphism naturality of `disc2x2`. -/
theorem map_disc2x2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B : Matrix (Fin 3) (Fin 3) R) : f (disc2x2 A B) = disc2x2 (A.map f) (B.map f) := by
  simp [disc2x2, Matrix.map_apply, map_ofNat]

private def rPermBlock : Equiv.Perm (Fin 6) := Equiv.swap (2 : Fin 6) 3

private def cPermBlock : Equiv.Perm (Fin 6) :=
  { toFun := ![2, 4, 5, 0, 1, 3]
    invFun := ![3, 4, 0, 5, 1, 2]
    left_inv := by decide
    right_inv := by decide }

private lemma sign_rPermBlock : Equiv.Perm.sign rPermBlock = -1 := by decide
private lemma sign_cPermBlock : Equiv.Perm.sign cPermBlock = 1 := by decide

private lemma mul_coeff_one' {R : Type*} [CommRing R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h1, Finset.sum_pair (by decide)]

private lemma block_det_coeff_one {R : Type*} [CommRing R]
    (P : Matrix (Fin 6) (Fin 6) (Polynomial R))
    (hcol0 : ∀ i : Fin 6, Polynomial.X ∣ P i 0)
    (hbot0 : ∀ i : Fin 3, Polynomial.X ^ 2 ∣ P ⟨i.1 + 3, by omega⟩ 0)
    (hbot12 : ∀ i : Fin 3, ∀ j : Fin 3, Polynomial.X ∣ P ⟨i.1 + 3, by omega⟩ ⟨j.1, by omega⟩) :
    P.det.coeff 1 =
      (P.submatrix (fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 6))
        (fun j : Fin 3 => (⟨j.1, by omega⟩ : Fin 6))).det.coeff 1 *
      (P.submatrix (fun i : Fin 3 => (⟨i.1 + 3, by omega⟩ : Fin 6))
        (fun j : Fin 3 => (⟨j.1 + 3, by omega⟩ : Fin 6))).det.coeff 0 := by
  let U : Matrix (Fin 3) (Fin 3) (Polynomial R) :=
    P.submatrix (fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 6))
      (fun j : Fin 3 => (⟨j.1, by omega⟩ : Fin 6))
  let D : Matrix (Fin 3) (Fin 3) (Polynomial R) :=
    P.submatrix (fun i : Fin 3 => (⟨i.1 + 3, by omega⟩ : Fin 6))
      (fun j : Fin 3 => (⟨j.1 + 3, by omega⟩ : Fin 6))
  have hX2_zero : ∀ p : Polynomial R, Polynomial.X ^ 2 ∣ p → p.coeff 1 = 0 := by
    rintro p ⟨q, rfl⟩
    simp [Polynomial.coeff_X_pow_mul']
  have hsplit : ∀ σ : Equiv.Perm (Fin 6),
      (∃ j : Fin 3, 3 ≤ (σ ⟨j.1, by omega⟩).1) →
      (Polynomial.lcoeff R 1) (Equiv.Perm.sign σ • ∏ j : Fin 6, P (σ j) j) = 0 := by
    intro σ ⟨j, hj⟩
    rw [Units.smul_def, map_zsmul]
    change (Equiv.Perm.sign σ : ℤ) • (∏ k : Fin 6, P (σ k) k).coeff 1 = 0
    suffices h : (∏ k : Fin 6, P (σ k) k).coeff 1 = 0 by rw [h, smul_zero]
    apply hX2_zero
    by_cases hj0 : (σ 0).1 ≥ 3
    · have hd := hbot0 ⟨(σ 0).1 - 3, by omega⟩
      have heq : (⟨(σ 0).1 - 3 + 3, by omega⟩ : Fin 6) = σ 0 := Fin.ext (by dsimp; omega)
      rw [heq] at hd
      exact dvd_trans hd (Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin 6)))
    · have hjne : (⟨j.1, by omega⟩ : Fin 6) ≠ 0 := fun h => by
        rw [h] at hj; omega
      have hd0 : Polynomial.X ∣ P (σ 0) 0 := hcol0 (σ 0)
      have hdj : Polynomial.X ∣ P (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ := by
        have h := hbot12 ⟨(σ ⟨j.1, by omega⟩).1 - 3, by omega⟩ j
        have heq : (⟨(σ ⟨j.1, by omega⟩).1 - 3 + 3, by omega⟩ : Fin 6) =
            σ ⟨j.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [heq] at h
      have hprod2 : Polynomial.X ^ 2 ∣
          P (σ 0) 0 * P (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ := by
        rw [sq]; exact mul_dvd_mul hd0 hdj
      have hsub : ({(0 : Fin 6), ⟨j.1, by omega⟩} : Finset (Fin 6)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hdvd_prod := Finset.prod_dvd_prod_of_subset _ _ (fun k => P (σ k) k) hsub
      rw [Finset.prod_pair hjne.symm] at hdvd_prod
      exact dvd_trans hprod2 hdvd_prod
  let isBlock (σ : Equiv.Perm (Fin 6)) : Prop := ∀ j : Fin 3, (σ ⟨j.1, by omega⟩).1 < 3
  let : DecidablePred isBlock := fun σ => inferInstance
  let blockFinset : Finset (Equiv.Perm (Fin 6)) := Finset.univ.filter isBlock
  change (Polynomial.lcoeff R 1) P.det = _
  rw [Matrix.det_apply, map_sum,
    ← Finset.sum_subset (Finset.filter_subset isBlock Finset.univ)]
  · -- Bijection between `blockFinset` and `Perm (Fin 3) × Perm (Fin 3)`
    let pairToPerm : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) → Equiv.Perm (Fin 6) :=
      fun ⟨τ1, τ2⟩ =>
        { toFun := fun k =>
            if h : k.1 < 3 then ⟨(τ1 ⟨k.1, h⟩).1, by omega⟩
            else ⟨(τ2 ⟨k.1 - 3, by omega⟩).1 + 3, by omega⟩
          invFun := fun k =>
            if h : k.1 < 3 then ⟨(τ1.symm ⟨k.1, h⟩).1, by omega⟩
            else ⟨(τ2.symm ⟨k.1 - 3, by omega⟩).1 + 3, by omega⟩
          left_inv := fun k => by
            by_cases h : k.1 < 3
            · simp [h]
            · have hge : ¬ (τ2 ⟨k.1 - 3, by omega⟩).1 + 3 < 3 := by omega
              simp [h, hge, Fin.ext_iff]; omega
          right_inv := fun k => by
            by_cases h : k.1 < 3
            · simp [h]
            · have hge : ¬ (τ2.symm ⟨k.1 - 3, by omega⟩).1 + 3 < 3 := by omega
              simp [h, hge, Fin.ext_iff]; omega }
    have hsign : ∀ p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
        Equiv.Perm.sign (pairToPerm p) = Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 := by
      rintro ⟨τ1, τ2⟩
      have hmul : pairToPerm (τ1, τ2) = pairToPerm (τ1, 1) * pairToPerm (1, τ2) := by
        ext k; simp only [Equiv.Perm.mul_apply, pairToPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one,
          id_eq]
        by_cases h : k.1 < 3
        · simp [h]
        · have hge : ¬ (τ2 ⟨k.1 - 3, by omega⟩).1 + 3 < 3 := by omega
          simp [h, hge]
      rw [hmul, map_mul]
      congr 1
      · let f1 : Fin 3 ↪ Fin 6 :=
          ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
        have h1 : pairToPerm (τ1, 1) = Equiv.Perm.extendDomain τ1
            (Equiv.ofInjective f1 f1.injective) := by
          ext k; by_cases h : k.1 < 3
          · have hmem : k ∈ Set.range f1 := ⟨⟨k.1, h⟩, Fin.ext rfl⟩
            have hsymm : (Equiv.ofInjective f1 f1.injective).symm ⟨k, hmem⟩ = ⟨k.1, h⟩ := by
              apply (Equiv.ofInjective f1 f1.injective).injective
              ext; rw [Equiv.apply_symm_apply]; rfl
            rw [Equiv.Perm.extendDomain_apply_subtype _ _ hmem, hsymm]
            simp only [pairToPerm, Equiv.coe_fn_mk, h, ↓reduceDIte]; rfl
          · have hnot : k ∉ Set.range f1 := by rintro ⟨i, hi⟩; exact h (by rw [← hi]; exact i.2)
            rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot]
            simp only [pairToPerm, Equiv.coe_fn_mk, h, ↓reduceDIte, Equiv.Perm.coe_one, id_eq]
            omega
        rw [h1, Equiv.Perm.sign_extendDomain]
      · let f2 : Fin 3 ↪ Fin 6 :=
          ⟨fun i => ⟨i.1 + 3, by omega⟩, fun a b h => Fin.ext (by simp at h; omega)⟩
        have h2 : pairToPerm (1, τ2) = Equiv.Perm.extendDomain τ2
            (Equiv.ofInjective f2 f2.injective) := by
          ext k; by_cases h : k.1 < 3
          · have hnot : k ∉ Set.range f2 := by
              rintro ⟨i, hi⟩
              have hv : i.1 + 3 = k.1 := congrArg Fin.val hi
              omega
            rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot]
            simp [pairToPerm, h]
          · have hmem : k ∈ Set.range f2 :=
              ⟨⟨k.1 - 3, by omega⟩, Fin.ext (by change (k.1 - 3) + 3 = k.1; omega)⟩
            have hsymm : (Equiv.ofInjective f2 f2.injective).symm ⟨k, hmem⟩ =
                ⟨k.1 - 3, by omega⟩ := by
              apply (Equiv.ofInjective f2 f2.injective).injective
              ext; rw [Equiv.apply_symm_apply]; change k.1 = (k.1 - 3) + 3; omega
            rw [Equiv.Perm.extendDomain_apply_subtype _ _ hmem, hsymm]
            simp only [pairToPerm, Equiv.coe_fn_mk, h, ↓reduceDIte]; rfl
        rw [h2, Equiv.Perm.sign_extendDomain]
    have hbij : ∑ σ ∈ blockFinset, (Equiv.Perm.sign σ • ∏ j : Fin 6, P (σ j) j) =
        U.det * D.det := by
      rw [Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => pairToPerm p) ?_ ?_ ?_ ?_
      · intro p _
        simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, isBlock]
        intro j; simp [pairToPerm, j.2]
      · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ heq
        ext i
        · have h := congrArg (fun σ => (σ ⟨i.1, by omega⟩).1) heq
          simpa [pairToPerm, i.2] using h
        · have h := congrArg (fun σ => (σ ⟨i.1 + 3, by omega⟩).1) heq
          have hge : ¬ i.1 + 3 < 3 := by omega
          simp only [pairToPerm, Equiv.coe_fn_mk, hge, ↓reduceDIte, Nat.add_sub_cancel,
            Fin.eta] at h
          change (a2 i).1 = (b2 i).1
          omega
      · intro σ hσ
        simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, isBlock] at hσ
        have hge3 : ∀ j : Fin 3, 3 ≤ (σ ⟨j.1 + 3, by omega⟩).1 := by
          intro j
          by_contra hlt
          push Not at hlt
          have hcard : (Finset.univ.image (fun i : Fin 3 =>
              (⟨(σ ⟨i.1, by omega⟩).1, hσ i⟩ : Fin 3))).card = 3 := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro a b hab
              have h1 : σ ⟨a.1, by omega⟩ = σ ⟨b.1, by omega⟩ := Fin.ext (by simpa using hab)
              have h2 := σ.injective h1
              exact Fin.ext (by simpa using h2)
          have hsurj := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hcard)
          have hmem : (⟨(σ ⟨j.1 + 3, by omega⟩).1, hlt⟩ : Fin 3) ∈
              Finset.univ.image (fun i : Fin 3 => (⟨(σ ⟨i.1, by omega⟩).1, hσ i⟩ : Fin 3)) := by
            rw [hsurj]; exact Finset.mem_univ _
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          have h1 : σ ⟨i.1, by omega⟩ = σ ⟨j.1 + 3, by omega⟩ := Fin.ext (by simpa using hi)
          have h2 := σ.injective h1
          have : i.1 = j.1 + 3 := by simpa using h2
          omega
        let f1 : Fin 3 → Fin 3 := fun i => ⟨(σ ⟨i.1, by omega⟩).1, hσ i⟩
        let f2 : Fin 3 → Fin 3 := fun i => ⟨(σ ⟨i.1 + 3, by omega⟩).1 - 3, by omega⟩
        have hf1 : Function.Bijective f1 := Finite.injective_iff_bijective.mp fun a b hab => by
          have h1 : σ ⟨a.1, by omega⟩ = σ ⟨b.1, by omega⟩ := Fin.ext (by simpa [f1] using hab)
          exact Fin.ext (by simpa using σ.injective h1)
        have hf2 : Function.Bijective f2 := Finite.injective_iff_bijective.mp fun a b hab => by
          have h1 : (σ ⟨a.1 + 3, by omega⟩).1 - 3 = (σ ⟨b.1 + 3, by omega⟩).1 - 3 := by
            simpa [f2] using hab
          have ha := hge3 a; have hb := hge3 b
          have h2 : σ ⟨a.1 + 3, by omega⟩ = σ ⟨b.1 + 3, by omega⟩ := Fin.ext (by omega)
          have h3 : a.1 + 3 = b.1 + 3 := by simpa using σ.injective h2
          exact Fin.ext (by omega)
        refine ⟨(Equiv.ofBijective f1 hf1, Equiv.ofBijective f2 hf2), Finset.mem_univ _, ?_⟩
        ext k
        by_cases hk : k.1 < 3
        · simp [pairToPerm, hk, f1]
        · have hge := hge3 ⟨k.1 - 3, by omega⟩
          have hkeq : (⟨k.1 - 3 + 3, by omega⟩ : Fin 6) = k := Fin.ext (by dsimp; omega)
          rw [hkeq] at hge
          simp only [pairToPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte, Equiv.ofBijective_apply, f2,
            hkeq]
          omega
      · rintro ⟨τ1, τ2⟩ _
        rw [hsign (τ1, τ2)]
        rw [Units.smul_def, Units.smul_def, Units.smul_def, Units.val_mul]
        rw [Fin.prod_univ_six, Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [pairToPerm, Equiv.coe_fn_mk, U, D, Matrix.submatrix_apply,
          zsmul_eq_mul, Int.cast_mul]
        norm_num
        ring
    rw [← map_sum, hbij]
    change (U.det * D.det).coeff 1 = _
    rw [mul_coeff_one']
    have hU0 : U.det.coeff 0 = 0 := by
      have hXdvd : Polynomial.X ∣ U.det := by
        rw [Matrix.det_apply]
        refine Finset.dvd_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
        refine dvd_mul_of_dvd_right ?_ _
        exact dvd_trans (hcol0 ⟨(σ 0).1, by omega⟩)
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin 3)))
      exact Polynomial.X_dvd_iff.mp hXdvd
    rw [hU0, zero_mul, zero_add]
  · intro σ _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlock] at hnot
    push Not at hnot
    exact hsplit σ hnot

/-- Exact closed-form directional derivative `derivA4 M W` at rank-1 normal form
`M 2 = diag(0, 0, u)`: `derivA4 M W = u^3 * apolarForm M * det3Block (W 2) (M 0) (M 1)`
identically over every commutative ring `R` and for every symmetric perturbation `W`. -/
theorem derivA4_rank1_normalForm {R : Type*} [CommRing R] {M W : MatTriple R} (u : R)
    (hM2 : M 2 = Matrix.diagonal ![0, 0, u]) :
    derivA4 M W = u ^ 3 * apolarForm M * det3Block (W 2) (M 0) (M 1) := by
  let MX : MatTriple (Polynomial R) :=
    fun i => (M i).map Polynomial.C + (Polynomial.X : Polynomial R) • (W i).map Polynomial.C
  let P : Matrix (Fin 6) (Fin 6) (Polynomial R) :=
    (adj6x6 MX).submatrix rPermBlock cPermBlock
  have hdet_eq : -(adj6x6 MX).det = P.det := by
    have hr : P = ((adj6x6 MX).submatrix rPermBlock id).submatrix id cPermBlock := rfl
    rw [hr, Matrix.det_permute', Matrix.det_permute, sign_rPermBlock, sign_cPermBlock]
    simp
  have hM2e : M 2 0 0 = 0 ∧ M 2 0 1 = 0 ∧ M 2 0 2 = 0 ∧ M 2 1 0 = 0 ∧ M 2 1 1 = 0 ∧
      M 2 1 2 = 0 ∧ M 2 2 0 = 0 ∧ M 2 2 1 = 0 ∧ M 2 2 2 = u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hM2]
  have hcol0 : ∀ i : Fin 6, Polynomial.X ∣ P i 0 := by
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [P, rPermBlock, cPermBlock, Equiv.coe_fn_mk, adj6x6, mulLinQuad, MX,
        Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e,
        map_zero, zero_add]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hbot0 : ∀ i : Fin 3, Polynomial.X ^ 2 ∣ P ⟨i.1 + 3, by omega⟩ 0 := by
    intro i
    match i with
    | 0 | 1 | 2 =>
      simp only [P, rPermBlock, cPermBlock, Equiv.coe_fn_mk, adj6x6, mulLinQuad, MX,
        Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e,
        map_zero, zero_add, sq]
      exact dvd_sub (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _))
        (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hbot12 : ∀ i : Fin 3, ∀ j : Fin 3, Polynomial.X ∣ P ⟨i.1 + 3, by omega⟩ ⟨j.1, by omega⟩ := by
    intro i j
    match j with
    | 0 => exact dvd_trans (by rw [sq]; exact dvd_mul_right _ _) (hbot0 i)
    | 1 | 2 =>
      match i with
      | 0 | 1 | 2 =>
        simp only [P, rPermBlock, cPermBlock, Equiv.coe_fn_mk, adj6x6, mulLinQuad, MX,
          Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e,
          map_zero, zero_add]
        exact dvd_sub
          (dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
            (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
          (dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
            (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  have hMX_eq : (fun i => (M i).map Polynomial.C +
      (Polynomial.X : Polynomial R) • (W i).map Polynomial.C) = MX := rfl
  rw [derivA4, a4Int, hMX_eq, hdet_eq, block_det_coeff_one P hcol0 hbot0 hbot12]
  have hU1 : (P.submatrix (fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 6))
      (fun j : Fin 3 => (⟨j.1, by omega⟩ : Fin 6))).det.coeff 1 =
      -(u ^ 3 * det3Block (W 2) (M 0) (M 1)) := by
    let U : Matrix (Fin 3) (Fin 3) (Polynomial R) :=
      P.submatrix (fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 6))
        (fun j : Fin 3 => (⟨j.1, by omega⟩ : Fin 6))
    have hc0 : ∀ i : Fin 3, (U i 0).coeff 0 = 0 := fun i =>
      Polynomial.X_dvd_iff.mp (hcol0 ⟨i.1, by omega⟩)
    have hdet1 : U.det.coeff 1 =
        (U 0 0).coeff 1 * ((U 1 1).coeff 0 * (U 2 2).coeff 0 -
          (U 1 2).coeff 0 * (U 2 1).coeff 0) -
        (U 1 0).coeff 1 * ((U 0 1).coeff 0 * (U 2 2).coeff 0 -
          (U 0 2).coeff 0 * (U 2 1).coeff 0) +
        (U 2 0).coeff 1 * ((U 0 1).coeff 0 * (U 1 2).coeff 0 -
          (U 0 2).coeff 0 * (U 1 1).coeff 0) := by
      rw [Matrix.det_fin_three]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, mul_coeff_one',
        Polynomial.mul_coeff_zero, hc0 0, hc0 1, hc0 2]
      ring
    have hU00 : (U 0 0).coeff 1 = u * W 2 1 1 := by
      change (adj6x6 MX 0 2).coeff 1 = _
      simp only [adj6x6, mulLinQuad, MX, Matrix.cons_val, Pi.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e, map_zero, zero_add]
      simp only [Polynomial.coeff_sub, mul_coeff_one', Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_mul_zero]
      simp only [Nat.one_ne_zero, ↓reduceIte]; ring
    have hU10 : (U 1 0).coeff 1 = u * W 2 0 0 := by
      change (adj6x6 MX 1 2).coeff 1 = _
      simp only [adj6x6, mulLinQuad, MX, Matrix.cons_val, Pi.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e, map_zero, zero_add]
      simp only [Polynomial.coeff_sub, mul_coeff_one', Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_mul_zero]
      simp only [Nat.one_ne_zero, ↓reduceIte]; ring
    have hU20 : (U 2 0).coeff 1 = -(u * W 2 0 1) := by
      change (adj6x6 MX 3 2).coeff 1 = _
      simp only [adj6x6, mulLinQuad, MX, Matrix.cons_val, Pi.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e, map_zero, zero_add]
      simp only [Polynomial.coeff_sub, mul_coeff_one', Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_mul_zero]
      simp only [Nat.one_ne_zero, ↓reduceIte]; ring
    have hU01 : (U 0 1).coeff 0 = u * M 0 1 1 := by
      change (adj6x6 MX 0 4).coeff 0 = _
      simp only [adj6x6, mulLinQuad, MX, Matrix.cons_val, Pi.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e, map_zero, zero_add,
        Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C,
        Polynomial.coeff_X_zero, ↓reduceIte]
      ring
    have hU11 : (U 1 1).coeff 0 = u * M 0 0 0 := by
      change (adj6x6 MX 1 4).coeff 0 = _
      simp only [adj6x6, mulLinQuad, MX, Matrix.cons_val, Pi.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e, map_zero, zero_add,
        Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C,
        Polynomial.coeff_X_zero, ↓reduceIte]
      ring
    have hU21 : (U 2 1).coeff 0 = -(u * M 0 0 1) := by
      change (adj6x6 MX 3 4).coeff 0 = _
      simp only [adj6x6, mulLinQuad, MX, Matrix.cons_val, Pi.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e, map_zero, zero_add,
        Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C,
        Polynomial.coeff_X_zero, ↓reduceIte]
      ring
    have hU02 : (U 0 2).coeff 0 = u * M 1 1 1 := by
      change (adj6x6 MX 0 5).coeff 0 = _
      simp only [adj6x6, mulLinQuad, MX, Matrix.cons_val, Pi.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e, map_zero, zero_add,
        Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C,
        Polynomial.coeff_X_zero, ↓reduceIte]
      ring
    have hU12 : (U 1 2).coeff 0 = u * M 1 0 0 := by
      change (adj6x6 MX 1 5).coeff 0 = _
      simp only [adj6x6, mulLinQuad, MX, Matrix.cons_val, Pi.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e, map_zero, zero_add,
        Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C,
        Polynomial.coeff_X_zero, ↓reduceIte]
      ring
    have hU22 : (U 2 2).coeff 0 = -(u * M 1 0 1) := by
      change (adj6x6 MX 3 5).coeff 0 = _
      simp only [adj6x6, mulLinQuad, MX, Matrix.cons_val, Pi.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM2e, map_zero, zero_add,
        Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C,
        Polynomial.coeff_X_zero, ↓reduceIte]
      ring
    change U.det.coeff 1 = _
    rw [hdet1, hU00, hU10, hU20, hU01, hU11, hU21, hU02, hU12, hU22]
    simp only [det3Block, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
    ring
  have hD0 : (P.submatrix (fun i : Fin 3 => (⟨i.1 + 3, by omega⟩ : Fin 6))
      (fun j : Fin 3 => (⟨j.1 + 3, by omega⟩ : Fin 6))).det.coeff 0 = -(apolarForm M) := by
    let D : Matrix (Fin 3) (Fin 3) (Polynomial R) :=
      P.submatrix (fun i : Fin 3 => (⟨i.1 + 3, by omega⟩ : Fin 6))
        (fun j : Fin 3 => (⟨j.1 + 3, by omega⟩ : Fin 6))
    have hEv : ∀ r c : Fin 6, (Polynomial.evalRingHom (0 : R)) (adj6x6 MX r c) = adj6x6 M r c := by
      intro r c
      have h1 : Polynomial.evalRingHom (0 : R) (adj6x6 MX r c) =
          adj6x6 (mapTriple (Polynomial.evalRingHom (0 : R)) MX) r c :=
        congrFun (congrFun (map_adj6x6 (Polynomial.evalRingHom (0 : R)) MX) r) c
      have h2 : mapTriple (Polynomial.evalRingHom (0 : R)) MX = M := by
        funext i; ext a b
        simp [mapTriple, MX]
      rw [h2] at h1; exact h1
    change D.det.coeff 0 = _
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom (0 : R)) D.det = _
    rw [RingHom.map_det]
    have hD_eq : (Polynomial.evalRingHom (0 : R)).mapMatrix D =
        Matrix.of ![![adj6x6 M 2 0, adj6x6 M 2 1, adj6x6 M 2 3],
                    ![adj6x6 M 4 0, adj6x6 M 4 1, adj6x6 M 4 3],
                    ![adj6x6 M 5 0, adj6x6 M 5 1, adj6x6 M 5 3]] := by
      ext i j
      match i, j with
      | 0, 0 => exact hEv 2 0
      | 0, 1 => exact hEv 2 1
      | 0, 2 => exact hEv 2 3
      | 1, 0 => exact hEv 4 0
      | 1, 1 => exact hEv 4 1
      | 1, 2 => exact hEv 4 3
      | 2, 0 => exact hEv 5 0
      | 2, 1 => exact hEv 5 1
      | 2, 2 => exact hEv 5 3
    rw [hD_eq, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val, adj6x6, mulLinQuad, Pi.sub_apply, apolarForm]
    ring
  rw [hU1, hD0]
  ring

/-- On any triple `M` with `(M 2).adjugate = 0`, `a4Int M = 0`. -/
theorem a4Int_eq_zero_of_adjugate_zero {R : Type*} [CommRing R] {M : MatTriple R}
    (hM : IsSymTriple M) (h2 : (M 2).adjugate = 0) : a4Int M = 0 := by
  have hcol : adj6x6 M *ᵥ ![0, 0, 1, 0, 0, 0] = 0 := by
    have h := adj6x6_mulVec_diag hM (![0, 0, 1] : Fin 3 → R)
    simp only [Matrix.cons_val, zero_smul, one_smul, zero_add, h2] at h
    rw [h]; ext i; fin_cases i <;> rfl
  have hcol2 : ∀ i : Fin 6, adj6x6 M i 2 = 0 := fun i => by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun hcol i
  rw [a4Int, Matrix.det_eq_zero_of_column_eq_zero 2 hcol2, neg_zero]

/-- **Exact Mod-`p^2` Linear Expansion at Rank-1 Normal Form**: for EVERY integer `p`, symmetric
triple `M : MatTriple ℤ`, symmetric `E : Matrix (Fin 3) (Fin 3) ℤ`, and `u : ℤ` with
`M 2 = diag(0, 0, u) + p • E`,
`a4Int M ≡ p * u^3 * apolarForm M * det3Block E (M 0) (M 1) [ZMOD p^2]` (exact `+1` coefficient). -/
theorem a4Int_mod_p2_rank1_linear (p u : ℤ) {M : MatTriple ℤ} (hM : IsSymTriple M)
    {E : Matrix (Fin 3) (Fin 3) ℤ} (hE : E.transpose = E)
    (hM2 : M 2 = Matrix.diagonal ![0, 0, u] + p • E) :
    a4Int M ≡ p * u ^ 3 * apolarForm M * det3Block E (M 0) (M 1) [ZMOD p ^ 2] := by
  let M0 : MatTriple ℤ := ![M 0, M 1, Matrix.diagonal ![0, 0, u]]
  let W : MatTriple ℤ := ![0, 0, E]
  have hM0sym : IsSymTriple M0 := fun i => by
    fin_cases i
    · exact hM 0
    · exact hM 1
    · simp [M0]
  have hWsym : IsSymTriple W := fun i => by
    fin_cases i <;> simp [W, hE]
  have hMeq : M = fun i => M0 i + p • W i := by
    funext i; fin_cases i
    · simp [M0, W]
    · simp [M0, W]
    · simpa [M0, W] using hM2
  have hM0adj : (M0 2).adjugate = 0 := by
    ext i j; simp only [M0, Matrix.cons_val, Matrix.adjugate_fin_three, Matrix.of_apply,
      Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp
  have h0 : a4Int M0 = 0 := a4Int_eq_zero_of_adjugate_zero hM0sym hM0adj
  have hder : derivA4 M0 W = u ^ 3 * apolarForm M * det3Block E (M 0) (M 1) := by
    simpa [M0, W, apolarForm] using derivA4_rank1_normalForm (M := M0) (W := W) u rfl
  have hmod := a4Int_add_smul_mod_sq M0 W p
  rw [← hMeq, h0, zero_add, hder] at hmod
  simpa [mul_assoc] using hmod

/-- The codimension-2 nodal locus `Z_k`: triples `M` over `k` admitting a nonzero vector `v`
such that the three vectors `M 0 *ᵥ v, M 1 *ᵥ v, M 2 *ᵥ v` lie in a 1-dimensional subspace. -/
@[expose] def IsInNodalCodim2 {k : Type*} [CommRing k] (M : MatTriple k) : Prop :=
  ∃ (v u : Fin 3 → k), v ≠ 0 ∧ ∀ i : Fin 3, ∃ c : k, M i *ᵥ v = c • u

/-- Equivalent hyperplane formulation of `IsInNodalCodim2` over a field `k`. -/
theorem isInNodalCodim2_iff_hyperplane {k : Type*} [Field k] {M : MatTriple k} :
    IsInNodalCodim2 M ↔
      ∃ (v h : Fin 3 → k), v ≠ 0 ∧ h ≠ 0 ∧
        ∀ a : Fin 3 → k, a ⬝ᵥ h = 0 →
          (a 0 • M 0 + a 1 • M 1 + a 2 • M 2) *ᵥ v = 0 := by
  constructor
  · rintro ⟨v, u, hv, hMu⟩
    choose c hc using hMu
    by_cases hc0 : c = 0
    · refine ⟨v, ![0, 0, 1], hv,
        fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 2), ?_⟩
      intro a _
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, hc, hc0]
    · refine ⟨v, c, hv, hc0, ?_⟩
      intro a ha
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hc, smul_smul, ← add_smul]
      have hdot : a 0 * c 0 + a 1 * c 1 + a 2 * c 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using ha
      rw [hdot, zero_smul]
  · rintro ⟨v, h, hv, hh, hkill⟩
    obtain ⟨r, hr⟩ : ∃ r : Fin 3, h r ≠ 0 := by
      by_contra hall; push Not at hall; exact hh (funext hall)
    let w0 : Fin 3 → k := Pi.single r (h r)⁻¹
    let u : Fin 3 → k := (w0 0 • M 0 + w0 1 • M 1 + w0 2 • M 2) *ᵥ v
    refine ⟨v, u, hv, fun i => ⟨h i, ?_⟩⟩
    let a : Fin 3 → k := Pi.single i 1 - h i • w0
    have ha : a ⬝ᵥ h = 0 := by
      simp only [a, w0, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
      rw [mul_assoc, inv_mul_cancel₀ hr, mul_one, sub_self]
    have hk := hkill a ha
    have heq : (a 0 • M 0 + a 1 • M 1 + a 2 • M 2) *ᵥ v = M i *ᵥ v - h i • u := by
      simp only [a, u, Pi.sub_apply, Pi.smul_apply, sub_smul, Matrix.add_mulVec,
        Matrix.sub_mulVec, Matrix.smul_mulVec, smul_add, smul_smul]
      fin_cases i <;> simp <;> abel
    rw [heq] at hk
    exact sub_eq_zero.mp hk

/-- `GL_3 × GL_3`-invariance of `IsInNodalCodim2`. -/
theorem isInNodalCodim2_sl3Act {k : Type*} [Field k] {g1 g2 : Matrix (Fin 3) (Fin 3) k}
    (hg2 : g2.det ≠ 0) {M : MatTriple k} (hZ : IsInNodalCodim2 M) :
    IsInNodalCodim2 (sl3Act g1 g2 M) := by
  obtain ⟨v, u, hv, hMu⟩ := hZ
  choose c hc using hMu
  let v' : Fin 3 → k := (g2.transpose)⁻¹ *ᵥ v
  have hg2t : g2.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hv' : v' ≠ 0 := fun h => hv (by
    have := congrArg (g2.transpose *ᵥ ·) h
    simpa [v', Matrix.mulVec_mulVec, mul_inv_of_det_ne_zero hg2t] using this)
  refine ⟨v', g2 *ᵥ u, hv', fun i => ⟨∑ r : Fin 3, g1 i r * c r, ?_⟩⟩
  have hgv : g2.transpose *ᵥ v' = v := by
    simp [v', Matrix.mulVec_mulVec, mul_inv_of_det_ne_zero hg2t]
  simp only [sl3Act, Matrix.sum_mulVec, Matrix.smul_mulVec]
  calc ∑ r : Fin 3, g1 i r • ((g2 * M r * g2.transpose) *ᵥ v')
      = ∑ r : Fin 3, g1 i r • (g2 *ᵥ (M r *ᵥ (g2.transpose *ᵥ v'))) := by
        simp [← Matrix.mulVec_mulVec]
    _ = ∑ r : Fin 3, (g1 i r * c r) • (g2 *ᵥ u) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hgv, hc r, Matrix.mulVec_smul, smul_smul]
    _ = (∑ r : Fin 3, g1 i r * c r) • (g2 *ᵥ u) := Finset.sum_smul.symm

/-- Normal form characterization of `IsInNodalCodim2` over a field `k`:
`IsInNodalCodim2 M ↔ ∃ g1 g2 ∈ SL_3(k)` such that `(sl3Act g1 g2 M) 0, 1` kill `e_2`. -/
theorem isInNodalCodim2_iff_exists_sl3_normalForm {k : Type*} [Field k] {M : MatTriple k} :
    IsInNodalCodim2 M ↔
      ∃ g1 g2 : Matrix (Fin 3) (Fin 3) k, g1.det = 1 ∧ g2.det = 1 ∧
        (sl3Act g1 g2 M 0) *ᵥ ![0, 0, 1] = 0 ∧ (sl3Act g1 g2 M 1) *ᵥ ![0, 0, 1] = 0 := by
  constructor
  · intro hZ
    rw [isInNodalCodim2_iff_hyperplane] at hZ
    obtain ⟨v, h, hv, hh, hkill⟩ := hZ
    obtain ⟨g1, hg1det, hg10, hg11⟩ := exists_sl3_first_two_rows_perp hh
    obtain ⟨g2, hg2det, hg2row⟩ := exists_sl3_row2 hv
    refine ⟨g1, g2, hg1det, hg2det, ?_, ?_⟩
    · have hgt : g2.transpose *ᵥ ![0, 0, 1] = v := by
        ext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← hg2row]
      calc sl3Act g1 g2 M 0 *ᵥ ![0, 0, 1]
          = g2 *ᵥ ((g1 0 0 • M 0 + g1 0 1 • M 1 + g1 0 2 • M 2) *ᵥ
              (g2.transpose *ᵥ ![0, 0, 1])) := by
            simp [sl3Act, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec,
              Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hgt, hkill (fun j => g1 0 j) hg10, Matrix.mulVec_zero]
    · have hgt : g2.transpose *ᵥ ![0, 0, 1] = v := by
        ext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← hg2row]
      calc sl3Act g1 g2 M 1 *ᵥ ![0, 0, 1]
          = g2 *ᵥ ((g1 1 0 • M 0 + g1 1 1 • M 1 + g1 1 2 • M 2) *ᵥ
              (g2.transpose *ᵥ ![0, 0, 1])) := by
            simp [sl3Act, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec,
              Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hgt, hkill (fun j => g1 1 j) hg11, Matrix.mulVec_zero]
  · rintro ⟨g1, g2, hg1det, hg2det, h0, h1⟩
    have hZ' : IsInNodalCodim2 (sl3Act g1 g2 M) := by
      refine ⟨![0, 0, 1], sl3Act g1 g2 M 2 *ᵥ ![0, 0, 1],
        fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 2), fun i => ?_⟩
      fin_cases i
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨0, by simp [h1]⟩
      · exact ⟨1, by simp⟩
    have hg1 : g1.det ≠ 0 := by rw [hg1det]; exact one_ne_zero
    have hg2 : g2.det ≠ 0 := by rw [hg2det]; exact one_ne_zero
    have hback : sl3Act g1⁻¹ g2⁻¹ (sl3Act g1 g2 M) = M := by
      rw [sl3Act_mul_assoc, inv_mul_of_det_ne_zero hg1, inv_mul_of_det_ne_zero hg2, sl3Act_one]
    rw [← hback]
    exact isInNodalCodim2_sl3Act (inv_det_ne_zero hg2) hZ'

/-- Exact value of `fourA2Int` on `Z_p` normal form: when `M` is symmetric and `M 0, M 1` have
zero third column, `fourA2Int M = (M 2 2 2)^2 * disc2x2 (M 0) (M 1)` over every `CommRing R`. -/
theorem fourA2Int_on_nodalCodim2_normalForm {R : Type*} [CommRing R] {M : MatTriple R}
    (hM : IsSymTriple M) (h0 : ∀ r : Fin 3, M 0 r 2 = 0) (h1 : ∀ r : Fin 3, M 1 r 2 = 0) :
    fourA2Int M = (M 2 2 2) ^ 2 * disc2x2 (M 0) (M 1) := by
  have h0r : ∀ c : Fin 3, M 0 2 c = 0 := fun c => (congrFun (congrFun (hM 0) c) 2).trans (h0 c)
  have h1r : ∀ c : Fin 3, M 1 2 c = 0 := fun c => (congrFun (congrFun (hM 1) c) 2).trans (h1 c)
  have hsym0 : M 0 1 0 = M 0 0 1 := congrFun (congrFun (hM 0) 0) 1
  have hsym1 : M 1 1 0 = M 1 0 1 := congrFun (congrFun (hM 1) 0) 1
  have hsym2 : M 2 1 0 = M 2 0 1 ∧ M 2 2 0 = M 2 0 2 ∧ M 2 2 1 = M 2 1 2 :=
    ⟨congrFun (congrFun (hM 2) 0) 1, congrFun (congrFun (hM 2) 0) 2,
     congrFun (congrFun (hM 2) 1) 2⟩
  have hzero0 : M 0 * adjPolar (M 1) (M 0) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, adjPolar, Matrix.sub_apply, Matrix.adjugate_fin_three,
      Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [h0 0, h0 1, h0 2, h1 0, h1 1, h1 2, h0r 0, h0r 1, h1r 0, h1r 1]
  have hzero1 : M 0 * adjPolar (M 1) (M 1) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, adjPolar, Matrix.sub_apply, Matrix.adjugate_fin_three,
      Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [h0 0, h0 1, h0 2, h1 0, h1 1, h1 2, h0r 0, h0r 1, h1r 0, h1r 1]
  have hs3 : fourA2Int M =
      (M 0 * adjPolar (M 1) (M 2) * M 0 * adjPolar (M 2) (M 1)).trace -
      (M 0 * adjPolar (M 1) (M 2) * M 1 * adjPolar (M 2) (M 0)).trace := by
    simp only [fourA2Int, s3Sum, hzero0, hzero1, zero_mul, Matrix.trace_zero]
    ring
  rw [hs3]
  have hP12 : adjPolar (M 1) (M 2) =
      Matrix.of ![![M 1 1 1 * M 2 2 2, -(M 1 0 1 * M 2 2 2), M 1 0 1 * M 2 1 2 - M 1 1 1 * M 2 0 2],
        ![-(M 1 0 1 * M 2 2 2), M 1 0 0 * M 2 2 2, M 1 0 1 * M 2 0 2 - M 1 0 0 * M 2 1 2],
        ![M 1 0 1 * M 2 1 2 - M 1 1 1 * M 2 0 2, M 1 0 1 * M 2 0 2 - M 1 0 0 * M 2 1 2,
          M 1 0 0 * M 2 1 1 + M 1 1 1 * M 2 0 0 - 2 * M 1 0 1 * M 2 0 1]] := by
    ext i j; simp only [adjPolar, Matrix.sub_apply, Matrix.adjugate_fin_three, Matrix.add_apply,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      simp [h1 0, h1 1, h1 2, h1r 0, h1r 1, hsym1, hsym2] <;> ring
  have hP20 : adjPolar (M 2) (M 0) =
      Matrix.of ![![M 0 1 1 * M 2 2 2, -(M 0 0 1 * M 2 2 2), M 0 0 1 * M 2 1 2 - M 0 1 1 * M 2 0 2],
        ![-(M 0 0 1 * M 2 2 2), M 0 0 0 * M 2 2 2, M 0 0 1 * M 2 0 2 - M 0 0 0 * M 2 1 2],
        ![M 0 0 1 * M 2 1 2 - M 0 1 1 * M 2 0 2, M 0 0 1 * M 2 0 2 - M 0 0 0 * M 2 1 2,
          M 0 0 0 * M 2 1 1 + M 0 1 1 * M 2 0 0 - 2 * M 0 0 1 * M 2 0 1]] := by
    ext i j; simp only [adjPolar, Matrix.sub_apply, Matrix.adjugate_fin_three, Matrix.add_apply,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      simp [h0 0, h0 1, h0 2, h0r 0, h0r 1, hsym0, hsym2] <;> ring
  have hP21 : adjPolar (M 2) (M 1) = adjPolar (M 1) (M 2) := by
    simp only [adjPolar, add_comm]; abel
  rw [hP21, hP12, hP20]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val, h0 0, h0 1, h0 2, h1 0, h1 1, h1 2, h0r 0, h0r 1, h1r 0, h1r 1,
    hsym0, hsym1, disc2x2, zero_mul, mul_zero, add_zero]
  ring

private lemma quadratic_at_most_two_proj_roots {k : Type*} [Field k] {q0 q1 q2 : k}
    (hdisc : q1 ^ 2 - 4 * q0 * q2 ≠ 0) {v : Fin 3 → Fin 2 → k}
    (hne : ∀ t : Fin 3, v t ≠ 0)
    (hroot : ∀ t : Fin 3, q0 * v t 0 ^ 2 + q1 * v t 0 * v t 1 + q2 * v t 1 ^ 2 = 0) :
    ∃ a b : Fin 3, a ≠ b ∧ ∃ c : k, v a = c • v b := by
  by_contra hall
  push Not at hall
  have htwo : ∀ a b : Fin 3, a ≠ b → v a 1 ≠ 0 → v b 1 ≠ 0 → v a 0 / v a 1 ≠ v b 0 / v b 1 := by
    intro a b hab ha1 hb1 heq
    apply hall a b hab (v a 1 / v b 1)
    ext j; match j with
    | 0 =>
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [ha1, hb1] at heq ⊢; linear_combination heq
    | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hb1]
  have h10 : ∀ a b : Fin 3, a ≠ b → ¬ (v a 1 = 0 ∧ v b 1 = 0) := by
    rintro a b hab ⟨ha1, hb1⟩
    have hb0 : v b 0 ≠ 0 := fun h => hne b (by ext j; fin_cases j <;> assumption)
    apply hall a b hab (v a 0 / v b 0)
    ext j; match j with
    | 0 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hb0]
    | 1 => simp [ha1, hb1]
  have hquad3 : ∀ r0 r1 r2 : k, r0 ≠ r1 → r0 ≠ r2 → r1 ≠ r2 →
      q0 * r0 ^ 2 + q1 * r0 + q2 = 0 →
      q0 * r1 ^ 2 + q1 * r1 + q2 = 0 →
      q0 * r2 ^ 2 + q1 * r2 + q2 = 0 → False := by
    intro r0 r1 r2 h01 h02 h12 e0 e1 e2
    have hdiff01 : (r0 - r1) * (q0 * (r0 + r1) + q1) = 0 := by linear_combination e0 - e1
    have hdiff02 : (r0 - r2) * (q0 * (r0 + r2) + q1) = 0 := by linear_combination e0 - e2
    have l1 : q0 * (r0 + r1) + q1 = 0 := (mul_eq_zero.mp hdiff01).resolve_left (sub_ne_zero.mpr h01)
    have l2 : q0 * (r0 + r2) + q1 = 0 := (mul_eq_zero.mp hdiff02).resolve_left (sub_ne_zero.mpr h02)
    have hq0 : q0 = 0 := by
      have h : q0 * (r1 - r2) = 0 := by linear_combination l1 - l2
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h12)
    rw [hq0, zero_mul, zero_add] at l1
    rw [hq0, l1] at hdisc
    simp at hdisc
  by_cases h0 : v 0 1 = 0
  · have hv00 : v 0 0 ≠ 0 := fun h => hne 0 (by ext j; fin_cases j <;> assumption)
    have hq0 : q0 = 0 := by
      have hr := hroot 0
      rw [h0, mul_zero, zero_pow (by decide), mul_zero, add_zero, add_zero] at hr
      exact (mul_eq_zero.mp hr).resolve_right (pow_ne_zero 2 hv00)
    have h1 : v 1 1 ≠ 0 := fun h => h10 0 1 (by decide) ⟨h0, h⟩
    have h2 : v 2 1 ≠ 0 := fun h => h10 0 2 (by decide) ⟨h0, h⟩
    have hr1 : q1 * (v 1 0 / v 1 1) + q2 = 0 := by
      have hr := hroot 1; rw [hq0, zero_mul, zero_add] at hr
      have hlin : q1 * v 1 0 + q2 * v 1 1 = 0 :=
        (mul_eq_zero.mp (show v 1 1 * (q1 * v 1 0 + q2 * v 1 1) = 0 by
          linear_combination hr)).resolve_left h1
      field_simp [h1]; linear_combination hlin
    have hr2 : q1 * (v 2 0 / v 2 1) + q2 = 0 := by
      have hr := hroot 2; rw [hq0, zero_mul, zero_add] at hr
      have hlin : q1 * v 2 0 + q2 * v 2 1 = 0 :=
        (mul_eq_zero.mp (show v 2 1 * (q1 * v 2 0 + q2 * v 2 1) = 0 by
          linear_combination hr)).resolve_left h2
      field_simp [h2]; linear_combination hlin
    have hq1 : q1 ≠ 0 := fun h => by rw [hq0, h] at hdisc; simp at hdisc
    have heq : v 1 0 / v 1 1 = v 2 0 / v 2 1 := by
      have h : q1 * (v 1 0 / v 1 1 - v 2 0 / v 2 1) = 0 := by linear_combination hr1 - hr2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq1)
    exact htwo 1 2 (by decide) h1 h2 heq
  by_cases h1 : v 1 1 = 0
  · have hv10 : v 1 0 ≠ 0 := fun h => hne 1 (by ext j; fin_cases j <;> assumption)
    have hq0 : q0 = 0 := by
      have hr := hroot 1
      rw [h1, mul_zero, zero_pow (by decide), mul_zero, add_zero, add_zero] at hr
      exact (mul_eq_zero.mp hr).resolve_right (pow_ne_zero 2 hv10)
    have h2 : v 2 1 ≠ 0 := fun h => h10 1 2 (by decide) ⟨h1, h⟩
    have hr0 : q1 * (v 0 0 / v 0 1) + q2 = 0 := by
      have hr := hroot 0; rw [hq0, zero_mul, zero_add] at hr
      have hlin : q1 * v 0 0 + q2 * v 0 1 = 0 :=
        (mul_eq_zero.mp (show v 0 1 * (q1 * v 0 0 + q2 * v 0 1) = 0 by
          linear_combination hr)).resolve_left h0
      field_simp [h0]; linear_combination hlin
    have hr2 : q1 * (v 2 0 / v 2 1) + q2 = 0 := by
      have hr := hroot 2; rw [hq0, zero_mul, zero_add] at hr
      have hlin : q1 * v 2 0 + q2 * v 2 1 = 0 :=
        (mul_eq_zero.mp (show v 2 1 * (q1 * v 2 0 + q2 * v 2 1) = 0 by
          linear_combination hr)).resolve_left h2
      field_simp [h2]; linear_combination hlin
    have hq1 : q1 ≠ 0 := fun h => by rw [hq0, h] at hdisc; simp at hdisc
    have heq : v 0 0 / v 0 1 = v 2 0 / v 2 1 := by
      have h : q1 * (v 0 0 / v 0 1 - v 2 0 / v 2 1) = 0 := by linear_combination hr0 - hr2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq1)
    exact htwo 0 2 (by decide) h0 h2 heq
  by_cases h2 : v 2 1 = 0
  · have hv20 : v 2 0 ≠ 0 := fun h => hne 2 (by ext j; fin_cases j <;> assumption)
    have hq0 : q0 = 0 := by
      have hr := hroot 2
      rw [h2, mul_zero, zero_pow (by decide), mul_zero, add_zero, add_zero] at hr
      exact (mul_eq_zero.mp hr).resolve_right (pow_ne_zero 2 hv20)
    have hr0 : q1 * (v 0 0 / v 0 1) + q2 = 0 := by
      have hr := hroot 0; rw [hq0, zero_mul, zero_add] at hr
      have hlin : q1 * v 0 0 + q2 * v 0 1 = 0 :=
        (mul_eq_zero.mp (show v 0 1 * (q1 * v 0 0 + q2 * v 0 1) = 0 by
          linear_combination hr)).resolve_left h0
      field_simp [h0]; linear_combination hlin
    have hr1 : q1 * (v 1 0 / v 1 1) + q2 = 0 := by
      have hr := hroot 1; rw [hq0, zero_mul, zero_add] at hr
      have hlin : q1 * v 1 0 + q2 * v 1 1 = 0 :=
        (mul_eq_zero.mp (show v 1 1 * (q1 * v 1 0 + q2 * v 1 1) = 0 by
          linear_combination hr)).resolve_left h1
      field_simp [h1]; linear_combination hlin
    have hq1 : q1 ≠ 0 := fun h => by rw [hq0, h] at hdisc; simp at hdisc
    have heq : v 0 0 / v 0 1 = v 1 0 / v 1 1 := by
      have h : q1 * (v 0 0 / v 0 1 - v 1 0 / v 1 1) = 0 := by linear_combination hr0 - hr1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq1)
    exact htwo 0 1 (by decide) h0 h1 heq
  · refine hquad3 (v 0 0 / v 0 1) (v 1 0 / v 1 1) (v 2 0 / v 2 1)
      (htwo 0 1 (by decide) h0 h1) (htwo 0 2 (by decide) h0 h2)
      (htwo 1 2 (by decide) h1 h2) ?_ ?_ ?_
    · have hr := hroot 0; field_simp [h0]; linear_combination hr
    · have hr := hroot 1; field_simp [h1]; linear_combination hr
    · have hr := hroot 2; field_simp [h2]; linear_combination hr

/-- **At-most-3 Nodal Lines Theorem**: over any field `k`, a symmetric triple `M'` in `Z_k` with
`fourA2Int M' ≠ 0` has at most 3 projective lines `[v]` where `M' 0 *ᵥ v, M' 1 *ᵥ v, M' 2 *ᵥ v`
are collinear. -/
theorem at_most_three_nodal_lines_of_fourA2Int_ne_zero {k : Type*} [Field k]
    {M' : MatTriple k} (hM' : IsSymTriple M') (h4a2 : fourA2Int M' ≠ 0)
    (hZ : IsInNodalCodim2 M') {v : Fin 4 → Fin 3 → k}
    (hvne : ∀ t : Fin 4, v t ≠ 0)
    (hcol : ∀ t : Fin 4, ∃ u : Fin 3 → k, ∀ i : Fin 3, ∃ c : k, M' i *ᵥ v t = c • u) :
    ∃ a b : Fin 4, a ≠ b ∧ ∃ c : k, v a = c • v b := by
  rw [isInNodalCodim2_iff_exists_sl3_normalForm] at hZ
  obtain ⟨g1, g2, hg1det, hg2det, hN0v, hN1v⟩ := hZ
  let N := sl3Act g1 g2 M'
  have hNsym : IsSymTriple N := isSymTriple_sl3Act g1 g2 hM'
  have hN0 : ∀ r : Fin 3, N 0 r 2 = 0 := fun r => by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hN0v r
  have hN1 : ∀ r : Fin 3, N 1 r 2 = 0 := fun r => by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hN1v r
  have hN0r : ∀ c : Fin 3, N 0 2 c = 0 := fun c => (congrFun (congrFun (hNsym 0) c) 2).trans (hN0 c)
  have hN1r : ∀ c : Fin 3, N 1 2 c = 0 := fun c => (congrFun (congrFun (hNsym 1) c) 2).trans (hN1 c)
  have hN4a2 : fourA2Int N ≠ 0 := by
    rw [fourA2Int_sl3Act g1 g2 hM', hg1det, hg2det]; simpa using h4a2
  rw [fourA2Int_on_nodalCodim2_normalForm hNsym hN0 hN1] at hN4a2
  have hu : N 2 2 2 ≠ 0 := fun h => hN4a2 (by simp [h])
  have hdisc : disc2x2 (N 0) (N 1) ≠ 0 := fun h => hN4a2 (by simp [h])
  let w : Fin 4 → Fin 3 → k := fun t => (g2.transpose)⁻¹ *ᵥ v t
  have hg2t : g2.transpose.det ≠ 0 := by rw [Matrix.det_transpose, hg2det]; exact one_ne_zero
  have hwne : ∀ t : Fin 4, w t ≠ 0 := fun t h => hvne t (by
    have := congrArg (g2.transpose *ᵥ ·) h
    simpa [w, Matrix.mulVec_mulVec, mul_inv_of_det_ne_zero hg2t] using this)
  have hwcol : ∀ t : Fin 4, ∃ u : Fin 3 → k, ∀ i : Fin 3, ∃ c : k, N i *ᵥ w t = c • u := by
    intro t
    obtain ⟨u, hu'⟩ := hcol t
    choose c hc using hu'
    refine ⟨g2 *ᵥ u, fun i => ⟨∑ r : Fin 3, g1 i r * c r, ?_⟩⟩
    have hgw : g2.transpose *ᵥ w t = v t := by
      simp [w, Matrix.mulVec_mulVec, mul_inv_of_det_ne_zero hg2t]
    simp only [N, sl3Act, Matrix.sum_mulVec, Matrix.smul_mulVec]
    calc ∑ r : Fin 3, g1 i r • ((g2 * M' r * g2.transpose) *ᵥ w t)
        = ∑ r : Fin 3, g1 i r • (g2 *ᵥ (M' r *ᵥ (g2.transpose *ᵥ w t))) := by
          simp [← Matrix.mulVec_mulVec]
      _ = ∑ r : Fin 3, (g1 i r * c r) • (g2 *ᵥ u) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hgw, hc r, Matrix.mulVec_smul, smul_smul]
      _ = (∑ r : Fin 3, g1 i r * c r) • (g2 *ᵥ u) := Finset.sum_smul.symm
  suffices h : ∃ a b : Fin 4, a ≠ b ∧ ∃ c : k, w a = c • w b by
    obtain ⟨a, b, hab, c, hwb⟩ := h
    refine ⟨a, b, hab, c, ?_⟩
    have := congrArg (g2.transpose *ᵥ ·) hwb
    simpa [w, Matrix.mulVec_mulVec, mul_inv_of_det_ne_zero hg2t, Matrix.mulVec_smul] using this
  -- Every w t either has (w t 0, w t 1) = (0, 0) OR satisfies Q(w t 0, w t 1) = 0 with unique w t 2
  let q0 : k := N 0 0 0 * N 1 0 1 - N 0 0 1 * N 1 0 0
  let q1 : k := N 0 0 0 * N 1 1 1 - N 0 1 1 * N 1 0 0
  let q2 : k := N 0 0 1 * N 1 1 1 - N 0 1 1 * N 1 0 1
  have hqdisc : q1 ^ 2 - 4 * q0 * q2 = disc2x2 (N 0) (N 1) := by
    simp only [q0, q1, q2, disc2x2]; ring
  have hsym0 : N 0 1 0 = N 0 0 1 := congrFun (congrFun (hNsym 0) 0) 1
  have hsym1 : N 1 1 0 = N 1 0 1 := congrFun (congrFun (hNsym 1) 0) 1
  have hsym2 : N 2 2 0 = N 2 0 2 ∧ N 2 2 1 = N 2 1 2 :=
    ⟨congrFun (congrFun (hNsym 2) 0) 2, congrFun (congrFun (hNsym 2) 1) 2⟩
  have hcaseB : ∀ t : Fin 4, (w t 0 ≠ 0 ∨ w t 1 ≠ 0) →
      (q0 * w t 0 ^ 2 + q1 * w t 0 * w t 1 + q2 * w t 1 ^ 2 = 0) ∧
      N 2 2 0 * w t 0 + N 2 2 1 * w t 1 + N 2 2 2 * w t 2 = 0 := by
    intro t hxy
    obtain ⟨u, hu'⟩ := hwcol t
    obtain ⟨c0, hc0⟩ := hu' 0
    obtain ⟨c1, hc1⟩ := hu' 1
    obtain ⟨c2, hc2⟩ := hu' 2
    have hdet2 : (N 0 *ᵥ w t) 0 * (N 1 *ᵥ w t) 1 - (N 0 *ᵥ w t) 1 * (N 1 *ᵥ w t) 0 = 0 := by
      rw [hc0, hc1]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hQ : q0 * w t 0 ^ 2 + q1 * w t 0 * w t 1 + q2 * w t 1 ^ 2 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN0 0, hN0 1, hN1 0, hN1 1,
        hsym0, hsym1, zero_mul, add_zero] at hdet2
      simp only [q0, q1, q2]; linear_combination hdet2
    have hnz01 : N 0 *ᵥ w t ≠ 0 ∨ N 1 *ᵥ w t ≠ 0 := by
      by_contra hboth; push Not at hboth
      have ha0 := congrFun hboth.1 0; have ha1 := congrFun hboth.1 1
      have hb0 := congrFun hboth.2 0; have hb1 := congrFun hboth.2 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN0 0, hN0 1, hN1 0, hN1 1,
        hsym0, hsym1, zero_mul, add_zero, Pi.zero_apply] at ha0 ha1 hb0 hb1
      have hdisc_zero : ∀ s : k, (s = w t 0 ∨ s = w t 1) → s ^ 2 * disc2x2 (N 0) (N 1) = 0 := by
        intro s hs
        rcases hs with rfl | rfl
        · have hdA : w t 0 * (N 0 0 0 * N 0 1 1 - N 0 0 1 ^ 2) = 0 := by
            linear_combination N 0 1 1 * ha0 - N 0 0 1 * ha1
          have hdB : w t 0 * (N 1 0 0 * N 1 1 1 - N 1 0 1 ^ 2) = 0 := by
            linear_combination N 1 1 1 * hb0 - N 1 0 1 * hb1
          have hdAB : w t 0 * (N 0 0 0 * N 1 1 1 + N 0 1 1 * N 1 0 0 -
              2 * N 0 0 1 * N 1 0 1) = 0 := by
            linear_combination N 1 1 1 * ha0 - N 1 0 1 * ha1 + N 0 1 1 * hb0 - N 0 0 1 * hb1
          have hcomb : (w t 0 * (N 0 0 0 * N 1 1 1 + N 0 1 1 * N 1 0 0 -
              2 * N 0 0 1 * N 1 0 1)) ^ 2 -
              4 * (w t 0 * (N 0 0 0 * N 0 1 1 - N 0 0 1 ^ 2)) *
                (w t 0 * (N 1 0 0 * N 1 1 1 - N 1 0 1 ^ 2)) = 0 := by
            rw [hdAB, hdA, hdB]; ring
          simp only [disc2x2]; linear_combination hcomb
        · have hdA : w t 1 * (N 0 0 0 * N 0 1 1 - N 0 0 1 ^ 2) = 0 := by
            linear_combination -N 0 0 1 * ha0 + N 0 0 0 * ha1
          have hdB : w t 1 * (N 1 0 0 * N 1 1 1 - N 1 0 1 ^ 2) = 0 := by
            linear_combination -N 1 0 1 * hb0 + N 1 0 0 * hb1
          have hdAB : w t 1 * (N 0 0 0 * N 1 1 1 + N 0 1 1 * N 1 0 0 -
              2 * N 0 0 1 * N 1 0 1) = 0 := by
            linear_combination -N 1 0 1 * ha0 + N 1 0 0 * ha1 - N 0 0 1 * hb0 + N 0 0 0 * hb1
          have hcomb : (w t 1 * (N 0 0 0 * N 1 1 1 + N 0 1 1 * N 1 0 0 -
              2 * N 0 0 1 * N 1 0 1)) ^ 2 -
              4 * (w t 1 * (N 0 0 0 * N 0 1 1 - N 0 0 1 ^ 2)) *
                (w t 1 * (N 1 0 0 * N 1 1 1 - N 1 0 1 ^ 2)) = 0 := by
            rw [hdAB, hdA, hdB]; ring
          simp only [disc2x2]; linear_combination hcomb
      rcases hxy with hx | hy
      · exact hdisc ((mul_eq_zero.mp (hdisc_zero _ (Or.inl rfl))).resolve_left (pow_ne_zero 2 hx))
      · exact hdisc ((mul_eq_zero.mp (hdisc_zero _ (Or.inr rfl))).resolve_left (pow_ne_zero 2 hy))
    have hu2 : u 2 = 0 := by
      rcases hnz01 with h0 | h1
      · have hc0ne : c0 ≠ 0 := fun h => h0 (by rw [hc0, h, zero_smul])
        have h2 : (N 0 *ᵥ w t) 2 = 0 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN0r 0, hN0r 1, hN0r 2]
        rw [hc0] at h2; exact (mul_eq_zero.mp h2).resolve_left hc0ne
      · have hc1ne : c1 ≠ 0 := fun h => h1 (by rw [hc1, h, zero_smul])
        have h2 : (N 1 *ᵥ w t) 2 = 0 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN1r 0, hN1r 1, hN1r 2]
        rw [hc1] at h2; exact (mul_eq_zero.mp h2).resolve_left hc1ne
    have hz : (N 2 *ᵥ w t) 2 = 0 := by rw [hc2]; simp [hu2]
    exact ⟨hQ, by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hz⟩
  -- Case split on whether at least 2 of w 0..3 have (w t 0, w t 1) = (0, 0)
  by_cases hA2 : ∃ a b : Fin 4, a ≠ b ∧ (w a 0 = 0 ∧ w a 1 = 0) ∧ (w b 0 = 0 ∧ w b 1 = 0)
  · obtain ⟨a, b, hab, ⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩ := hA2
    have hbz : w b 2 ≠ 0 := fun h => hwne b (by ext j; fin_cases j <;> assumption)
    refine ⟨a, b, hab, w a 2 / w b 2, ?_⟩
    ext j; match j with
    | 0 => simp [ha0, hb0]
    | 1 => simp [ha1, hb1]
    | 2 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hbz]
  -- Otherwise at least 3 of the 4 indices have (w t 0 ≠ 0 ∨ w t 1 ≠ 0)
  have hex3 : ∃ f : Fin 3 → Fin 4, Function.Injective f ∧
      ∀ s : Fin 3, w (f s) 0 ≠ 0 ∨ w (f s) 1 ≠ 0 := by
    by_cases h0 : w 0 0 = 0 ∧ w 0 1 = 0
    · refine ⟨![1, 2, 3], by decide, fun s => ?_⟩
      by_contra h; push Not at h
      exact hA2 ⟨0, ![1, 2, 3] s, by fin_cases s <;> decide, h0, h⟩
    by_cases h1 : w 1 0 = 0 ∧ w 1 1 = 0
    · refine ⟨![0, 2, 3], by decide, fun s => ?_⟩
      by_contra h; push Not at h
      exact hA2 ⟨1, ![0, 2, 3] s, by fin_cases s <;> decide, h1, h⟩
    by_cases h2 : w 2 0 = 0 ∧ w 2 1 = 0
    · refine ⟨![0, 1, 3], by decide, fun s => ?_⟩
      by_contra h; push Not at h
      exact hA2 ⟨2, ![0, 1, 3] s, by fin_cases s <;> decide, h2, h⟩
    · refine ⟨![0, 1, 2], by decide, fun s => ?_⟩
      match s with
      | 0 => exact not_and_or.mp h0
      | 1 => exact not_and_or.mp h1
      | 2 => exact not_and_or.mp h2
  obtain ⟨f, hfinj, hfB⟩ := hex3
  let v2 : Fin 3 → Fin 2 → k := fun s => ![w (f s) 0, w (f s) 1]
  have hv2ne : ∀ s : Fin 3, v2 s ≠ 0 := fun s h => by
    rcases hfB s with hx | hy
    · exact hx (by simpa [v2] using congrFun h 0)
    · exact hy (by simpa [v2] using congrFun h 1)
  have hv2root : ∀ s : Fin 3, q0 * v2 s 0 ^ 2 + q1 * v2 s 0 * v2 s 1 + q2 * v2 s 1 ^ 2 = 0 :=
    fun s => (hcaseB (f s) (hfB s)).1
  obtain ⟨a, b, hab, c, hc⟩ :=
    quadratic_at_most_two_proj_roots (hqdisc.symm ▸ hdisc) hv2ne hv2root
  refine ⟨f a, f b, fun h => hab (hfinj h), c, ?_⟩
  have h0 : w (f a) 0 = c * w (f b) 0 := by simpa [v2] using congrFun hc 0
  have h1 : w (f a) 1 = c * w (f b) 1 := by simpa [v2] using congrFun hc 1
  have hza := (hcaseB (f a) (hfB a)).2
  have hzb := (hcaseB (f b) (hfB b)).2
  have h2 : w (f a) 2 = c * w (f b) 2 := by
    have h : N 2 2 2 * (w (f a) 2 - c * w (f b) 2) = 0 := by
      rw [h0, h1] at hza; linear_combination hza - c * hzb
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hu)
  ext j; match j with
  | 0 => simp [h0]
  | 1 => simp [h1]
  | 2 => simp [h2]

/-! ### Section 4: Constructive `SL_3(ZMod p) → SL_3(ℤ)` Lift and `Z_p` Mod-`p` Reasons -/

private def liftDiag01 (u v : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![u * (2 - u * v), u * v - 1, 0],
    ![1 - u * v, v, 0],
    ![0, 0, 1]]

private def liftDiag12 (u v : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, 0, 0],
    ![0, u * (2 - u * v), u * v - 1],
    ![0, 1 - u * v, v]]

private lemma det_liftDiag01 (u v : ℤ) : (liftDiag01 u v).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [liftDiag01, Matrix.cons_val]; ring

private lemma det_liftDiag12 (u v : ℤ) : (liftDiag12 u v).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [liftDiag12, Matrix.cons_val]; ring

/-- Constructive surjectivity of `SL_3(ℤ) → SL_3(ZMod p)` for every prime `p`. -/
theorem exists_sl3_int_lift (p : ℕ) [Fact p.Prime] (A : Matrix (Fin 3) (Fin 3) (ZMod p))
    (hdet : A.det = 1) :
    ∃ G : Matrix (Fin 3) (Fin 3) ℤ, G.det = 1 ∧ G.map (Int.castRingHom (ZMod p)) = A := by
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hsurj : ∀ x : ZMod p, ∃ z : ℤ, f z = x := fun x => ⟨(x.val : ℤ), by simp [f]⟩
  have hlift_mul : ∀ (L R : Matrix (Fin 3) (Fin 3) ℤ) (B : Matrix (Fin 3) (Fin 3) (ZMod p)),
      L.det = 1 → R.det = 1 →
      (∃ G : Matrix (Fin 3) (Fin 3) ℤ, G.det = 1 ∧ G.map f = L.map f * B * R.map f) →
      ∃ G : Matrix (Fin 3) (Fin 3) ℤ, G.det = 1 ∧ G.map f = B := by
    intro L R B hL hR ⟨G, hG, hGmap⟩
    refine ⟨L.adjugate * G * R.adjugate, ?_, ?_⟩
    · simp [Matrix.det_mul, Matrix.det_adjugate, hL, hR, hG]
    · have hL' : L.adjugate.map f * L.map f = 1 := by
        rw [← Matrix.map_mul, Matrix.adjugate_mul, hL, one_smul]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hR' : R.map f * R.adjugate.map f = 1 := by
        rw [← Matrix.map_mul, Matrix.mul_adjugate, hR, one_smul]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [Matrix.map_mul, Matrix.map_mul, hGmap]
      calc L.adjugate.map f * (L.map f * B * R.map f) * R.adjugate.map f
          = (L.adjugate.map f * L.map f) * B * (R.map f * R.adjugate.map f) := by
            simp [Matrix.mul_assoc]
        _ = B := by rw [hL', hR', one_mul, mul_one]
  -- Step 1: get nonzero pivot at (0, 0)
  have hstep1 : ∃ L0 : Matrix (Fin 3) (Fin 3) ℤ, L0.det = 1 ∧ (L0.map f * A) 0 0 ≠ 0 := by
    by_cases h0 : A 0 0 ≠ 0
    · refine ⟨1, Matrix.det_one, ?_⟩
      simpa [Matrix.map_one] using h0
    by_cases h1 : A 1 0 ≠ 0
    · let S01 : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]]
      refine ⟨S01, by rw [Matrix.det_fin_three]; simp [S01], ?_⟩
      simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
      simpa [S01] using h1
    by_cases h2 : A 2 0 ≠ 0
    · let S02 : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]
      refine ⟨S02, by rw [Matrix.det_fin_three]; simp [S02], ?_⟩
      simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
      simpa [S02] using h2
    exfalso
    push Not at h0 h1 h2
    have hdz : A.det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by fin_cases i <;> assumption)
    rw [hdet] at hdz; exact one_ne_zero hdz
  obtain ⟨L0, hL0det, hB00⟩ := hstep1
  apply hlift_mul L0 1 A hL0det Matrix.det_one
  let B := L0.map f * A
  have hBdet : B.det = 1 := by
    rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hL0det, hdet]; simp
  rw [Matrix.map_one f (map_zero f) (map_one f), Matrix.mul_one]
  -- Step 2: clear column 0 and row 0
  obtain ⟨l1, hl1⟩ := hsurj (-(B 1 0 / B 0 0))
  obtain ⟨l2, hl2⟩ := hsurj (-(B 2 0 / B 0 0))
  obtain ⟨r1, hr1⟩ := hsurj (-(B 0 1 / B 0 0))
  obtain ⟨r2, hr2⟩ := hsurj (-(B 0 2 / B 0 0))
  let L1 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![l1, 1, 0], ![l2, 0, 1]]
  let R1 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, r1, r2], ![0, 1, 0], ![0, 0, 1]]
  have hL1det : L1.det = 1 := by rw [Matrix.det_fin_three]; simp [L1]
  have hR1det : R1.det = 1 := by rw [Matrix.det_fin_three]; simp [R1]
  apply hlift_mul L1 R1 B hL1det hR1det
  let C := L1.map f * B * R1.map f
  have hCdet : C.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← RingHom.map_det, hL1det, hR1det, hBdet]; simp
  have hB00' : B 0 0 ≠ 0 := hB00
  have hC01 : C 0 1 = 0 := by
    simp only [C, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp only [L1, R1, Matrix.cons_val, map_zero, map_one, hr1]
    field_simp [hB00']; ring
  have hC02 : C 0 2 = 0 := by
    simp only [C, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp only [L1, R1, Matrix.cons_val, map_zero, map_one, hr2]
    field_simp [hB00']; ring
  have hC10 : C 1 0 = 0 := by
    simp only [C, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp only [L1, R1, Matrix.cons_val, map_zero, map_one, hl1]
    field_simp [hB00']; ring
  have hC20 : C 2 0 = 0 := by
    simp only [C, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp only [L1, R1, Matrix.cons_val, map_zero, map_one, hl2]
    field_simp [hB00']; ring
  -- Step 3: pivot at (1, 1) in lower-right 2x2 block
  have hstep3 : ∃ L2 : Matrix (Fin 3) (Fin 3) ℤ, L2.det = 1 ∧
      L2 0 0 = 1 ∧ L2 0 1 = 0 ∧ L2 0 2 = 0 ∧ L2 1 0 = 0 ∧ L2 2 0 = 0 ∧
      (L2.map f * C) 1 1 ≠ 0 := by
    by_cases h11 : C 1 1 ≠ 0
    · exact ⟨1, Matrix.det_one, by simp, by simp, by simp, by simp, by simp, by simpa using h11⟩
    by_cases h21 : C 2 1 ≠ 0
    · let S12 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]]
      refine ⟨S12, by rw [Matrix.det_fin_three]; simp [S12],
        by simp [S12], by simp [S12], by simp [S12], by simp [S12], by simp [S12], ?_⟩
      simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
      simpa [S12] using h21
    exfalso
    push Not at h11 h21
    have hdz : C.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 1
      (fun i => by fin_cases i <;> assumption)
    rw [hCdet] at hdz; exact one_ne_zero hdz
  obtain ⟨L2, hL2det, hL200, hL201, hL202, hL210, hL220, hD11⟩ := hstep3
  apply hlift_mul L2 1 C hL2det Matrix.det_one
  let D := L2.map f * C
  have hDdet : D.det = 1 := by
    rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hL2det, hCdet]; simp
  rw [Matrix.map_one f (map_zero f) (map_one f), Matrix.mul_one]
  have hD01 : D 0 1 = 0 := by
    simp [D, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three, hL200, hL201, hL202, hC01]
  have hD02 : D 0 2 = 0 := by
    simp [D, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three, hL200, hL201, hL202, hC02]
  have hD10 : D 1 0 = 0 := by
    simp [D, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three, hL210, hC10, hC20]
  have hD20 : D 2 0 = 0 := by
    simp [D, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three, hL220, hC10, hC20]
  -- Step 4: clear (2, 1) and (1, 2) to diagonal matrix
  obtain ⟨l3, hl3⟩ := hsurj (-(D 2 1 / D 1 1))
  obtain ⟨r3, hr3⟩ := hsurj (-(D 1 2 / D 1 1))
  let L3 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, l3, 1]]
  let R3 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 1, r3], ![0, 0, 1]]
  have hL3det : L3.det = 1 := by rw [Matrix.det_fin_three]; simp [L3]
  have hR3det : R3.det = 1 := by rw [Matrix.det_fin_three]; simp [R3]
  apply hlift_mul L3 R3 D hL3det hR3det
  let E := L3.map f * D * R3.map f
  have hEdet : E.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← RingHom.map_det, hL3det, hR3det, hDdet]; simp
  have hD11' : D 1 1 ≠ 0 := hD11
  have hE01 : E 0 1 = 0 := by
    simp only [E, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp [L3, R3, hD01]
  have hE02 : E 0 2 = 0 := by
    simp only [E, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp [L3, R3, hD01, hD02]
  have hE10 : E 1 0 = 0 := by
    simp only [E, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp [L3, R3, hD10]
  have hE20 : E 2 0 = 0 := by
    simp only [E, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp [L3, R3, hD10, hD20]
  have hE12 : E 1 2 = 0 := by
    simp only [E, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp only [L3, R3, Matrix.cons_val, map_zero, map_one, hr3, hD10]
    field_simp [hD11']; ring
  have hE21 : E 2 1 = 0 := by
    simp only [E, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
    simp only [L3, R3, Matrix.cons_val, map_zero, map_one, hl3, hD10, hD20]
    field_simp [hD11']; ring
  have hprod : E 0 0 * E 1 1 * E 2 2 = 1 := by
    rw [Matrix.det_fin_three] at hEdet
    simpa [hE01, hE02, hE10, hE20, hE12, hE21, mul_assoc] using hEdet
  have hE00ne : E 0 0 ≠ 0 := fun h => (one_ne_zero (α := ZMod p)) (by simpa [h] using hprod.symm)
  obtain ⟨u1, hu1⟩ := hsurj (E 0 0)
  obtain ⟨v1, hv1⟩ := hsurj (E 0 0)⁻¹
  obtain ⟨u2, hu2⟩ := hsurj (E 0 0 * E 1 1)
  obtain ⟨v2, hv2⟩ := hsurj (E 2 2)
  refine ⟨liftDiag01 u1 v1 * liftDiag12 u2 v2, ?_, ?_⟩
  · rw [Matrix.det_mul, det_liftDiag01, det_liftDiag12, one_mul]
  · change (liftDiag01 u1 v1 * liftDiag12 u2 v2).map f = E
    ext i j
    rw [Matrix.map_mul, Matrix.mul_apply, Fin.sum_univ_three]
    have h1 : f u1 * f v1 = 1 := by rw [hu1, hv1, mul_inv_cancel₀ hE00ne]
    have h2 : f u2 * f v2 = 1 := by rw [hu2, hv2]; exact hprod
    simp only [Matrix.map_apply]
    match i, j with
    | 0, 0 =>
      simp only [liftDiag01, liftDiag12, Matrix.cons_val, map_mul, map_sub, map_ofNat, map_one,
        map_zero, h1]
      rw [hu1]; ring
    | 0, 1 =>
      simp only [liftDiag01, liftDiag12, Matrix.cons_val, map_mul, map_sub, map_ofNat, map_one,
        map_zero, h1, hE01]; ring
    | 0, 2 =>
      simp only [liftDiag01, liftDiag12, Matrix.cons_val, map_mul, map_sub, map_one,
        map_zero, h1, h2, hE02]; ring
    | 1, 0 =>
      simp only [liftDiag01, liftDiag12, Matrix.cons_val, map_mul, map_sub, map_one,
        map_zero, h1, hE10]; ring
    | 1, 1 =>
      simp only [liftDiag01, liftDiag12, Matrix.cons_val, map_mul, map_sub, map_ofNat, map_one,
        map_zero, h1, h2]
      rw [hv1, hu2]
      calc (1 - 1) * 0 + (E 0 0)⁻¹ * (E 0 0 * E 1 1 * (2 - 1)) + 0 * (1 - 1)
          = ((E 0 0)⁻¹ * E 0 0) * E 1 1 := by ring
        _ = E 1 1 := by rw [inv_mul_cancel₀ hE00ne, one_mul]
    | 1, 2 =>
      simp only [liftDiag01, liftDiag12, Matrix.cons_val, map_mul, map_sub, map_one,
        map_zero, h2, hE12]; ring
    | 2, 0 =>
      simp only [liftDiag01, liftDiag12, Matrix.cons_val, map_zero, hE20]; ring
    | 2, 1 =>
      simp only [liftDiag01, liftDiag12, Matrix.cons_val, map_mul, map_sub, map_one,
        map_zero, h2, hE21]; ring
    | 2, 2 =>
      simp only [liftDiag01, liftDiag12, Matrix.cons_val, map_one, map_zero, hv2]; ring

/-- **Every Triple in `Z_p` Has `p^2 ∣ a4Int (M' + p • W)` for All Symmetric Perturbations `W`**
(mod-`p` reasons for divisibility by `p^2`). -/
theorem a4Int_on_nodalCodim2_mod_p_reasons (p : ℕ) [Fact p.Prime]
    {M' W : MatTriple ℤ} (hM' : IsSymTriple M') (hW : IsSymTriple W)
    (hZ : IsInNodalCodim2 (mapTriple (Int.castRingHom (ZMod p)) M')) :
    ((p : ℤ) ^ 2) ∣ a4Int (fun i => M' i + (p : ℤ) • W i) := by
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  rw [isInNodalCodim2_iff_exists_sl3_normalForm] at hZ
  obtain ⟨g1p, g2p, hg1p, hg2p, h0p, h1p⟩ := hZ
  obtain ⟨g1, hg1det, hg1map⟩ := exists_sl3_int_lift p g1p hg1p
  obtain ⟨g2, hg2det, hg2map⟩ := exists_sl3_int_lift p g2p hg2p
  let MW : MatTriple ℤ := fun i => M' i + (p : ℤ) • W i
  have hMWsym : IsSymTriple MW := fun i => by
    simp only [MW, Matrix.transpose_add, Matrix.transpose_smul, hM' i, hW i]
  let N : MatTriple ℤ := sl3Act g1 g2 MW
  have hact : a4Int N = a4Int MW := by
    rw [a4Int_sl3Act g1 g2 hMWsym, hg1det, hg2det]; simp
  rw [← hact]
  have hNmap : mapTriple f N = sl3Act g1p g2p (mapTriple f M') := by
    funext i; ext r c
    have hp0 : f (p : ℤ) = 0 := by simp [f]
    simp only [N, MW, mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, smul_eq_mul, map_sum, map_mul,
      map_add, hp0, zero_mul, add_zero]
    simp_rw [show ∀ a b, f (g1 a b) = g1p a b from fun a b => by
        simpa [Matrix.map_apply] using congrFun (congrFun hg1map a) b,
      show ∀ a b, f (g2 a b) = g2p a b from fun a b => by
        simpa [Matrix.map_apply] using congrFun (congrFun hg2map a) b]
  have hdvd_col : ∀ k : Fin 2, ∀ r : Fin 3, (p : ℤ) ∣ N ⟨k.1, by omega⟩ r 2 := by
    intro k r
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h01 : mapTriple f N ⟨k.1, by omega⟩ *ᵥ ![0, 0, 1] = 0 := by
      rw [hNmap]; fin_cases k <;> assumption
    have hr := congrFun h01 r
    simpa [mapTriple, f, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hr
  have hentry : ∀ i j : Fin 6, i ≠ 2 → (j = 0 ∨ j = 1 ∨ j = 3) → (p : ℤ) ∣ adj6x6 N i j := by
    have hc00 : (p : ℤ) ∣ N 0 0 2 := hdvd_col 0 0
    have hc01 : (p : ℤ) ∣ N 0 1 2 := hdvd_col 0 1
    have hc02 : (p : ℤ) ∣ N 0 2 2 := hdvd_col 0 2
    have hc10 : (p : ℤ) ∣ N 1 0 2 := hdvd_col 1 0
    have hc11 : (p : ℤ) ∣ N 1 1 2 := hdvd_col 1 1
    have hc12 : (p : ℤ) ∣ N 1 2 2 := hdvd_col 1 2
    intro i j hi hj
    match i with
    | 0 =>
      rcases hj with rfl | rfl | rfl <;>
        simp only [adj6x6, mulLinQuad, Matrix.cons_val, Pi.sub_apply]
      · exact dvd_sub (dvd_mul_of_dvd_right hc02 _) (dvd_mul_of_dvd_right hc01 _)
      · exact dvd_sub (dvd_mul_of_dvd_right hc12 _) (dvd_mul_of_dvd_right hc11 _)
      · exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hc12 _) (dvd_mul_of_dvd_right hc02 _))
          (dvd_add (dvd_mul_of_dvd_right hc11 _) (dvd_mul_of_dvd_right hc01 _))
    | 1 =>
      rcases hj with rfl | rfl | rfl <;>
        simp only [adj6x6, mulLinQuad, Matrix.cons_val, Pi.sub_apply]
      · exact dvd_sub (dvd_mul_of_dvd_right hc02 _) (dvd_mul_of_dvd_right hc00 _)
      · exact dvd_sub (dvd_mul_of_dvd_right hc12 _) (dvd_mul_of_dvd_right hc10 _)
      · exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hc12 _) (dvd_mul_of_dvd_right hc02 _))
          (dvd_add (dvd_mul_of_dvd_right hc10 _) (dvd_mul_of_dvd_right hc00 _))
    | 2 => exact absurd rfl hi
    | 3 =>
      rcases hj with rfl | rfl | rfl <;>
        simp only [adj6x6, mulLinQuad, Matrix.cons_val, Pi.sub_apply]
      · exact dvd_sub (dvd_mul_of_dvd_right hc01 _) (dvd_mul_of_dvd_right hc02 _)
      · exact dvd_sub (dvd_mul_of_dvd_right hc11 _) (dvd_mul_of_dvd_right hc12 _)
      · exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hc11 _) (dvd_mul_of_dvd_right hc01 _))
          (dvd_add (dvd_mul_of_dvd_right hc12 _) (dvd_mul_of_dvd_right hc02 _))
    | 4 =>
      rcases hj with rfl | rfl | rfl <;>
        simp only [adj6x6, mulLinQuad, Matrix.cons_val, Pi.sub_apply]
      · exact dvd_sub (dvd_mul_of_dvd_right hc01 _) (dvd_mul_of_dvd_right hc00 _)
      · exact dvd_sub (dvd_mul_of_dvd_right hc11 _) (dvd_mul_of_dvd_right hc10 _)
      · exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hc11 _) (dvd_mul_of_dvd_right hc01 _))
          (dvd_add (dvd_mul_of_dvd_right hc10 _) (dvd_mul_of_dvd_right hc00 _))
    | 5 =>
      rcases hj with rfl | rfl | rfl <;>
        simp only [adj6x6, mulLinQuad, Matrix.cons_val, Pi.sub_apply]
      · exact dvd_sub (dvd_mul_of_dvd_right hc00 _) (dvd_mul_of_dvd_right hc01 _)
      · exact dvd_sub (dvd_mul_of_dvd_right hc10 _) (dvd_mul_of_dvd_right hc11 _)
      · exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hc10 _) (dvd_mul_of_dvd_right hc00 _))
          (dvd_add (dvd_mul_of_dvd_right hc11 _) (dvd_mul_of_dvd_right hc01 _))
  rw [a4Int, dvd_neg, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  have hpig : ∃ j1 j2 : Fin 6, j1 ≠ j2 ∧ (j1 = 0 ∨ j1 = 1 ∨ j1 = 3) ∧
      (j2 = 0 ∨ j2 = 1 ∨ j2 = 3) ∧ σ j1 ≠ 2 ∧ σ j2 ≠ 2 := by
    by_cases h0 : σ 0 = 2
    · exact ⟨1, 3, by decide, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        fun h => by have := σ.injective (h.trans h0.symm); exact absurd this (by decide),
        fun h => by have := σ.injective (h.trans h0.symm); exact absurd this (by decide)⟩
    by_cases h1 : σ 1 = 2
    · exact ⟨0, 3, by decide, Or.inl rfl, Or.inr (Or.inr rfl), h0,
        fun h => by have := σ.injective (h.trans h1.symm); exact absurd this (by decide)⟩
    · exact ⟨0, 1, by decide, Or.inl rfl, Or.inr (Or.inl rfl), h0, h1⟩
  obtain ⟨j1, j2, hne, hj1, hj2, hs1, hs2⟩ := hpig
  have hd1 : (p : ℤ) ∣ adj6x6 N (σ j1) j1 := hentry (σ j1) j1 hs1 hj1
  have hd2 : (p : ℤ) ∣ adj6x6 N (σ j2) j2 := hentry (σ j2) j2 hs2 hj2
  have hprod2 : (p : ℤ) ^ 2 ∣ adj6x6 N (σ j1) j1 * adj6x6 N (σ j2) j2 := by
    rw [sq]; exact mul_dvd_mul hd1 hd2
  have hsub := Finset.prod_dvd_prod_of_subset ({j1, j2} : Finset (Fin 6)) Finset.univ
    (fun j => adj6x6 N (σ j) j) (Finset.subset_univ _)
  rw [Finset.prod_pair hne] at hsub
  exact dvd_trans hprod2 hsub


end Papers.bhargava_ho_line2180_disproof

end
