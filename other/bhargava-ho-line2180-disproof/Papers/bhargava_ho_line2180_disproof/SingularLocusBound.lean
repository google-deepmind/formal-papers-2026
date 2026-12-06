module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Papers.bhargava_ho_line2180_disproof.NodalAndRank1Bounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Finite-Field Cardinality Bound for the Singular Locus `Σ_p`

This submodule proves the 10-point Vandermonde and polarized-adjugate Cayley-Hamilton bound
(Piece 5) and combines Pieces 1 through 5 into the unconditional singular locus cardinality
bounds `card_a4_sing_le_twelve` (`≤ 12 * p^16`) and `card_a4_sing_le` (`≤ 14 * p^16`) for
every prime `p ≥ 5`.
-/

namespace Papers.bhargava_ho_line2180_disproof

public section

open scoped BigOperators Matrix

private lemma inv_det_ne_zero' {k : Type*} [Field k] {A : Matrix (Fin 3) (Fin 3) k}
    (h : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero h

private lemma mul_inv_of_det_ne_zero' {k : Type*} [Field k] {A : Matrix (Fin 3) (Fin 3) k}
    (h : A.det ≠ 0) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h)

private lemma inv_mul_of_det_ne_zero' {k : Type*} [Field k] {A : Matrix (Fin 3) (Fin 3) k}
    (h : A.det ≠ 0) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h)

private lemma card_subtype_le_of_cover_finset {α β : Type*} [Fintype α]
    {P : α → Prop} [DecidablePred P] (S : Finset β)
    (Q : β → α → Prop) [∀ b, DecidablePred (Q b)] (B : ℕ)
    (hcover : ∀ a, P a → ∃ b ∈ S, Q b a)
    (hbound : ∀ b ∈ S, Fintype.card {a : α // Q b a} ≤ B) :
    Fintype.card {a : α // P a} ≤ S.card * B := by
  classical
  rw [Fintype.card_subtype]
  have hsub : Finset.univ.filter P ⊆ S.biUnion (fun b => Finset.univ.filter (Q b)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨b, hbS, hQ⟩ := hcover a ha.2
    exact Finset.mem_biUnion.mpr ⟨b, hbS, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hQ⟩⟩
  calc (Finset.univ.filter P).card
      ≤ (S.biUnion (fun b => Finset.univ.filter (Q b))).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ S, (Finset.univ.filter (Q b)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ S, B := Finset.sum_le_sum fun b hb => by
        simpa [Fintype.card_subtype] using hbound b hb
    _ = S.card * B := by simp

private lemma card_subtype_le_of_imp {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    Fintype.card {a : α // P a} ≤ Fintype.card {a : α // Q a} := by
  refine Fintype.card_le_of_injective (fun x => ⟨x.1, h x.1 x.2⟩) ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hxy
  exact Subtype.ext (Subtype.mk.inj hxy)

private lemma card_subtype_or_le {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] :
    Fintype.card {a : α // P a ∨ Q a} ≤
      Fintype.card {a : α // P a} + Fintype.card {a : α // Q a} := by
  classical
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, Finset.filter_or]
  exact Finset.card_union_le _ _

private lemma card_symTriple_sl3Act_eq {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {g1 g2 : Matrix (Fin 3) (Fin 3) k} (hg1 : g1.det ≠ 0) (hg2 : g2.det ≠ 0)
    (Q : SymTriple k → Prop) [DecidablePred Q]
    [DecidablePred (fun M : SymTriple k => Q (symTripleActEquiv hg1 hg2 M))] :
    Fintype.card {M : SymTriple k // Q (symTripleActEquiv hg1 hg2 M)} =
      Fintype.card {M : SymTriple k // Q M} :=
  Fintype.card_congr (Equiv.subtypeEquiv (symTripleActEquiv hg1 hg2) (fun _ => Iff.rfl))

/-! ### Section 5: 10-Point Vandermonde and Polarized-Adjugate Cayley-Hamilton Bound (Piece 5) -/

private def pts10 : Fin 10 → Fin 3 → ℤ :=
  ![![0, 0, 1], ![0, 1, 1], ![0, 2, 1], ![0, 3, 1],
    ![1, 0, 1], ![1, 1, 1], ![1, 2, 1],
    ![2, 0, 1], ![2, 1, 1], ![3, 0, 1]]

private def monoms3 {R : Type*} [CommRing R] (x y z : R) : Fin 10 → R :=
  ![x ^ 3, y ^ 3, z ^ 3, x ^ 2 * y, x ^ 2 * z, x * y ^ 2, y ^ 2 * z, x * z ^ 2, y * z ^ 2,
    x * y * z]

private def vandV10 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun t j => monoms3 (pts10 t 0) (pts10 t 1) (pts10 t 2) j

private def leftInvM10 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of ![
    ![-1, 0, 0, 0, 3, 0, 0, -3, 0, 1],
    ![-1, 3, -3, 1, 0, 0, 0, 0, 0, 0],
    ![6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-3, 3, 0, 0, 6, -6, 0, -3, 3, 0],
    ![6, 0, 0, 0, -15, 0, 0, 12, 0, -3],
    ![-3, 6, -3, 0, 3, -6, 3, 0, 0, 0],
    ![6, -15, 12, -3, 0, 0, 0, 0, 0, 0],
    ![-11, 0, 0, 0, 18, 0, 0, -9, 0, 2],
    ![-11, 18, -9, 2, 0, 0, 0, 0, 0, 0],
    ![12, -15, 3, 0, -15, 18, -3, 3, -3, 0]
  ]

private lemma leftInvM10_mul_vandV10 :
    leftInvM10 * vandV10 = (6 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  decide

private lemma det_linComb_eq_dot_cubicCoeffs {R : Type*} [CommRing R] (M : MatTriple R)
    (x y z : R) :
    (x • M 0 + y • M 1 + z • M 2).det =
      ∑ j : Fin 10, monoms3 x y z j * cubicCoeffs M j := by
  have hsum10 : ∀ g : Fin 10 → R,
      ∑ j : Fin 10, g j =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := fun g => by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  rw [Matrix.det_fin_three, hsum10]
  simp only [monoms3, cubicCoeffs, tripleDet, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.cons_val]
  ring

private lemma cubicCoeffs_eq_zero_of_pts10_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {M : MatTriple (ZMod p)}
    (hpts : ∀ t : Fin 10,
      ((pts10 t 0 : ZMod p) • M 0 + (pts10 t 1 : ZMod p) • M 1 +
        (pts10 t 2 : ZMod p) • M 2).det = 0) :
    cubicCoeffs M = 0 := by
  have hp_prime : p.Prime := Fact.out
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have h5ne : p ≠ 5 := fun h5p => by rw [h5p] at hdvd; exact absurd hdvd (by decide)
    have h6ne : p ≠ 6 := fun h6p => by rw [h6p] at hp_prime; exact absurd hp_prime (by decide)
    omega
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hV : vandV10.map f *ᵥ cubicCoeffs M = 0 := by
    ext t
    simp only [Matrix.mulVec, dotProduct, vandV10, Matrix.map_apply, Matrix.of_apply,
      Pi.zero_apply]
    have hmon : ∀ j : Fin 10,
        f (monoms3 (pts10 t 0) (pts10 t 1) (pts10 t 2) j) =
          monoms3 (pts10 t 0 : ZMod p) (pts10 t 1 : ZMod p) (pts10 t 2 : ZMod p) j := by
      intro j
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
        simp [monoms3, f, map_pow, map_mul]
    simp_rw [hmon]
    rw [← det_linComb_eq_dot_cubicCoeffs]
    exact hpts t
  have hMV : leftInvM10.map f * vandV10.map f =
      (6 : ZMod p) • (1 : Matrix (Fin 10) (Fin 10) (ZMod p)) := by
    ext i j
    have hij := congrFun (congrFun leftInvM10_mul_vandV10 i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hij ⊢
    have hmap := congrArg f hij
    rw [map_sum] at hmap
    simpa [f, map_mul, map_ofNat] using hmap
  have h6c : (6 : ZMod p) • cubicCoeffs M = 0 := by
    calc (6 : ZMod p) • cubicCoeffs M
        = ((6 : ZMod p) • (1 : Matrix (Fin 10) (Fin 10) (ZMod p))) *ᵥ cubicCoeffs M := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (leftInvM10.map f * vandV10.map f) *ᵥ cubicCoeffs M := by rw [← hMV]
      _ = leftInvM10.map f *ᵥ (vandV10.map f *ᵥ cubicCoeffs M) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hV, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp h6c).resolve_left h6

private lemma exists_pt10_det_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {M : MatTriple (ZMod p)} (hM : IsSymTriple M)
    (hno1 : ∀ w : Fin 3 → ZMod p, w ≠ 0 →
      (w 0 • M 0 + w 1 • M 1 + w 2 • M 2).adjugate ≠ 0)
    (hnotZ : ¬ IsInNodalCodim2 M) :
    ∃ t : Fin 10,
      ((pts10 t 0 : ZMod p) • M 0 + (pts10 t 1 : ZMod p) • M 1 +
        (pts10 t 2 : ZMod p) • M 2).det ≠ 0 := by
  by_contra hall
  push Not at hall
  have hc0 : cubicCoeffs M = 0 := cubicCoeffs_eq_zero_of_pts10_zero hp5 hall
  have hdet0 : (M 0).det = 0 := by
    have h := det_linComb_eq_dot_cubicCoeffs M 1 0 0
    simp only [one_smul, zero_smul, add_zero, hc0, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero] at h
    exact h
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨g2, hg2det, hg2row⟩ := exists_sl3_row2 hvne
  let N : MatTriple (ZMod p) := sl3Act 1 g2 M
  have hNsym : IsSymTriple N := isSymTriple_sl3Act 1 g2 hM
  have hN0e2 : N 0 *ᵥ ![0, 0, 1] = 0 := by
    have hgt : g2.transpose *ᵥ ![0, 0, 1] = v := by
      ext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← hg2row]
    have hN0eq : N 0 = g2 * M 0 * g2.transpose := by
      simp [N, sl3Act, Fin.sum_univ_three]
    rw [hN0eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgt, hv0, Matrix.mulVec_zero]
  have hNc0 : cubicCoeffs N = 0 := by
    apply cubicCoeffs_eq_zero_of_pts10_zero hp5
    intro t
    have hmat :
        (pts10 t 0 : ZMod p) • N 0 + (pts10 t 1 : ZMod p) • N 1 + (pts10 t 2 : ZMod p) • N 2 =
          g2 * ((pts10 t 0 : ZMod p) • M 0 + (pts10 t 1 : ZMod p) • M 1 +
            (pts10 t 2 : ZMod p) • M 2) * g2.transpose := by
      ext r c
      simp only [N, sl3Act, Fin.sum_univ_three, Matrix.one_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
      simp only [Fin.isValue, ↓reduceIte, zero_ne_one, Fin.reduceEq, one_mul, zero_mul,
        add_zero, zero_add]
      ring
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hg2det, one_mul, mul_one]
    exact hall t
  have hN0c2 : ∀ r : Fin 3, N 0 r 2 = 0 := fun r => by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hN0e2 r
  have hsymN : ∀ i r c, N i r c = N i c r := fun i r c => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hNsym i) c) r
  have hN0_02 := hN0c2 0; have hN0_12 := hN0c2 1; have hN0_22 := hN0c2 2
  have hN0_20 : N 0 2 0 = 0 := by rw [hsymN 0 2 0]; exact hN0_02
  have hN0_21 : N 0 2 1 = 0 := by rw [hsymN 0 2 1]; exact hN0_12
  have hN0adj_ne : (N 0).adjugate ≠ 0 := by
    have hM0ne : (M 0).adjugate ≠ 0 := by
      have := hno1 ![1, 0, 0] (fun h => (one_ne_zero (α := ZMod p)) (by simpa using congrFun h 0))
      simpa using this
    intro h0
    have hN0eq : N 0 = g2 * M 0 * g2.transpose := by
      simp [N, sl3Act, Fin.sum_univ_three]
    rw [hN0eq, adjugate_mul_distrib_fin3, adjugate_mul_distrib_fin3] at h0
    simp only [← Matrix.mul_assoc] at h0
    have hg2adj_inv : g2.adjugate * g2 = 1 := by rw [Matrix.adjugate_mul, hg2det, one_smul]
    have hg2t_adj_inv : g2.transpose * g2.transpose.adjugate = 1 := by
      rw [Matrix.mul_adjugate, Matrix.det_transpose, hg2det, one_smul]
    have hM0zero : (M 0).adjugate = 0 := by
      calc (M 0).adjugate
          = (g2.transpose * g2.transpose.adjugate) * (M 0).adjugate * (g2.adjugate * g2) := by
              rw [hg2t_adj_inv, hg2adj_inv, one_mul, mul_one]
        _ = g2.transpose * (g2.transpose.adjugate * (M 0).adjugate * g2.adjugate) * g2 := by
              simp [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    exact hM0ne hM0zero
  let d : ZMod p := N 0 0 0 * N 0 1 1 - N 0 0 1 ^ 2
  have hd : d ≠ 0 := by
    intro hd0
    apply hN0adj_ne; ext r c
    rw [Matrix.adjugate_fin_three]
    match r, c with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 =>
      simp [Matrix.of_apply, hN0_02, hN0_12, hN0_22, hN0_20, hN0_21]
    | 2, 2 =>
      simp only [Matrix.of_apply, Matrix.cons_val, Matrix.zero_apply, hsymN 0 1 0]
      linear_combination hd0
  have h122 : N 1 2 2 = 0 := by
    have hc3 := congrFun hNc0 3
    simp only [cubicCoeffs, tripleDet, Matrix.cons_val, Pi.zero_apply,
      hN0_02, hN0_12, hN0_22, hN0_20, hN0_21, hsymN 0 1 0] at hc3
    have hmul : d * N 1 2 2 = 0 := by simp only [d]; linear_combination hc3
    exact (mul_eq_zero.mp hmul).resolve_left hd
  have h222 : N 2 2 2 = 0 := by
    have hc4 := congrFun hNc0 4
    simp only [cubicCoeffs, tripleDet, Matrix.cons_val, Pi.zero_apply,
      hN0_02, hN0_12, hN0_22, hN0_20, hN0_21, hsymN 0 1 0] at hc4
    have hmul : d * N 2 2 2 = 0 := by simp only [d]; linear_combination hc4
    exact (mul_eq_zero.mp hmul).resolve_left hd
  have hdetU : N 1 0 2 * N 2 1 2 - N 2 0 2 * N 1 1 2 = 0 := by
    have hc5 : cubicCoeffs N 5 = 0 := congrFun hNc0 5
    have hc7 : cubicCoeffs N 7 = 0 := congrFun hNc0 7
    have hc9 : cubicCoeffs N 9 = 0 := congrFun hNc0 9
    have h4 : (4 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h)
      have hle := Nat.le_of_dvd (by decide) hdvd; omega
    have hpol : 4 * d * (N 1 0 2 * N 2 1 2 - N 2 0 2 * N 1 1 2) ^ 2 =
        4 * cubicCoeffs N 5 * cubicCoeffs N 7 - cubicCoeffs N 9 ^ 2 := by
      simp only [d, cubicCoeffs, tripleDet, Matrix.cons_val,
        hN0_02, hN0_12, hN0_22, hN0_20, hN0_21, h122, h222,
        hsymN 0 1 0, hsymN 1 1 0, hsymN 1 2 0, hsymN 1 2 1,
        hsymN 2 1 0, hsymN 2 2 0, hsymN 2 2 1]
      ring
    have hsq : 4 * d * (N 1 0 2 * N 2 1 2 - N 2 0 2 * N 1 1 2) ^ 2 = 0 := by
      rw [hpol, hc5, hc7, hc9]; ring
    have hsq0 : (N 1 0 2 * N 2 1 2 - N 2 0 2 * N 1 1 2) ^ 2 = 0 :=
      (mul_eq_zero.mp hsq).resolve_left (mul_ne_zero h4 hd)
    exact sq_eq_zero_iff.mp hsq0
  have hNZ : IsInNodalCodim2 N := by
    have he2 : (![0, 0, 1] : Fin 3 → ZMod p) ≠ 0 := fun h =>
      (one_ne_zero (α := ZMod p)) (by simpa using congrFun h 2)
    have hN1e : N 1 *ᵥ ![0, 0, 1] = ![N 1 0 2, N 1 1 2, 0] := by
      ext r; match r with
      | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      | 2 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h122]
    have hN2e : N 2 *ᵥ ![0, 0, 1] = ![N 2 0 2, N 2 1 2, 0] := by
      ext r; match r with
      | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      | 2 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h222]
    by_cases ha1 : N 1 0 2 ≠ 0
    · refine ⟨![0, 0, 1], ![N 1 0 2, N 1 1 2, 0], he2, fun i => match i with
        | 0 => ⟨0, by rw [hN0e2, zero_smul]⟩
        | 1 => ⟨1, by rw [hN1e, one_smul]⟩
        | 2 => ⟨N 2 0 2 / N 1 0 2, by
            rw [hN2e]; ext r; match r with
            | 0 => simp [div_mul_cancel₀ _ ha1]
            | 1 => simp only [Pi.smul_apply, Matrix.cons_val, smul_eq_mul]
                   field_simp [ha1]; linear_combination hdetU
            | 2 => simp⟩⟩
    · push Not at ha1
      by_cases hb1 : N 1 1 2 ≠ 0
      · have ha2 : N 2 0 2 = 0 := by
          rw [ha1, zero_mul, zero_sub] at hdetU
          exact (mul_eq_zero.mp (neg_eq_zero.mp hdetU)).resolve_right hb1
        refine ⟨![0, 0, 1], ![0, N 1 1 2, 0], he2, fun i => match i with
          | 0 => ⟨0, by rw [hN0e2, zero_smul]⟩
          | 1 => ⟨1, by rw [hN1e, ha1, one_smul]⟩
          | 2 => ⟨N 2 1 2 / N 1 1 2, by
              rw [hN2e, ha2]; ext r; match r with
              | 0 => simp
              | 1 => simp [div_mul_cancel₀ _ hb1]
              | 2 => simp⟩⟩
      · push Not at hb1
        refine ⟨![0, 0, 1], ![N 2 0 2, N 2 1 2, 0], he2, fun i => match i with
          | 0 => ⟨0, by rw [hN0e2, zero_smul]⟩
          | 1 => ⟨0, by rw [hN1e, ha1, hb1, zero_smul]; ext r; match r with | 0 | 1 | 2 => rfl⟩
          | 2 => ⟨1, by rw [hN2e, one_smul]⟩⟩
  have hg2ne : g2.det ≠ 0 := by rw [hg2det]; exact one_ne_zero
  have hMZ : IsInNodalCodim2 M := by
    have hMeq : M = sl3Act 1 g2⁻¹ N := by
      simp only [N, sl3Act_mul_assoc, one_mul, inv_mul_of_det_ne_zero' hg2ne, sl3Act_one]
    rw [hMeq]
    exact isInNodalCodim2_sl3Act (inv_det_ne_zero' hg2ne) hNZ
  exact hnotZ hMZ

private lemma adjPolar_mul_left_fin3 {R : Type*} [CommRing R]
    (A B C : Matrix (Fin 3) (Fin 3) R) :
    adjPolar (A * B) (A * C) = adjPolar B C * A.adjugate := by
  simp only [adjPolar, ← Matrix.mul_add, adjugate_mul_distrib_fin3, Matrix.sub_mul]

private lemma adjPolar_one_left {R : Type*} [CommRing R] (Y : Matrix (Fin 3) (Fin 3) R) :
    adjPolar 1 Y = Y.trace • 1 - Y := by
  ext i j
  rw [adjPolar, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.trace, Matrix.adjugate_fin_three, Matrix.adjugate_fin_three,
    Matrix.adjugate_fin_three]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [Matrix.of_apply, Matrix.cons_val, Matrix.add_apply, Matrix.one_apply,
      Matrix.diag_apply, Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte,
      zero_ne_one, Fin.reduceEq]
    ring

private lemma mul_adjPolar_add_mul_adjugate {R : Type*} [CommRing R]
    (S Y : Matrix (Fin 3) (Fin 3) R) :
    S * adjPolar S Y + Y * S.adjugate = (Y * S.adjugate).trace • 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.trace, Matrix.diag_apply, adjPolar, Matrix.sub_apply, Fin.sum_univ_three, smul_eq_mul]
  rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [Matrix.of_apply, Matrix.cons_val, Matrix.add_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, Fin.reduceEq]
    ring

private lemma adjPolar_add_left {R : Type*} [CommRing R]
    (X Z Y : Matrix (Fin 3) (Fin 3) R) :
    adjPolar (X + Z) Y = adjPolar X Y + adjPolar Z Y := by
  ext i j
  simp only [adjPolar, Matrix.add_apply, Matrix.sub_apply]
  rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three, Matrix.adjugate_fin_three,
    Matrix.adjugate_fin_three, Matrix.adjugate_fin_three, Matrix.adjugate_fin_three,
    Matrix.adjugate_fin_three]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [Matrix.of_apply, Matrix.cons_val, Matrix.add_apply]
    ring

private lemma adjPolar_smul_left {R : Type*} [CommRing R] (c : R)
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    adjPolar (c • X) Y = c • adjPolar X Y := by
  ext i j
  simp only [adjPolar, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three, Matrix.adjugate_fin_three,
    Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [Matrix.of_apply, Matrix.cons_val, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private lemma symMatOfVec6_adj6x6_mulVec {R : Type*} [CommRing R] {M : MatTriple R}
    (hM : IsSymTriple M) (c : Fin 6 → R) :
    symMatOfVec6 (adj6x6 M *ᵥ c) =
      c 0 • (M 0).adjugate + c 1 • (M 1).adjugate + c 2 • (M 2).adjugate +
      c 3 • adjPolar (M 0) (M 1) + c 4 • adjPolar (M 0) (M 2) + c 5 • adjPolar (M 1) (M 2) := by
  have hlin : ∀ v w : Fin 6 → R, symMatOfVec6 (v + w) = symMatOfVec6 v + symMatOfVec6 w := by
    intro v w; ext r s; match r, s with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  have hsub : ∀ v w : Fin 6 → R, symMatOfVec6 (v - w) = symMatOfVec6 v - symMatOfVec6 w := by
    intro v w; ext r s; match r, s with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  have hsmul : ∀ (a : R) (v : Fin 6 → R), symMatOfVec6 (a • v) = a • symMatOfVec6 v := by
    intro a v; ext r s; match r, s with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  let q100 : Fin 6 → R := quadVec 1 0 0
  let q010 : Fin 6 → R := quadVec 0 1 0
  let q001 : Fin 6 → R := quadVec 0 0 1
  let q110 : Fin 6 → R := quadVec 1 1 0
  let q101 : Fin 6 → R := quadVec 1 0 1
  let q011 : Fin 6 → R := quadVec 0 1 1
  have hc : c = c 0 • q100 + c 1 • q010 + c 2 • q001 +
      c 3 • (q110 - q100 - q010) + c 4 • (q101 - q100 - q001) +
      c 5 • (q011 - q010 - q001) := by
    ext j; match j with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp [q100, q010, q001, q110, q101, q011, quadVec]
  have hadjSym : ∀ A : Matrix (Fin 3) (Fin 3) R, A.transpose = A →
      symMatOfVec6 (vec6OfSymMat A.adjugate) = A.adjugate := fun A hA =>
    symMatOfVec6_vec6OfSymMat (by rw [Matrix.adjugate_transpose, hA])
  have haddSym : ∀ i j : Fin 3, (M i + M j).transpose = M i + M j := fun i j => by
    rw [Matrix.transpose_add, hM i, hM j]
  conv_lhs => rw [hc]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, hlin, hsub, hsmul,
    q100, q010, q001, q110, q101, q011, adj6x6_mulVec_quadVec hM,
    one_smul, zero_smul, add_zero, zero_add,
    hadjSym _ (hM 0), hadjSym _ (hM 1), hadjSym _ (hM 2),
    hadjSym _ (haddSym 0 1), hadjSym _ (haddSym 0 2), hadjSym _ (haddSym 1 2), adjPolar]

private lemma adjugate_eq_zero_of_finrank_range_le_one {k : Type*} [Field k]
    {B : Matrix (Fin 3) (Fin 3) k} (hrk : Module.finrank k (LinearMap.range B.mulVecLin) ≤ 1) :
    B.adjugate = 0 := by
  by_cases h0 : Module.finrank k (LinearMap.range B.mulVecLin) = 0
  · have hbot : LinearMap.range B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hB0 : B = 0 := by
      ext r c
      have hmem : B *ᵥ Pi.single c 1 ∈ LinearMap.range B.mulVecLin := ⟨Pi.single c 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hr := congrFun hmem r
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hr
    rw [hB0, Matrix.adjugate_fin_three]; ext r c
    match r, c with | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
  · have h1 : Module.finrank k (LinearMap.range B.mulVecLin) = 1 := by omega
    have hnebot : LinearMap.range B.mulVecLin ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at h1; exact zero_ne_one h1
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnebot
    have hspan : Submodule.span k ({u} : Set (Fin 3 → k)) = LinearMap.range B.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
        (by rw [finrank_span_singleton hu_ne, h1])
    have hcol : ∀ c : Fin 3, ∃ a : k, (fun r => B r c) = a • u := by
      intro c
      have hmem : B *ᵥ Pi.single c 1 ∈ Submodule.span k ({u} : Set (Fin 3 → k)) := by
        rw [hspan]; exact ⟨Pi.single c 1, rfl⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
      refine ⟨a, ?_⟩
      ext r
      have hr := congrFun ha r
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hr.symm
    choose a ha using hcol
    have hB : ∀ r c, B r c = a c * u r := fun r c => by
      simpa using congrFun (ha c) r
    ext r c
    rw [Matrix.adjugate_fin_three]
    match r, c with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp only [Matrix.of_apply, Matrix.cons_val, Matrix.zero_apply, hB]; ring

private lemma cyclic_of_no_rank1_slice {k : Type*} [Field k] {N : MatTriple k}
    (hdet0 : (N 0).det ≠ 0)
    (hno1 : ∀ w : Fin 3 → k, w ≠ 0 → (w 0 • N 0 + w 1 • N 1 + w 2 • N 2).adjugate ≠ 0) :
    let T := (N 0)⁻¹ * N 1
    ∀ a b c : k, a • (1 : Matrix (Fin 3) (Fin 3) k) + b • T + c • T ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro T a b c hrel
  have hnoT : ∀ x y : k, (x ≠ 0 ∨ y ≠ 0) →
      (x • (1 : Matrix (Fin 3) (Fin 3) k) + y • T).adjugate ≠ 0 := by
    intro x y hxy h0
    have hwne : (![x, y, 0] : Fin 3 → k) ≠ 0 := fun h => by
      rcases hxy with hx | hy
      · exact hx (by simpa using congrFun h 0)
      · exact hy (by simpa using congrFun h 1)
    have hslice : x • N 0 + y • N 1 + (0 : k) • N 2 = N 0 * (x • 1 + y • T) := by
      simp only [T, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
        mul_inv_of_det_ne_zero' hdet0, Matrix.one_mul, zero_smul, add_zero]
    have hne := hno1 ![x, y, 0] hwne
    simp only [Matrix.cons_val] at hne
    rw [hslice, adjugate_mul_distrib_fin3, h0, Matrix.zero_mul] at hne
    exact hne rfl
  by_cases hc : c = 0
  · rw [hc, zero_smul, add_zero] at hrel
    by_contra hab
    have hxy : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; exact hab ⟨h.1, h.2, hc⟩
    apply hnoT a b hxy
    rw [hrel, Matrix.adjugate_fin_three]; ext r s
    match r, s with | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
  · exfalso
    let p1 : k := b / c
    let p0 : k := a / c
    have hq : T ^ 2 + p1 • T + p0 • (1 : Matrix (Fin 3) (Fin 3) k) = 0 := by
      have hsc := congrArg (c⁻¹ • ·) hrel
      simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hc, one_smul] at hsc
      have : p1 = c⁻¹ * b := by simp [p1, div_eq_inv_mul]
      have : p0 = c⁻¹ * a := by simp [p0, div_eq_inv_mul]
      rw [‹p1 = _›, ‹p0 = _›]
      abel_nf at hsc ⊢
      exact hsc
    let mu : k := T.trace + p1
    let r1 : k := T.adjugate.trace - p0 + mu * p1
    let r0 : k := mu * p0 - T.det
    have hch : T ^ 3 - T.trace • T ^ 2 + T.adjugate.trace • T -
        T.det • (1 : Matrix (Fin 3) (Fin 3) k) = 0 := by
      have h2 : T ^ 2 = T * T := sq T
      have h3 : T ^ 3 = T * T * T := by rw [pow_succ, sq]
      rw [h3, h2, cayley_hamilton_fin3 T]
      abel
    have hdiv : r1 • T + r0 • (1 : Matrix (Fin 3) (Fin 3) k) = 0 := by
      have h1 : T ^ 3 - T.trace • T ^ 2 + T.adjugate.trace • T -
          T.det • (1 : Matrix (Fin 3) (Fin 3) k) =
          (T - mu • 1) * (T ^ 2 + p1 • T + p0 • 1) + (r1 • T + r0 • 1) := by
        simp only [mu, r1, r0, pow_succ, pow_zero, Matrix.mul_add, Matrix.sub_mul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hch, hq, Matrix.mul_zero, zero_add] at h1
      exact h1.symm
    by_cases hr1 : r1 ≠ 0
    · apply hnoT r0 r1 (Or.inr hr1)
      have h0 : r0 • (1 : Matrix (Fin 3) (Fin 3) k) + r1 • T = 0 := by
        rw [add_comm]; exact hdiv
      rw [h0, Matrix.adjugate_fin_three]; ext r s
      match r, s with | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
    · push Not at hr1
      have hr0 : r0 = 0 := by
        rw [hr1, zero_smul, zero_add] at hdiv
        have := congrFun (congrFun hdiv 0) 0
        simpa using this
      have hdet_mu : (T - mu • (1 : Matrix (Fin 3) (Fin 3) k)).det = 0 := by
        have hpoly : (T - mu • (1 : Matrix (Fin 3) (Fin 3) k)).det =
            -(mu ^ 3 - T.trace * mu ^ 2 + T.adjugate.trace * mu - T.det) := by
          rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace, Matrix.trace,
            Matrix.adjugate_fin_three]
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
            Matrix.cons_val, Matrix.diag_apply, Fin.sum_univ_three, smul_eq_mul, Fin.isValue,
            ↓reduceIte, zero_ne_one, Fin.reduceEq]
          ring
        rw [hpoly]
        have hval : mu ^ 3 - T.trace * mu ^ 2 + T.adjugate.trace * mu - T.det =
            r1 * mu + r0 := by simp only [mu, r1, r0]; ring
        rw [hval, hr1, hr0]; ring
      let qmu : k := mu ^ 2 + p1 * mu + p0
      let nu : k := -(mu + p1)
      have hfac : (T - mu • (1 : Matrix (Fin 3) (Fin 3) k)) * (T - nu • 1) + qmu • 1 = 0 := by
        have hid : (T - mu • (1 : Matrix (Fin 3) (Fin 3) k)) * (T - nu • 1) + qmu • 1 =
            T ^ 2 + p1 • T + p0 • 1 := by
          simp only [qmu, nu]
          ext i j
          simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hid, hq]
      have hqmu0 : qmu = 0 := by
        by_contra hqne
        have hinv : (T - mu • (1 : Matrix (Fin 3) (Fin 3) k)) * (-qmu⁻¹ • (T - nu • 1)) = 1 := by
          have h1 : (T - mu • (1 : Matrix (Fin 3) (Fin 3) k)) * (T - nu • 1) = (-qmu) • 1 := by
            exact eq_neg_of_add_eq_zero_left hfac |> fun h => by simpa [neg_smul] using h
          rw [Matrix.mul_smul, h1, smul_smul]
          simp [hqne]
        have hdet1 : (T - mu • (1 : Matrix (Fin 3) (Fin 3) k)).det *
            (-qmu⁻¹ • (T - nu • 1)).det = 1 := by
          rw [← Matrix.det_mul, hinv, Matrix.det_one]
        rw [hdet_mu, zero_mul] at hdet1
        exact zero_ne_one hdet1
      have hprod0 : (T - mu • (1 : Matrix (Fin 3) (Fin 3) k)) * (T - nu • 1) = 0 := by
        rw [hqmu0, zero_smul, add_zero] at hfac; exact hfac
      let A1 := T - mu • (1 : Matrix (Fin 3) (Fin 3) k)
      let A2 := T - nu • (1 : Matrix (Fin 3) (Fin 3) k)
      have hle : LinearMap.range A2.mulVecLin ≤ LinearMap.ker A1.mulVecLin := by
        rintro _ ⟨v, rfl⟩
        change A1 *ᵥ (A2 *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, hprod0, Matrix.zero_mulVec]
      have hrk2 : Module.finrank k (LinearMap.range A2.mulVecLin) ≤
          Module.finrank k (LinearMap.ker A1.mulVecLin) := Submodule.finrank_mono hle
      have hrn := LinearMap.finrank_range_add_finrank_ker A1.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hone : Module.finrank k (LinearMap.range A1.mulVecLin) ≤ 1 ∨
          Module.finrank k (LinearMap.range A2.mulVecLin) ≤ 1 := by omega
      rcases hone with h1 | h2
      · have hadj := adjugate_eq_zero_of_finrank_range_le_one h1
        apply hnoT (-mu) 1 (Or.inr one_ne_zero)
        have hA1eq : (-mu) • (1 : Matrix (Fin 3) (Fin 3) k) + (1 : k) • T = A1 := by
          simp only [A1, one_smul, neg_smul]; abel
        rw [hA1eq]; exact hadj
      · have hadj := adjugate_eq_zero_of_finrank_range_le_one h2
        apply hnoT (-nu) 1 (Or.inr one_ne_zero)
        have hA2eq : (-nu) • (1 : Matrix (Fin 3) (Fin 3) k) + (1 : k) • T = A2 := by
          simp only [A2, one_smul, neg_smul]; abel
        rw [hA2eq]; exact hadj

private lemma piece5_col2_in_span_three {k : Type*} [Field k] {N : MatTriple k}
    (hNsym : IsSymTriple N) (hdet0 : (N 0).det ≠ 0)
    (hno1 : ∀ w : Fin 3 → k, w ≠ 0 → (w 0 • N 0 + w 1 • N 1 + w 2 • N 2).adjugate ≠ 0)
    (hnotZ : ¬ IsInNodalCodim2 N)
    (hdim : 2 ≤ Module.finrank k (LinearMap.ker (adj6x6 N).mulVecLin)) :
    ∃ a b c : k, N 2 = a • N 0 + b • N 1 + c • (N 1 * (N 0)⁻¹ * N 1) := by
  let A := N 0
  let T := A⁻¹ * N 1
  let Y := A⁻¹ * N 2
  have hAT : A * T = N 1 := by
    simp only [A, T, ← Matrix.mul_assoc, mul_inv_of_det_ne_zero' hdet0, Matrix.one_mul]
  have hAY : A * Y = N 2 := by
    simp only [A, Y, ← Matrix.mul_assoc, mul_inv_of_det_ne_zero' hdet0, Matrix.one_mul]
  let inKT : Matrix (Fin 3) (Fin 3) k → Prop := fun P =>
    ∃ x y z : k, P = x • 1 + y • T + z • T ^ 2
  have hT3 : inKT (T ^ 3) := by
    refine ⟨T.det, -T.adjugate.trace, T.trace, ?_⟩
    have h2 : T ^ 2 = T * T := sq T
    have h3 : T ^ 3 = T * T * T := by rw [pow_succ, sq]
    rw [h3, h2, cayley_hamilton_fin3 T]
    simp only [neg_smul]; abel
  have hKT_add : ∀ P Q, inKT P → inKT Q → inKT (P + Q) := by
    rintro _ _ ⟨x1, y1, z1, rfl⟩ ⟨x2, y2, z2, rfl⟩
    exact ⟨x1 + x2, y1 + y2, z1 + z2, by simp only [add_smul]; abel⟩
  have hKT_sub : ∀ P Q, inKT P → inKT Q → inKT (P - Q) := by
    rintro _ _ ⟨x1, y1, z1, rfl⟩ ⟨x2, y2, z2, rfl⟩
    exact ⟨x1 - x2, y1 - y2, z1 - z2, by simp only [sub_smul]; abel⟩
  have hKT_smul : ∀ (c : k) P, inKT P → inKT (c • P) := by
    rintro c _ ⟨x, y, z, rfl⟩
    exact ⟨c * x, c * y, c * z, by simp only [smul_add, smul_smul]⟩
  have hKT_mulT : ∀ P, inKT P → inKT (T * P) := by
    rintro _ ⟨x, y, z, rfl⟩
    have h1 : T * (x • 1 + y • T + z • T ^ 2) = x • T + y • T ^ 2 + z • T ^ 3 := by
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      have hsq : T * T = T ^ 2 := (sq T).symm
      have hcu : T * T ^ 2 = T ^ 3 := (pow_succ' T 2).symm
      rw [hsq, hcu]
    rw [h1]
    exact hKT_add _ _ ⟨0, x, y, by simp⟩ (hKT_smul z _ hT3)
  have hKT_mul : ∀ P Q, inKT P → inKT Q → inKT (P * Q) := by
    rintro _ Q ⟨x, y, z, rfl⟩ hQ
    have h1 : (x • 1 + y • T + z • T ^ 2) * Q = x • Q + y • (T * Q) + z • (T * (T * Q)) := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, sq, Matrix.mul_assoc]
    rw [h1]
    exact hKT_add _ _ (hKT_add _ _ (hKT_smul x Q hQ) (hKT_smul y _ (hKT_mulT Q hQ)))
      (hKT_smul z _ (hKT_mulT _ (hKT_mulT Q hQ)))
  have hKT_comm : ∀ P Q, inKT P → inKT Q → P * Q = Q * P := by
    rintro _ _ ⟨x1, y1, z1, rfl⟩ ⟨x2, y2, z2, rfl⟩
    have h12 : T * T ^ 2 = T ^ 2 * T := by rw [← pow_succ', ← pow_succ]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, h12]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  -- Step 1: Pick nonzero c in ker(adj6x6 N) with c 2 = 0.
  let proj2 : LinearMap.ker (adj6x6 N).mulVecLin →ₗ[k] k :=
    { toFun := fun v => v.1 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnotinj : ¬ Function.Injective proj2 := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at hle
    omega
  rw [← LinearMap.ker_eq_bot] at hnotinj
  obtain ⟨⟨c, hcker⟩, hck2, hcne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnotinj
  have hcne' : c ≠ 0 := fun h => hcne (Subtype.ext h)
  have hc2 : c 2 = 0 := hck2
  have hMc : adj6x6 N *ᵥ c = 0 := hcker
  -- Step 2: Translate adj6x6 N *ᵥ c = 0 into adjPolar S Y ∈ k[T].
  have hsym0 : symMatOfVec6 (adj6x6 N *ᵥ c) = 0 := by
    rw [hMc]; ext r s; match r, s with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  rw [symMatOfVec6_adj6x6_mulVec hNsym c, hc2, zero_smul, add_zero] at hsym0
  have hA0 : N 0 = A * 1 := by simp [A]
  have hrelA : (c 0 • (1 : Matrix (Fin 3) (Fin 3) k) + c 1 • T.adjugate +
      c 3 • adjPolar 1 T + c 4 • adjPolar 1 Y + c 5 • adjPolar T Y) * A.adjugate = 0 := by
    have hmul : (c 0 • (1 : Matrix (Fin 3) (Fin 3) k) + c 1 • T.adjugate +
        c 3 • adjPolar 1 T + c 4 • adjPolar 1 Y + c 5 • adjPolar T Y) * A.adjugate =
        c 0 • (N 0).adjugate + c 1 • (N 1).adjugate +
        c 3 • adjPolar (N 0) (N 1) + c 4 • adjPolar (N 0) (N 2) + c 5 • adjPolar (N 1) (N 2) := by
      rw [← hAT, ← hAY]
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, adjugate_mul_distrib_fin3,
        ← adjPolar_mul_left_fin3, Matrix.mul_one, A]
    rw [hmul, hsym0]
  have hrel : c 0 • (1 : Matrix (Fin 3) (Fin 3) k) + c 1 • T.adjugate +
      c 3 • adjPolar 1 T + adjPolar (c 4 • 1 + c 5 • T) Y = 0 := by
    have h1 := congrArg (· * A) hrelA
    simp only [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.zero_mul] at h1
    have h2 : c 0 • (1 : Matrix (Fin 3) (Fin 3) k) + c 1 • T.adjugate +
        c 3 • adjPolar 1 T + c 4 • adjPolar 1 Y + c 5 • adjPolar T Y = 0 :=
      (smul_eq_zero.mp (by simpa [Matrix.mul_smul, smul_eq_mul] using h1)).resolve_left hdet0
    rw [adjPolar_add_left, adjPolar_smul_left, adjPolar_smul_left]
    abel_nf at h2 ⊢
    exact h2
  let S : Matrix (Fin 3) (Fin 3) k := c 4 • 1 + c 5 • T
  have hc45 : c 4 ≠ 0 ∨ c 5 ≠ 0 := by
    by_contra h45; push Not at h45
    have hS0 : c 4 • (1 : Matrix (Fin 3) (Fin 3) k) + c 5 • T = 0 := by simp [h45.1, h45.2]
    have hpol0 : adjPolar (c 4 • (1 : Matrix (Fin 3) (Fin 3) k) + c 5 • T) Y = 0 := by
      rw [hS0, adjPolar, zero_add, sub_right_comm, sub_self, zero_sub, neg_eq_zero]
      rw [Matrix.adjugate_fin_three]; ext r s
      match r, s with | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
    rw [hpol0, add_zero, adjugate_fin3_eq_poly T, adjPolar_one_left T] at hrel
    have hTsq : T * T = T ^ 2 := (sq T).symm
    rw [hTsq] at hrel
    have hcomb : (c 0 + c 1 * T.adjugate.trace + c 3 * T.trace) • (1 : Matrix (Fin 3) (Fin 3) k) +
        (-(c 1 * T.trace) - c 3) • T + c 1 • T ^ 2 = 0 := by
      ext i j
      have hij := congrFun (congrFun hrel i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hij ⊢
      linear_combination hij
    obtain ⟨h0, h1, h2⟩ := cyclic_of_no_rank1_slice hdet0 hno1 _ _ _ hcomb
    have hc3 : c 3 = 0 := by rw [h2, zero_mul, neg_zero, zero_sub, neg_eq_zero] at h1; exact h1
    have hc0 : c 0 = 0 := by rw [h2, hc3] at h0; simpa using h0
    apply hcne'; ext j
    match j with
    | 0 => exact hc0 | 1 => exact h2 | 2 => exact hc2
    | 3 => exact hc3 | 4 => exact h45.1 | 5 => exact h45.2
  -- Step 3: adjPolar S Y ∈ k[T], hence Y * S.adjugate ∈ k[T].
  have hS_inKT : inKT S := ⟨c 4, c 5, 0, by simp [S]⟩
  have hadjT_inKT : inKT T.adjugate := by
    refine ⟨T.adjugate.trace, -T.trace, 1, ?_⟩
    have hTsq : T * T = T ^ 2 := (sq T).symm
    conv_lhs => rw [adjugate_fin3_eq_poly T, hTsq]
    simp only [one_smul, neg_smul]; abel
  have hpol1T_inKT : inKT (adjPolar 1 T) := by
    refine ⟨T.trace, -1, 0, ?_⟩
    rw [adjPolar_one_left T]
    simp only [zero_smul, add_zero, neg_smul, one_smul]; abel
  have hpolSY_inKT : inKT (adjPolar S Y) := by
    have heq : adjPolar S Y =
        -(c 0 • (1 : Matrix (Fin 3) (Fin 3) k) + c 1 • T.adjugate + c 3 • adjPolar 1 T) :=
      eq_neg_of_add_eq_zero_right hrel
    rw [heq]
    have hc0_inKT : inKT (c 0 • (1 : Matrix (Fin 3) (Fin 3) k)) := ⟨c 0, 0, 0, by simp⟩
    have hsum := hKT_add _ _ (hKT_add _ _ hc0_inKT (hKT_smul (c 1) _ hadjT_inKT))
      (hKT_smul (c 3) _ hpol1T_inKT)
    simpa only [neg_one_smul] using hKT_smul (-1) _ hsum
  have hYadjS_inKT : inKT (Y * S.adjugate) := by
    have hid := mul_adjPolar_add_mul_adjugate S Y
    have heq : Y * S.adjugate = (Y * S.adjugate).trace • 1 - S * adjPolar S Y :=
      eq_sub_of_add_eq' hid
    rw [heq]
    exact hKT_sub _ _ ⟨(Y * S.adjugate).trace, 0, 0, by simp⟩ (hKT_mul _ _ hS_inKT hpolSY_inKT)
  -- Step 4: Case split on S.det ≠ 0 vs S.det = 0!
  by_cases hSdet : S.det ≠ 0
  · have hY_inKT : inKT Y := by
      have hYeq : Y = S.det⁻¹ • ((Y * S.adjugate) * S) := by
        rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
          inv_mul_cancel₀ hSdet, one_smul]
      rw [hYeq]
      exact hKT_smul S.det⁻¹ _ (hKT_mul _ _ hYadjS_inKT hS_inKT)
    obtain ⟨a, b, d, hY⟩ := hY_inKT
    refine ⟨a, b, d, ?_⟩
    rw [← hAY, hY, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, hAT]
    have hAT2 : A * T ^ 2 = N 1 * (N 0)⁻¹ * N 1 := by
      rw [sq, ← Matrix.mul_assoc, hAT]; simp [T, A, Matrix.mul_assoc]
    rw [hAT2]
  · push Not at hSdet
    exfalso
    -- Case 6b: S.det = 0 implies IsInNodalCodim2 N!
    have hSadj_ne : S.adjugate ≠ 0 := by
      intro h0
      have hwne : (![c 4, c 5, 0] : Fin 3 → k) ≠ 0 := fun h => by
        rcases hc45 with h4 | h5
        · exact h4 (by simpa using congrFun h 0)
        · exact h5 (by simpa using congrFun h 1)
      have hslice : c 4 • N 0 + c 5 • N 1 + (0 : k) • N 2 = A * S := by
        simp only [S, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hAT, zero_smul, add_zero, A]
      have hne := hno1 ![c 4, c 5, 0] hwne
      simp only [Matrix.cons_val] at hne
      rw [hslice, adjugate_mul_distrib_fin3, h0, Matrix.zero_mul] at hne
      exact hne rfl
    have hc5 : c 5 ≠ 0 := by
      intro h5
      have h4 : c 4 ≠ 0 := hc45.resolve_right (not_not.mpr h5)
      have hS4 : S = c 4 • (1 : Matrix (Fin 3) (Fin 3) k) := by simp [S, h5]
      rw [hS4, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hSdet
      exact pow_ne_zero 3 h4 hSdet
    have hSYadj : S * (Y * S.adjugate) = 0 := by
      rw [hKT_comm S (Y * S.adjugate) hS_inKT hYadjS_inKT, Matrix.mul_assoc,
        Matrix.adjugate_mul, hSdet, zero_smul, Matrix.mul_zero]
    obtain ⟨i0, j0, hij0⟩ : ∃ i0 j0 : Fin 3, S.adjugate i0 j0 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hSadj_ne (Matrix.ext fun i j => hall i j)
    let u : Fin 3 → k := fun r => S.adjugate r j0
    have hune : u ≠ 0 := fun h => hij0 (congrFun h i0)
    have hu_eq : u = S.adjugate *ᵥ Pi.single j0 1 := by
      ext r; simp [u, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hSu : S *ᵥ u = 0 := by
      rw [hu_eq, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hSdet, zero_smul, Matrix.zero_mulVec]
    have hSYu : S *ᵥ (Y *ᵥ u) = 0 := by
      rw [hu_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hSYadj,
        Matrix.zero_mulVec]
    have hdimS : Module.finrank k (LinearMap.ker S.mulVecLin) = 1 :=
      finrank_ker_eq_one_of_det_zero_adjugate_ne_zero hSdet hSadj_ne
    have hspanS : Submodule.span k ({u} : Set (Fin 3 → k)) = LinearMap.ker S.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hSu))
        (by rw [finrank_span_singleton hune, hdimS])
    have hYu_mem : Y *ᵥ u ∈ Submodule.span k ({u} : Set (Fin 3 → k)) := by
      rw [hspanS]; exact hSYu
    obtain ⟨mu, hmu⟩ := Submodule.mem_span_singleton.mp hYu_mem
    have hTu : T *ᵥ u = (-c 4 / c 5) • u := by
      have h1 : c 4 • u + c 5 • (T *ᵥ u) = 0 := by
        simpa [S, Matrix.add_mulVec, Matrix.smul_mulVec] using hSu
      have h2 : c 5 • (T *ᵥ u) = (-c 4) • u := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1
      have h3 := congrArg ((c 5)⁻¹ • ·) h2
      simpa [smul_smul, inv_mul_cancel₀ hc5, div_eq_inv_mul, mul_comm] using h3
    apply hnotZ
    refine ⟨u, A *ᵥ u, hune, fun i => match i with
      | 0 => ⟨1, by simp [A]⟩
      | 1 => ⟨-c 4 / c 5, by rw [← hAT, ← Matrix.mulVec_mulVec, hTu, Matrix.mulVec_smul]⟩
      | 2 => ⟨mu, by rw [← hAY, ← Matrix.mulVec_mulVec, ← hmu, Matrix.mulVec_smul]⟩⟩

private def g1Pt {p : ℕ} (t : Fin 10) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  Matrix.of ![![(pts10 t 0 : ZMod p), (pts10 t 1 : ZMod p), 1], ![1, 0, 0], ![0, 1, 0]]

private lemma det_g1Pt {p : ℕ} (t : Fin 10) : (g1Pt (p := p) t).det = 1 := by
  rw [g1Pt, Matrix.det_fin_three]
  simp

private lemma pts10_col2 (t : Fin 10) : pts10 t 2 = 1 := by
  fin_cases t <;> rfl

private lemma card_piece5_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    Fintype.card {M : SymTriple (ZMod p) //
      a4Int M.1 = 0 ∧
      (∀ w : Fin 3 → ZMod p, w ≠ 0 →
        (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate ≠ 0) ∧
      ¬ IsInNodalCodim2 M.1} ≤ 10 * p ^ 15 := by
  classical
  have hp_prime : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd; omega
  let Q : Fin 10 → SymTriple (ZMod p) → Prop := fun t M =>
    let N := sl3Act (g1Pt t) 1 M.1
    (N 0).det ≠ 0 ∧ ∃ a b c : ZMod p, N 2 = a • N 0 + b • N 1 + c • (N 1 * (N 0)⁻¹ * N 1)
  have hcover : ∀ M : SymTriple (ZMod p),
      (a4Int M.1 = 0 ∧
       (∀ w : Fin 3 → ZMod p, w ≠ 0 →
         (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate ≠ 0) ∧
       ¬ IsInNodalCodim2 M.1) →
      ∃ t ∈ (Finset.univ : Finset (Fin 10)), Q t M := by
    rintro M ⟨ha4, hno1, hnotZ⟩
    obtain ⟨t, ht⟩ := exists_pt10_det_ne_zero hp5 M.2 hno1 hnotZ
    refine ⟨t, Finset.mem_univ _, ?_⟩
    let g1 := g1Pt (p := p) t
    have hg1det : g1.det = 1 := det_g1Pt t
    have hg1ne : g1.det ≠ 0 := by rw [hg1det]; exact one_ne_zero
    let N : MatTriple (ZMod p) := sl3Act g1 1 M.1
    have hNsym : IsSymTriple N := isSymTriple_sl3Act g1 1 M.2
    have hN0 : N 0 = (pts10 t 0 : ZMod p) • M.1 0 + (pts10 t 1 : ZMod p) • M.1 1 +
        (pts10 t 2 : ZMod p) • M.1 2 := by
      have h2eq : (pts10 t 2 : ZMod p) = 1 := by rw [pts10_col2]; simp
      simp [N, g1, g1Pt, sl3Act, Fin.sum_univ_three, h2eq]
    have hdet0 : (N 0).det ≠ 0 := by rw [hN0]; exact ht
    have hNno1 : ∀ w : Fin 3 → ZMod p, w ≠ 0 →
        (w 0 • N 0 + w 1 • N 1 + w 2 • N 2).adjugate ≠ 0 := by
      intro w hw
      let w' : Fin 3 → ZMod p := g1.transpose *ᵥ w
      have hw' : w' ≠ 0 := fun h => hw (by
        have hgt : g1.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hg1ne
        have := congrArg (g1.transpose⁻¹ *ᵥ ·) h
        simpa [w', Matrix.mulVec_mulVec, inv_mul_of_det_ne_zero' hgt] using this)
      have hcomb : w 0 • N 0 + w 1 • N 1 + w 2 • N 2 =
          w' 0 • M.1 0 + w' 1 • M.1 1 + w' 2 • M.1 2 := by
        ext r c
        simp only [N, w', sl3Act, Matrix.add_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_one,
          Fin.sum_univ_three, smul_eq_mul]
        ring
      rw [hcomb]; exact hno1 w' hw'
    have hNnotZ : ¬ IsInNodalCodim2 N := by
      intro hNZ
      apply hnotZ
      have hMeq : M.1 = sl3Act g1⁻¹ 1 N := by
        simp only [N, sl3Act_mul_assoc, inv_mul_of_det_ne_zero' hg1ne, one_mul, sl3Act_one]
      rw [hMeq]
      exact isInNodalCodim2_sl3Act (by simp) hNZ
    have hNdet6 : (adj6x6 N).det = 0 := by
      have ha4N : a4Int N = 0 := by
        rw [a4Int_sl3Act g1 1 M.2, hg1det]; simp [ha4]
      simpa [a4Int] using ha4N
    have hdim_ge1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker (adj6x6 N).mulVecLin) := by
      obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hNdet6
      have hmem : v ∈ LinearMap.ker (adj6x6 N).mulVecLin := hv0
      have hle := Submodule.finrank_mono
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
      rwa [finrank_span_singleton hvne] at hle
    have hdim_ne1 : Module.finrank (ZMod p) (LinearMap.ker (adj6x6 N).mulVecLin) ≠ 1 := by
      intro hdim1
      obtain ⟨w, hwne, hadj, _⟩ := ker_adj6x6_rank1_of_dim_one h2 hNsym hdim1
      exact hNno1 w hwne hadj
    have hdim_ge2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.ker (adj6x6 N).mulVecLin) := by omega
    exact ⟨hdet0, piece5_col2_in_span_three hNsym hdet0 hNno1 hNnotZ hdim_ge2⟩
  have hbound : ∀ t ∈ (Finset.univ : Finset (Fin 10)),
      Fintype.card {M : SymTriple (ZMod p) // Q t M} ≤ p ^ 15 := by
    intro t _
    have hg1 : (g1Pt (p := p) t).det ≠ 0 := by rw [det_g1Pt]; exact one_ne_zero
    have hg2 : (1 : Matrix (Fin 3) (Fin 3) (ZMod p)).det ≠ 0 := by simp
    let Tpred : SymTriple (ZMod p) → Prop := fun N =>
      (N.1 0).det ≠ 0 ∧ ∃ a b c : ZMod p,
        N.1 2 = a • N.1 0 + b • N.1 1 + c • (N.1 1 * (N.1 0)⁻¹ * N.1 1)
    rw [show Fintype.card {M : SymTriple (ZMod p) // Q t M} =
          Fintype.card {M : SymTriple (ZMod p) // Tpred (symTripleActEquiv hg1 hg2 M)} from rfl,
      card_symTriple_sl3Act_eq hg1 hg2 Tpred]
    let S : Finset (Fin 3 → ZMod p) := Finset.univ
    let Qabc : (Fin 3 → ZMod p) → SymTriple (ZMod p) → Prop := fun v N =>
      (N.1 0).det ≠ 0 ∧
      N.1 2 = v 0 • N.1 0 + v 1 • N.1 1 + v 2 • (N.1 1 * (N.1 0)⁻¹ * N.1 1)
    have hcov : ∀ N : SymTriple (ZMod p), Tpred N → ∃ v ∈ S, Qabc v N := by
      rintro N ⟨hdet, a, b, c, hN2⟩
      exact ⟨![a, b, c], Finset.mem_univ _, hdet, hN2⟩
    have hbnd : ∀ v ∈ S, Fintype.card {N : SymTriple (ZMod p) // Qabc v N} ≤ p ^ 12 := by
      intro v _
      let f : {N : SymTriple (ZMod p) // Qabc v N} → Fin 2 → Fin 6 → ZMod p :=
        fun N i => vec6OfSymMat (N.1.1 ⟨i.1, by omega⟩)
      have hinj : Function.Injective f := by
        intro X Y hXY
        have h0 : X.1.1 0 = Y.1.1 0 := by
          rw [← symMatOfVec6_vec6OfSymMat (X.1.2 0), ← symMatOfVec6_vec6OfSymMat (Y.1.2 0)]
          exact congrArg symMatOfVec6 (congrFun hXY 0)
        have h1 : X.1.1 1 = Y.1.1 1 := by
          rw [← symMatOfVec6_vec6OfSymMat (X.1.2 1), ← symMatOfVec6_vec6OfSymMat (Y.1.2 1)]
          exact congrArg symMatOfVec6 (congrFun hXY 1)
        apply Subtype.ext; apply Subtype.ext; ext i r c
        match i with
        | 0 => rw [h0]
        | 1 => rw [h1]
        | 2 => rw [X.2.2, Y.2.2, h0, h1]
      calc Fintype.card _
          ≤ Fintype.card (Fin 2 → Fin 6 → ZMod p) := Fintype.card_le_of_injective f hinj
        _ = p ^ 12 := by
            rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
              Fintype.card_fin]; ring
    calc Fintype.card {N : SymTriple (ZMod p) // Tpred N}
        ≤ S.card * p ^ 12 := card_subtype_le_of_cover_finset S Qabc (p ^ 12) hcov hbnd
      _ = p ^ 15 := by simp [S, ZMod.card]; ring
  calc Fintype.card _
      ≤ (Finset.univ : Finset (Fin 10)).card * p ^ 15 :=
        card_subtype_le_of_cover_finset Finset.univ Q (p ^ 15) hcover hbound
    _ = 10 * p ^ 15 := by simp

/-! ### Section 6: Headline Singular Locus Bounds (`≤ 12 * p^16 ≤ 14 * p^16` for all `p ≥ 5`) -/

/-- **Sharp Singular Locus Cardinality Bound**: for every prime `p ≥ 5`, the singular locus
`Σ_p = {M ∈ V(𝔽_p) | a4Int M = 0 ∧ grad a4Int M = 0}` has cardinality at most `12 * p ^ 16`. -/
theorem card_a4_sing_le_twelve (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    Fintype.card {M : SymTriple (ZMod p) // IsA4Sing p M.1} ≤ 12 * p ^ 16 := by
  classical
  have hp2 : p ≠ 2 := by omega
  let P1 : SymTriple (ZMod p) → Prop := fun M =>
    ∃ w : Fin 3 → ZMod p, w ≠ 0 ∧ w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 = 0
  let P23 : SymTriple (ZMod p) → Prop := fun M =>
    IsA4Sing p M.1 ∧
    ∃ w : Fin 3 → ZMod p, w ≠ 0 ∧
      (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate = 0 ∧
      w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 ≠ 0
  let P4 : SymTriple (ZMod p) → Prop := fun M => IsInNodalCodim2 M.1
  let P5 : SymTriple (ZMod p) → Prop := fun M =>
    a4Int M.1 = 0 ∧
    (∀ w : Fin 3 → ZMod p, w ≠ 0 →
      (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate ≠ 0) ∧
    ¬ IsInNodalCodim2 M.1
  have hcov : ∀ M : SymTriple (ZMod p), IsA4Sing p M.1 →
      (P1 M ∨ P23 M) ∨ (P4 M ∨ P5 M) := by
    intro M hSing
    by_cases h1 : P1 M
    · exact Or.inl (Or.inl h1)
    · by_cases h23 : ∃ w : Fin 3 → ZMod p, w ≠ 0 ∧
          (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate = 0
      · obtain ⟨w, hw, hadj⟩ := h23
        have hne : w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 ≠ 0 :=
          fun h0 => h1 ⟨w, hw, h0⟩
        exact Or.inl (Or.inr ⟨hSing, w, hw, hadj, hne⟩)
      · push Not at h23
        by_cases h4 : P4 M
        · exact Or.inr (Or.inl h4)
        · exact Or.inr (Or.inr ⟨hSing.1, h23, h4⟩)
  have hsum : Fintype.card {M : SymTriple (ZMod p) // IsA4Sing p M.1} ≤
      (p ^ 2 + p + 1) * p ^ 12 +
      (p ^ 2 + p + 1) * (p ^ 3 - 1) * ((p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11) +
      (p ^ 2 + p + 1) ^ 2 * p ^ 12 + 10 * p ^ 15 := by
    let s0 := (Finset.univ : Finset (SymTriple (ZMod p))).filter (fun M => IsA4Sing p M.1)
    let s1 := (Finset.univ : Finset (SymTriple (ZMod p))).filter P1
    let s23 := (Finset.univ : Finset (SymTriple (ZMod p))).filter P23
    let s4 := (Finset.univ : Finset (SymTriple (ZMod p))).filter P4
    let s5 := (Finset.univ : Finset (SymTriple (ZMod p))).filter P5
    have hsub : s0 ⊆ (s1 ∪ s23) ∪ (s4 ∪ s5) := by
      intro M hM
      rw [Finset.mem_filter] at hM
      rcases hcov M hM.2 with (h | h) | (h | h)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have h0eq : Fintype.card {M : SymTriple (ZMod p) // IsA4Sing p M.1} = s0.card := by
      rw [← Fintype.card_subtype]
    have hc1 : s1.card ≤ (p ^ 2 + p + 1) * p ^ 12 := by
      rw [← Fintype.card_subtype]
      exact (Fintype.card_congr (Equiv.refl _)).le.trans (card_piece1_le p)
    have hc23 : s23.card ≤
        (p ^ 2 + p + 1) * (p ^ 3 - 1) * ((p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11) := by
      rw [← Fintype.card_subtype]
      exact (Fintype.card_congr (Equiv.refl _)).le.trans (card_pieces23_le hp2)
    have hc4 : s4.card ≤ (p ^ 2 + p + 1) ^ 2 * p ^ 12 := by
      rw [← Fintype.card_subtype]
      exact (Fintype.card_congr (Equiv.refl _)).le.trans (card_nodalCodim2_le p)
    have hc5 : s5.card ≤ 10 * p ^ 15 := by
      rw [← Fintype.card_subtype]
      exact (Fintype.card_congr (Equiv.refl _)).le.trans (card_piece5_le hp5)
    calc Fintype.card {M : SymTriple (ZMod p) // IsA4Sing p M.1}
        = s0.card := h0eq
      _ ≤ ((s1 ∪ s23) ∪ (s4 ∪ s5)).card := Finset.card_le_card hsub
      _ ≤ (s1 ∪ s23).card + (s4 ∪ s5).card := Finset.card_union_le _ _
      _ ≤ (s1.card + s23.card) + (s4.card + s5.card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ ((p ^ 2 + p + 1) * p ^ 12 +
            (p ^ 2 + p + 1) * (p ^ 3 - 1) * ((p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11)) +
          ((p ^ 2 + p + 1) ^ 2 * p ^ 12 + 10 * p ^ 15) :=
          Nat.add_le_add (Nat.add_le_add hc1 hc23) (Nat.add_le_add hc4 hc5)
      _ = (p ^ 2 + p + 1) * p ^ 12 +
          (p ^ 2 + p + 1) * (p ^ 3 - 1) * ((p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11) +
          (p ^ 2 + p + 1) ^ 2 * p ^ 12 + 10 * p ^ 15 := by ring
  have hQ : p ^ 2 + p + 1 ≤ 2 * p ^ 2 := by nlinarith
  have hsub : p ^ 3 - 1 ≤ p ^ 3 := Nat.sub_le _ _
  have h43 : p ^ 4 + p ^ 3 ≤ 2 * p ^ 4 := by nlinarith [pow_nonneg (Nat.zero_le p) 3]
  have hb1 : (p ^ 2 + p + 1) * p ^ 12 ≤ p ^ 16 := by
    calc (p ^ 2 + p + 1) * p ^ 12 ≤ (2 * p ^ 2) * p ^ 12 := Nat.mul_le_mul_right _ hQ
      _ = 2 * p ^ 14 := by ring
      _ ≤ p ^ 2 * p ^ 14 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = p ^ 16 := by ring
  have hb23 : (p ^ 2 + p + 1) * (p ^ 3 - 1) * ((p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11) ≤
      5 * p ^ 16 := by
    have hprod : (p ^ 2 + p + 1) * (p ^ 3 - 1) ≤ 2 * p ^ 5 := by
      calc (p ^ 2 + p + 1) * (p ^ 3 - 1)
          ≤ (2 * p ^ 2) * p ^ 3 := Nat.mul_le_mul hQ hsub
        _ = 2 * p ^ 5 := by ring
    calc (p ^ 2 + p + 1) * (p ^ 3 - 1) * ((p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11)
        ≤ (2 * p ^ 5) * ((2 * p ^ 4) * p ^ 6 + 2 * p ^ 11) :=
          Nat.mul_le_mul hprod (Nat.add_le_add_right (Nat.mul_le_mul_right _ h43) _)
      _ = 4 * p ^ 15 + 4 * p ^ 16 := by ring
      _ ≤ p * p ^ 15 + 4 * p ^ 16 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = 5 * p ^ 16 := by ring
  have hb4 : (p ^ 2 + p + 1) ^ 2 * p ^ 12 ≤ 4 * p ^ 16 := by
    calc (p ^ 2 + p + 1) ^ 2 * p ^ 12
        ≤ (2 * p ^ 2) ^ 2 * p ^ 12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 2)
      _ = 4 * p ^ 16 := by ring
  have hb5 : 10 * p ^ 15 ≤ 2 * p ^ 16 := by
    calc 10 * p ^ 15 ≤ (2 * p) * p ^ 15 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * p ^ 16 := by ring
  omega

/-- **Singular Locus Cardinality Bound (`≤ 14 * p^16`)**: for every prime `p ≥ 5`, the singular
locus `Σ_p = {M ∈ V(𝔽_p) | a4Int M = 0 ∧ grad a4Int M = 0}` has cardinality at most
`14 * p ^ 16`. -/
theorem card_a4_sing_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    Fintype.card {M : SymTriple (ZMod p) // IsA4Sing p M.1} ≤ 14 * p ^ 16 :=
  (card_a4_sing_le_twelve p hp5).trans (Nat.mul_le_mul_right _ (by decide))

end

end Papers.bhargava_ho_line2180_disproof
