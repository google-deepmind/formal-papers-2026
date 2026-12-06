module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.bhargava_ho_line2180_disproof.AdjugateInvariants
public import Papers.bhargava_ho_line2180_disproof.DerivA4

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure Linear-Algebra Rank-1 Kernel Theorem (`ker_adj6x6_rank1_of_dim_one`)

Over any field `k` with `(2 : k) ≠ 0`, if a symmetric triple `M : MatTriple k` satisfies
`finrank k (LinearMap.ker (adj6x6 M).mulVecLin) = 1`, then every nonzero kernel vector represents
a rank-1 symmetric matrix `c • quadVec (w 0) (w 1) (w 2)` for a unique projective point `[w]`,
and `w 0 • M 0 + w 1 • M 1 + w 2 • M 2` has exact rank 1 (`adj = 0, ≠ 0`).
-/

public section

namespace Papers.bhargava_ho_line2180_disproof

open scoped BigOperators Matrix

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

private lemma forall_fin6 {P : Fin 6 → Prop} :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
   fun ⟨h0, h1, h2, h3, h4, h5⟩ i => match i with
     | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5⟩

private lemma inv_det_ne_zero {k : Type*} [Field k] {A : Matrix (Fin 3) (Fin 3) k}
    (h : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero h

private lemma isUnit_of_det_ne_zero {k : Type*} [Field k] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) k} (h : A.det ≠ 0) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)

private lemma mul_inv_of_det_ne_zero {k : Type*} [Field k] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) k} (h : A.det ≠ 0) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h)

private lemma inv_mul_of_det_ne_zero {k : Type*} [Field k] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) k} (h : A.det ≠ 0) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h)

private lemma finrank_ker_adj6x6_sl3Act {k : Type*} [Field k]
    {g1 g2 : Matrix (Fin 3) (Fin 3) k} (hg1 : g1.det ≠ 0) (hg2 : g2.det ≠ 0)
    {M : MatTriple k} (hM : IsSymTriple M) :
    Module.finrank k (LinearMap.ker (adj6x6 (sl3Act g1 g2 M)).mulVecLin) =
      Module.finrank k (LinearMap.ker (adj6x6 M).mulVecLin) := by
  have hL : (leftSym6 g2).det ≠ 0 := by rw [det_leftSym6]; exact pow_ne_zero 8 hg2
  have hR : (rightSym6 g1).det ≠ 0 := by rw [det_rightSym6]; exact pow_ne_zero 4 hg1
  have hfac := adj6x6_sl3Act g1 g2 hM
  let e : LinearMap.ker (adj6x6 (sl3Act g1 g2 M)).mulVecLin ≃ₗ[k]
      LinearMap.ker (adj6x6 M).mulVecLin :=
    { toFun := fun v => ⟨rightSym6 g1 *ᵥ v.1, by
        have hv : (leftSym6 g2 * adj6x6 M * rightSym6 g1) *ᵥ v.1 = 0 :=
          (congrArg (· *ᵥ v.1) hfac.symm).trans v.2
        have hv2 := congrArg ((leftSym6 g2)⁻¹ *ᵥ ·) hv
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_zero] at hv2
        rw [← Matrix.mul_assoc (leftSym6 g2)⁻¹, inv_mul_of_det_ne_zero hL, one_mul] at hv2
        simpa [Matrix.mulVec_mulVec] using hv2⟩
      invFun := fun w => ⟨(rightSym6 g1)⁻¹ *ᵥ w.1, by
        have hw0 : adj6x6 M *ᵥ w.1 = 0 := w.2
        change (adj6x6 (sl3Act g1 g2 M)) *ᵥ ((rightSym6 g1)⁻¹ *ᵥ w.1) = 0
        rw [hfac, Matrix.mulVec_mulVec, Matrix.mul_assoc (leftSym6 g2 * adj6x6 M),
          mul_inv_of_det_ne_zero hR, Matrix.mul_one, ← Matrix.mulVec_mulVec, hw0,
          Matrix.mulVec_zero]⟩
      left_inv := fun v => Subtype.ext (by
        simp [Matrix.mulVec_mulVec, inv_mul_of_det_ne_zero hR])
      right_inv := fun w => Subtype.ext (by
        simp [Matrix.mulVec_mulVec, mul_inv_of_det_ne_zero hR])
      map_add' := fun u v => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun c v => Subtype.ext (by simp [Matrix.mulVec_smul]) }
  exact e.finrank_eq

private lemma exists_congruence_diag_sym3 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (C : Matrix (Fin 3) (Fin 3) k) (hC : C.transpose = C) :
    ∃ (P : Matrix (Fin 3) (Fin 3) k) (d : Fin 3 → k),
      P.det ≠ 0 ∧ P.transpose * C * P = Matrix.diagonal d := by
  have hstep1 : ∀ (A : Matrix (Fin 3) (Fin 3) k), A.transpose = A →
      ∃ (Q : Matrix (Fin 3) (Fin 3) k), Q.det ≠ 0 ∧
        (Q.transpose * A * Q = 0 ∨ (Q.transpose * A * Q) 0 0 ≠ 0) := by
    intro A hA
    by_cases h00 : A 0 0 ≠ 0
    · exact ⟨1, by simp, Or.inr (by simpa using h00)⟩
    push Not at h00
    by_cases h11 : A 1 1 ≠ 0
    · let Q : Matrix (Fin 3) (Fin 3) k := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
      refine ⟨Q, ?_, Or.inr ?_⟩
      · rw [Matrix.det_fin_three]; simp only [Q, Matrix.cons_val]; norm_num
      · have hval : (Q.transpose * A * Q) 0 0 = A 1 1 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
          simp [Q]
        rwa [hval]
    push Not at h11
    by_cases h22 : A 2 2 ≠ 0
    · let Q : Matrix (Fin 3) (Fin 3) k := ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
      refine ⟨Q, ?_, Or.inr ?_⟩
      · rw [Matrix.det_fin_three]; simp only [Q, Matrix.cons_val]; norm_num
      · have hval : (Q.transpose * A * Q) 0 0 = A 2 2 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
          simp [Q]
        rwa [hval]
    push Not at h22
    have h10 : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
    have h20 : A 2 0 = A 0 2 := congrFun (congrFun hA 0) 2
    have h21 : A 2 1 = A 1 2 := congrFun (congrFun hA 1) 2
    by_cases h01 : A 0 1 ≠ 0
    · let Q : Matrix (Fin 3) (Fin 3) k := ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
      refine ⟨Q, ?_, Or.inr ?_⟩
      · rw [Matrix.det_fin_three]; simp only [Q, Matrix.cons_val]; norm_num
      · have hval : (Q.transpose * A * Q) 0 0 = 2 * A 0 1 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
          simp only [Q, Matrix.cons_val, h00, h11, h10]; ring
        rw [hval]; exact mul_ne_zero h2 h01
    push Not at h01
    by_cases h02 : A 0 2 ≠ 0
    · let Q : Matrix (Fin 3) (Fin 3) k := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
      refine ⟨Q, ?_, Or.inr ?_⟩
      · rw [Matrix.det_fin_three]; simp only [Q, Matrix.cons_val]; norm_num
      · have hval : (Q.transpose * A * Q) 0 0 = 2 * A 0 2 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
          simp only [Q, Matrix.cons_val, h00, h22, h20]; ring
        rw [hval]; exact mul_ne_zero h2 h02
    push Not at h02
    by_cases h12 : A 1 2 ≠ 0
    · let Q : Matrix (Fin 3) (Fin 3) k := ![![0, 0, 1], ![1, 1, 0], ![1, 0, 0]]
      refine ⟨Q, ?_, Or.inr ?_⟩
      · rw [Matrix.det_fin_three]; simp only [Q, Matrix.cons_val]; norm_num
      · have hval : (Q.transpose * A * Q) 0 0 = 2 * A 1 2 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
          simp only [Q, Matrix.cons_val, h11, h22, h21]; ring
        rw [hval]; exact mul_ne_zero h2 h12
    push Not at h12
    refine ⟨1, by simp, Or.inl ?_⟩
    ext i j; simp only [Matrix.transpose_one, one_mul, mul_one, Matrix.zero_apply]
    revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp [h00, h11, h22, h01, h02, h12, h10, h20, h21]
  obtain ⟨Q1, hQ1det, hQ1⟩ := hstep1 C hC
  rcases hQ1 with hzero | hA00
  · exact ⟨Q1, 0, hQ1det, by simpa using hzero⟩
  let A := Q1.transpose * C * Q1
  have hA00' : A 0 0 ≠ 0 := hA00
  have hAsym : A.transpose = A := by
    simp [A, Matrix.transpose_mul, hC, Matrix.mul_assoc]
  have hA10 : A 1 0 = A 0 1 := congrFun (congrFun hAsym 0) 1
  have hA20 : A 2 0 = A 0 2 := congrFun (congrFun hAsym 0) 2
  have hA21 : A 2 1 = A 1 2 := congrFun (congrFun hAsym 1) 2
  let U1 : Matrix (Fin 3) (Fin 3) k :=
    ![![1, -(A 0 1 / A 0 0), -(A 0 2 / A 0 0)], ![0, 1, 0], ![0, 0, 1]]
  have hU1det : U1.det ≠ 0 := by
    have : U1.det = 1 := by rw [Matrix.det_fin_three]; simp [U1]
    rw [this]; exact one_ne_zero
  let B := U1.transpose * A * U1
  have hBsym : B.transpose = B := by
    simp [B, Matrix.transpose_mul, hAsym, Matrix.mul_assoc]
  have hB01 : B 0 1 = 0 := by
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    simp only [U1, Matrix.cons_val, hA10, hA20]
    field_simp [hA00']; ring
  have hB02 : B 0 2 = 0 := by
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    simp only [U1, Matrix.cons_val, hA10, hA20]
    field_simp [hA00']; ring
  have hB10' : B 1 0 = B 0 1 := congrFun (congrFun hBsym 0) 1
  have hB20' : B 2 0 = B 0 2 := congrFun (congrFun hBsym 0) 2
  have hB10 : B 1 0 = 0 := hB10'.trans hB01
  have hB20 : B 2 0 = 0 := hB20'.trans hB02
  have hB21 : B 2 1 = B 1 2 := congrFun (congrFun hBsym 1) 2
  have hstep2 : ∃ (Q2 : Matrix (Fin 3) (Fin 3) k),
      Q2.det ≠ 0 ∧ Q2 0 0 = 1 ∧ Q2 0 1 = 0 ∧ Q2 0 2 = 0 ∧ Q2 1 0 = 0 ∧ Q2 2 0 = 0 ∧
      ((Q2.transpose * B * Q2) 1 2 = 0) := by
    by_cases h11 : B 1 1 ≠ 0
    · let U2 : Matrix (Fin 3) (Fin 3) k := ![![1, 0, 0], ![0, 1, -(B 1 2 / B 1 1)], ![0, 0, 1]]
      refine ⟨U2, ?_, by simp [U2], by simp [U2], by simp [U2], by simp [U2], by simp [U2], ?_⟩
      · have : U2.det = 1 := by rw [Matrix.det_fin_three]; simp [U2]
        rw [this]; exact one_ne_zero
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        simp only [U2, Matrix.cons_val, hB01, hB02, hB10, hB20]
        field_simp [h11]; ring
    push Not at h11
    by_cases h22 : B 2 2 ≠ 0
    · let S : Matrix (Fin 3) (Fin 3) k := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
      let U2 : Matrix (Fin 3) (Fin 3) k := ![![1, 0, 0], ![0, 1, -(B 1 2 / B 2 2)], ![0, 0, 1]]
      refine ⟨S * U2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul]
        have hS : S.det = -1 := by rw [Matrix.det_fin_three]; simp [S]
        have hU : U2.det = 1 := by rw [Matrix.det_fin_three]; simp [U2]
        rw [hS, hU]; norm_num
      · simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [S, U2]
      · simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [S, U2]
      · simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [S, U2]
      · simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [S, U2]
      · simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [S, U2]
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        simp only [S, U2, Matrix.cons_val, hB01, hB02, hB10, hB20, h11, hB21]
        field_simp [h22]; ring
    push Not at h22
    by_cases h12 : B 1 2 ≠ 0
    · let T : Matrix (Fin 3) (Fin 3) k := ![![1, 0, 0], ![0, 1, 1], ![0, 1, -1]]
      refine ⟨T, ?_, by simp [T], by simp [T], by simp [T], by simp [T], by simp [T], ?_⟩
      · have hT : T.det = -2 := by rw [Matrix.det_fin_three]; simp [T]; ring
        rw [hT]; exact neg_ne_zero.mpr h2
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        simp only [T, Matrix.cons_val, hB01, hB02, hB10, hB20, h11, h22, hB21]
        ring
    push Not at h12
    exact ⟨1, by simp, by simp, by simp, by simp, by simp, by simp, by simpa using h12⟩
  obtain ⟨Q2, hQ2det, h00, h01, h02, h10, h20, hD12⟩ := hstep2
  let P := Q1 * U1 * Q2
  let D := P.transpose * C * P
  have hDP : D = Q2.transpose * B * Q2 := by
    simp only [D, P, B, A, Matrix.transpose_mul, Matrix.mul_assoc]
  have hDsym : D.transpose = D := by
    simp [D, Matrix.transpose_mul, hC, Matrix.mul_assoc]
  have hD01 : D 0 1 = 0 := by
    rw [hDP]; simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      h01, h10, h20, hB01, hB02]
  have hD02 : D 0 2 = 0 := by
    rw [hDP]; simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      h02, h10, h20, hB01, hB02]
  have hD12' : D 1 2 = 0 := by rw [hDP]; exact hD12
  refine ⟨P, fun i => D i i, ?_, ?_⟩
  · simp only [P, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hQ1det hU1det) hQ2det
  · ext i j
    change D i j = Matrix.diagonal (fun r => D r r) i j
    have hD10 : D 1 0 = 0 := (congrFun (congrFun hDsym 0) 1).trans hD01
    have hD20 : D 2 0 = 0 := (congrFun (congrFun hDsym 0) 2).trans hD02
    have hD21 : D 2 1 = 0 := (congrFun (congrFun hDsym 1) 2).trans hD12'
    revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp [Matrix.diagonal, hD01, hD02, hD12', hD10, hD20, hD21]


private lemma sym3_adjugate_eq_smul_outer_of_det_zero {k : Type*} [Field k]
    {A : Matrix (Fin 3) (Fin 3) k} (hA : A.transpose = A) (hdet : A.det = 0) :
    ∃ (α : k) (u : Fin 3 → k), A.adjugate = α • Matrix.of (fun i j => u i * u j) := by
  let B := A.adjugate
  have hBsym : B.transpose = B := by rw [Matrix.adjugate_transpose, hA]
  have hBadj : B.adjugate = 0 := by rw [adjugate_adjugate_fin3, hdet, zero_smul]
  have hminor : ∀ i j r c : Fin 3, B i j * B r c = B i c * B r j := by
    have h00 : B 1 1 * B 2 2 - B 1 2 * B 2 1 = 0 := by
      simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hBadj 0) 0
    have h01 : -(B 0 1 * B 2 2) + B 0 2 * B 2 1 = 0 := by
      simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hBadj 0) 1
    have h02 : B 0 1 * B 1 2 - B 0 2 * B 1 1 = 0 := by
      simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hBadj 0) 2
    have h11 : B 0 0 * B 2 2 - B 0 2 * B 2 0 = 0 := by
      simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hBadj 1) 1
    have h12 : -(B 0 0 * B 1 2) + B 0 2 * B 1 0 = 0 := by
      simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hBadj 1) 2
    have h22 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 0 := by
      simpa [Matrix.adjugate_fin_three] using congrFun (congrFun hBadj 2) 2
    have hs10 : B 1 0 = B 0 1 := congrFun (congrFun hBsym 0) 1
    have hs20 : B 2 0 = B 0 2 := congrFun (congrFun hBsym 0) 2
    have hs21 : B 2 1 = B 1 2 := congrFun (congrFun hBsym 1) 2
    simp only [hs10, hs20, hs21] at h00 h01 h02 h11 h12 h22
    intro i j r c
    revert i j r c; simp only [forall_fin3]; repeat' apply And.intro
    all_goals try simp only [hs10, hs20, hs21]
    all_goals
      first
      | ring1
      | linear_combination h00 | linear_combination -h00
      | linear_combination h01 | linear_combination -h01
      | linear_combination h02 | linear_combination -h02
      | linear_combination h11 | linear_combination -h11
      | linear_combination h12 | linear_combination -h12
      | linear_combination h22 | linear_combination -h22
  by_cases hd : ∃ k0 : Fin 3, B k0 k0 ≠ 0
  · obtain ⟨k0, hk0⟩ := hd
    refine ⟨(B k0 k0)⁻¹, fun i => B i k0, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hm := hminor i j k0 k0
    have hsym : B k0 j = B j k0 := congrFun (congrFun hBsym j) k0
    rw [hsym] at hm
    field_simp [hk0]
    linear_combination hm
  · push Not at hd
    refine ⟨0, 0, ?_⟩
    ext i j
    simp only [zero_smul, Matrix.zero_apply]
    have hsq : B i j * B j i = 0 := by
      have hm := hminor i i j j
      rw [hd i, hd j, zero_mul] at hm
      exact hm.symm
    have hsym : B j i = B i j := congrFun (congrFun hBsym i) j
    rw [hsym] at hsq
    exact mul_self_eq_zero.mp hsq

private lemma finrank_ker_ge_two_of_indep {k : Type*} [Field k] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) k} {u v : Fin n → k}
    (hu : A *ᵥ u = 0) (hv : A *ᵥ v = 0) (hu0 : u ≠ 0) (hni : ∀ c : k, v ≠ c • u) :
    2 ≤ Module.finrank k (LinearMap.ker A.mulVecLin) := by
  let f : (Fin 2 → k) →ₗ[k] LinearMap.ker A.mulVecLin :=
    { toFun := fun x => ⟨x 0 • u + x 1 • v, by
        change A *ᵥ (x 0 • u + x 1 • v) = 0
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, smul_zero,
          smul_zero, add_zero]⟩
      map_add' := fun x y => Subtype.ext (by
        simp [Pi.add_apply, add_smul]; abel)
      map_smul' := fun c x => Subtype.ext (by
        simp [Pi.smul_apply, smul_add, mul_smul]) }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx0 : x 0 • u + x 1 • v = 0 := congrArg Subtype.val hx
    by_cases h1 : x 1 = 0
    · rw [h1, zero_smul, add_zero] at hx0
      have h0 : x 0 = 0 := (smul_eq_zero.mp hx0).resolve_right hu0
      ext i; fin_cases i <;> assumption
    · exfalso
      apply hni (-(x 0 / x 1))
      have h2 : x 1 • v = -(x 0 • u) := eq_neg_of_add_eq_zero_right hx0
      have h3 := congrArg ((x 1)⁻¹ • ·) h2
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul] at h3
      simpa [div_eq_inv_mul, neg_smul] using h3
  calc 2 = Module.finrank k (Fin 2 → k) := (Module.finrank_fin_fun k).symm
    _ ≤ Module.finrank k (LinearMap.ker A.mulVecLin) :=
        LinearMap.finrank_le_finrank_of_injective hinj

private lemma finrank_ker_ge_of_range_le {k : Type*} [Field k] {A : Matrix (Fin 6) (Fin 6) k}
    {m : ℕ} (hr : Module.finrank k (LinearMap.range A.mulVecLin) ≤ m) :
    6 - m ≤ Module.finrank k (LinearMap.ker A.mulVecLin) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  omega


private lemma not_finrank_one_of_zero_slice {k : Type*} [Field k] {M : MatTriple k}
    (hM : IsSymTriple M) {w : Fin 3 → k} (hw : w ≠ 0)
    (h0 : w 0 • M 0 + w 1 • M 1 + w 2 • M 2 = 0) :
    Module.finrank k (LinearMap.ker (adj6x6 M).mulVecLin) ≠ 1 := by
  obtain ⟨g1, hg1det, hg1row⟩ := exists_sl3_row2 hw
  have hg1 : g1.det ≠ 0 := by rw [hg1det]; exact one_ne_zero
  let N := sl3Act g1 1 M
  have hN2 : N 2 = 0 := by
    have hrow0 : g1 2 0 = w 0 := congrFun hg1row 0
    have hrow1 : g1 2 1 = w 1 := congrFun hg1row 1
    have hrow2 : g1 2 2 = w 2 := congrFun hg1row 2
    simp only [N, sl3Act, Fin.sum_univ_three, one_mul, Matrix.transpose_one, mul_one,
      hrow0, hrow1, hrow2]
    exact h0
  have he2 : adj6x6 N *ᵥ Pi.single (2 : Fin 6) (1 : k) = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.single_apply]
    revert i; simp only [forall_fin6]; repeat' apply And.intro
    all_goals simp [adj6x6, mulLinQuad, hN2]
  have he4 : adj6x6 N *ᵥ Pi.single (4 : Fin 6) (1 : k) = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.single_apply]
    revert i; simp only [forall_fin6]; repeat' apply And.intro
    all_goals simp [adj6x6, mulLinQuad, hN2]
  have hge2 : 2 ≤ Module.finrank k (LinearMap.ker (adj6x6 N).mulVecLin) :=
    finrank_ker_ge_two_of_indep he2 he4
      (fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 2))
      (fun c h => (one_ne_zero (α := k)) (by simpa using congrFun h 4))
  rw [finrank_ker_adj6x6_sl3Act hg1 (by simp) hM] at hge2
  omega

private lemma not_finrank_one_of_common_nullvec_two {k : Type*} [Field k] {M : MatTriple k}
    (hM : IsSymTriple M) {u : Fin 3 → k} (hu : u ≠ 0)
    (h0 : M 0 *ᵥ u = 0) (h1 : M 1 *ᵥ u = 0) :
    Module.finrank k (LinearMap.ker (adj6x6 M).mulVecLin) ≠ 1 := by
  obtain ⟨g2, hg2det, hg2row⟩ := exists_sl3_row2 hu
  have hg2 : g2.det ≠ 0 := by rw [hg2det]; exact one_ne_zero
  let N := sl3Act 1 g2 M
  have hNsym : IsSymTriple N := isSymTriple_sl3Act 1 g2 hM
  have hN0col : ∀ r : Fin 3, N 0 r 2 = 0 := by
    have hmul : N 0 *ᵥ ![0, 0, 1] = 0 := by
      have hgt : g2.transpose *ᵥ ![0, 0, 1] = u := by
        ext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← hg2row]
      calc N 0 *ᵥ ![0, 0, 1]
          = g2 *ᵥ (M 0 *ᵥ (g2.transpose *ᵥ ![0, 0, 1])) := by
            simp [N, sl3Act, Fin.sum_univ_three, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hgt, h0, Matrix.mulVec_zero]
    intro r
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hmul r
  have hN1col : ∀ r : Fin 3, N 1 r 2 = 0 := by
    have hmul : N 1 *ᵥ ![0, 0, 1] = 0 := by
      have hgt : g2.transpose *ᵥ ![0, 0, 1] = u := by
        ext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← hg2row]
      calc N 1 *ᵥ ![0, 0, 1]
          = g2 *ᵥ (M 1 *ᵥ (g2.transpose *ᵥ ![0, 0, 1])) := by
            simp [N, sl3Act, Fin.sum_univ_three, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hgt, h1, Matrix.mulVec_zero]
    intro r
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hmul r
  let T : (Fin 3 → k) →ₗ[k] (Fin 6 → k) :=
    { toFun := fun x => ![x 0, x 1, 0, x 2, 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  have hTinj : Function.Injective T := fun x y h => by
    ext i; fin_cases i
    · simpa [T] using congrFun h 0
    · simpa [T] using congrFun h 1
    · simpa [T] using congrFun h 3
  let F : (Fin 3 → k) →ₗ[k] k :=
    { toFun := fun x => ((adj6x6 N) *ᵥ T x) 2
      map_add' := fun x y => by simp [map_add, Matrix.mulVec_add]
      map_smul' := fun c x => by simp [map_smul, Matrix.mulVec_smul] }
  have hkerF : ∀ x ∈ LinearMap.ker F, T x ∈ LinearMap.ker (adj6x6 N).mulVecLin := by
    intro x hx
    change (adj6x6 N) *ᵥ T x = 0
    ext i
    by_cases hi : i = 2
    · subst hi; exact hx
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, T, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val, mul_zero, add_zero]
      have h00 := hN0col 0; have h01 := hN0col 1; have h02 := hN0col 2
      have h10 := hN1col 0; have h11 := hN1col 1; have h12 := hN1col 2
      match i with
      | 0 => simp [adj6x6, mulLinQuad, h00, h01, h02, h10, h11, h12]
      | 1 => simp [adj6x6, mulLinQuad, h00, h01, h02, h10, h11, h12]
      | 2 => exact absurd rfl hi
      | 3 => simp [adj6x6, mulLinQuad, h00, h01, h02, h10, h11, h12]
      | 4 => simp [adj6x6, mulLinQuad, h00, h01, h02, h10, h11, h12]
      | 5 => simp [adj6x6, mulLinQuad, h00, h01, h02, h10, h11, h12]
  have hkerFdim : 2 ≤ Module.finrank k (LinearMap.ker F) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker F
    rw [Module.finrank_fin_fun] at hrn
    have hrle : Module.finrank k (LinearMap.range F) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range F)
    omega
  let emb : LinearMap.ker F →ₗ[k] LinearMap.ker (adj6x6 N).mulVecLin :=
    { toFun := fun x => ⟨T x.1, hkerF x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul T c x.1) }
  have hembinj : Function.Injective emb := fun x y h =>
    Subtype.ext (hTinj (congrArg Subtype.val h))
  have hge2 : 2 ≤ Module.finrank k (LinearMap.ker (adj6x6 N).mulVecLin) :=
    hkerFdim.trans (LinearMap.finrank_le_finrank_of_injective hembinj)
  rw [finrank_ker_adj6x6_sl3Act (by simp) hg2 hM] at hge2
  omega

private lemma not_finrank_one_of_two_adj_rel {k : Type*} [Field k] {M : MatTriple k}
    (hM : IsSymTriple M) {d0 d1 : k} (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0)
    (hrel : d0 • (M 0).adjugate + d1 • (M 1).adjugate = 0) :
    Module.finrank k (LinearMap.ker (adj6x6 M).mulVecLin) ≠ 1 := by
  have hA1 : (M 1).adjugate = (-(d0 / d1)) • (M 0).adjugate := by
    have h1 : d1 • (M 1).adjugate = -(d0 • (M 0).adjugate) := eq_neg_of_add_eq_zero_right hrel
    have h2 := congrArg (d1⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hd1, one_smul, smul_neg, smul_smul] at h2
    simpa [div_eq_inv_mul, neg_smul] using h2
  by_cases hdet0 : (M 0).det ≠ 0
  · have h2 := congrArg Matrix.adjugate hA1
    rw [adjugate_adjugate_fin3, Matrix.adjugate_smul, adjugate_adjugate_fin3] at h2
    simp only [Fintype.card_fin, Nat.reduceSub, smul_smul] at h2
    have hdet1 : (M 1).det ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h2
      have hcoeff : (-(d0 / d1)) ^ 2 * (M 0).det ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr (div_ne_zero hd0 hd1))) hdet0
      have hM0zero : M 0 = 0 := (smul_eq_zero.mp h2.symm).resolve_left hcoeff
      exact hdet0 (by rw [hM0zero, Matrix.det_zero])
    let μ : k := (-(d0 / d1)) ^ 2 * (M 0).det / (M 1).det
    have hM1eq : M 1 = μ • M 0 := by
      have h3 := congrArg ((M 1).det⁻¹ • ·) h2
      rw [smul_smul, inv_mul_cancel₀ hdet1, one_smul, smul_smul] at h3
      simpa [μ, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using h3
    exact not_finrank_one_of_zero_slice hM (w := ![-μ, 1, 0])
      (fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 1))
      (by simp [hM1eq, neg_smul])
  · push Not at hdet0
    have hdet1 : (M 1).det = 0 := by
      have h3 := congrArg Matrix.det hA1
      simp only [Matrix.det_adjugate, Matrix.det_smul, Fintype.card_fin, Nat.reduceSub, hdet0,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h3
      exact mul_self_eq_zero.mp (by simpa [sq] using h3)
    by_cases hadj0 : (M 0).adjugate = 0
    · have hadj1 : (M 1).adjugate = 0 := by rw [hA1, hadj0, smul_zero]
      have he0 : adj6x6 M *ᵥ ![1, 0, 0, 0, 0, 0] = 0 := by
        have h := adj6x6_mulVec_diag hM (![1, 0, 0] : Fin 3 → k)
        simp only [Matrix.cons_val, one_smul, zero_smul, add_zero, hadj0] at h
        rw [h]; ext i; fin_cases i <;> rfl
      have he1 : adj6x6 M *ᵥ ![0, 1, 0, 0, 0, 0] = 0 := by
        have h := adj6x6_mulVec_diag hM (![0, 1, 0] : Fin 3 → k)
        simp only [Matrix.cons_val, one_smul, zero_smul, add_zero, hadj1] at h
        rw [h]; ext i; fin_cases i <;> rfl
      have hge2 := finrank_ker_ge_two_of_indep he0 he1
        (fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 0))
        (fun c h => (one_ne_zero (α := k)) (by simpa using congrFun h 1))
      omega
    · have hex : ∃ i j : Fin 3, (M 0).adjugate i j ≠ 0 := by
        by_contra hall; push Not at hall; exact hadj0 (Matrix.ext fun i j => hall i j)
      obtain ⟨i, j, hij⟩ := hex
      let u : Fin 3 → k := fun r => (M 0).adjugate r j
      have hu : u ≠ 0 := fun h => hij (congrFun h i)
      have hu0 : M 0 *ᵥ u = 0 := by
        have hm := Matrix.mul_adjugate (M 0)
        rw [hdet0, zero_smul] at hm
        ext r
        simpa [u, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hm r) j
      have hu1 : M 1 *ᵥ u = 0 := by
        have hm := Matrix.mul_adjugate (M 1)
        rw [hdet1, zero_smul, hA1, Matrix.mul_smul] at hm
        have hnz : -(d0 / d1) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hd0 hd1)
        have hm0 : M 1 * (M 0).adjugate = 0 := (smul_eq_zero.mp hm).resolve_left hnz
        ext r
        simpa [u, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hm0 r) j
      exact not_finrank_one_of_common_nullvec_two hM hu hu0 hu1

private lemma adj6x6_col_eq_vec6 {R : Type*} [CommRing R] {M : MatTriple R} (hM : IsSymTriple M) :
    (∀ i, adj6x6 M i 0 = vec6OfSymMat (M 0).adjugate i) ∧
    (∀ i, adj6x6 M i 1 = vec6OfSymMat (M 1).adjugate i) ∧
    (∀ i, adj6x6 M i 2 = vec6OfSymMat (M 2).adjugate i) ∧
    (∀ i, adj6x6 M i 3 = vec6OfSymMat (adjPolar (M 0) (M 1)) i) ∧
    (∀ i, adj6x6 M i 4 = vec6OfSymMat (adjPolar (M 0) (M 2)) i) ∧
    (∀ i, adj6x6 M i 5 = vec6OfSymMat (adjPolar (M 1) (M 2)) i) := by
  have hsym : ∀ r : Fin 3, M r 1 0 = M r 0 1 ∧ M r 2 0 = M r 0 2 ∧ M r 2 1 = M r 1 2 :=
    fun r => ⟨congrFun (congrFun (hM r) 0) 1, congrFun (congrFun (hM r) 0) 2,
      congrFun (congrFun (hM r) 1) 2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; revert i; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      simp only [adj6x6, mulLinQuad, vec6OfSymMat, Matrix.adjugate_fin_three, Matrix.of_apply,
        Matrix.cons_val, Pi.sub_apply, (hsym 0).1, (hsym 0).2.1, (hsym 0).2.2]
    all_goals ring
  · intro i; revert i; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      simp only [adj6x6, mulLinQuad, vec6OfSymMat, Matrix.adjugate_fin_three, Matrix.of_apply,
        Matrix.cons_val, Pi.sub_apply, (hsym 1).1, (hsym 1).2.1, (hsym 1).2.2]
    all_goals ring
  · intro i; revert i; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      simp only [adj6x6, mulLinQuad, vec6OfSymMat, Matrix.adjugate_fin_three, Matrix.of_apply,
        Matrix.cons_val, Pi.sub_apply, (hsym 2).1, (hsym 2).2.1, (hsym 2).2.2]
    all_goals ring
  · intro i; revert i; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      simp only [adj6x6, mulLinQuad, vec6OfSymMat, adjPolar, Matrix.sub_apply, Matrix.add_apply,
        Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val, Pi.sub_apply,
        (hsym 0).1, (hsym 0).2.1, (hsym 0).2.2, (hsym 1).1, (hsym 1).2.1, (hsym 1).2.2]
      ring
  · intro i; revert i; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      simp only [adj6x6, mulLinQuad, vec6OfSymMat, adjPolar, Matrix.sub_apply, Matrix.add_apply,
        Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val, Pi.sub_apply,
        (hsym 0).1, (hsym 0).2.1, (hsym 0).2.2, (hsym 2).1, (hsym 2).2.1, (hsym 2).2.2]
      ring
  · intro i; revert i; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      simp only [adj6x6, mulLinQuad, vec6OfSymMat, adjPolar, Matrix.sub_apply, Matrix.add_apply,
        Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val, Pi.sub_apply,
        (hsym 1).1, (hsym 1).2.1, (hsym 1).2.2, (hsym 2).1, (hsym 2).2.1, (hsym 2).2.2]
      ring

private lemma not_finrank_one_of_three_adj_rel_two_det_ne_zero {k : Type*} [Field k]
    {M : MatTriple k} (hM : IsSymTriple M) {d0 d1 d2 : k} (hd2 : d2 ≠ 0)
    (hdet0 : (M 0).det ≠ 0) (hdet2 : (M 2).det ≠ 0)
    (hrel : d0 • (M 0).adjugate + d1 • (M 1).adjugate + d2 • (M 2).adjugate = 0) :
    Module.finrank k (LinearMap.ker (adj6x6 M).mulVecLin) ≠ 1 := by
  let T : Matrix (Fin 3) (Fin 3) k := (M 0)⁻¹ * M 1
  have hM1 : M 1 = M 0 * T := by
    simp [T, ← Matrix.mul_assoc, mul_inv_of_det_ne_zero hdet0]
  have hadj0 : (M 0).adjugate = (M 0).det • (M 0)⁻¹ := by
    have hm := Matrix.mul_adjugate (M 0)
    have h2 := congrArg ((M 0)⁻¹ * ·) hm
    rw [← Matrix.mul_assoc, inv_mul_of_det_ne_zero hdet0, one_mul, Matrix.mul_smul,
      Matrix.mul_one] at h2
    exact h2
  have hadj1 : (M 1).adjugate = (M 0).det • (T.adjugate * (M 0)⁻¹) := by
    rw [hM1, adjugate_mul_distrib_fin3, hadj0, Matrix.mul_smul]
  let α : k := -(d0 / d2)
  let β : k := -(d1 / d2)
  let R : Matrix (Fin 3) (Fin 3) k := α • 1 + β • T.adjugate
  have hadj2 : (M 2).adjugate = ((M 0).det • R) * (M 0)⁻¹ := by
    have h1 : d2 • (M 2).adjugate = -(d0 • (M 0).adjugate + d1 • (M 1).adjugate) :=
      eq_neg_of_add_eq_zero_right hrel
    have h2 := congrArg (d2⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hd2, one_smul] at h2
    rw [h2, hadj0, hadj1]
    simp only [R, α, β, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      smul_add, smul_neg, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hd2]; ring
  let Q : Matrix (Fin 3) (Fin 3) k := ((M 0).det / (M 2).det) • R.adjugate
  have hM2 : M 2 = M 0 * Q := by
    have h1 := congrArg Matrix.adjugate hadj2
    simp only [adjugate_adjugate_fin3, adjugate_mul_distrib_fin3, Matrix.adjugate_smul,
      Fintype.card_fin, Nat.reduceSub] at h1
    have hadjinv : (M 0)⁻¹.adjugate = (M 0).det⁻¹ • M 0 := by
      have hm := Matrix.mul_adjugate (M 0)⁻¹
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hm
      have h2 := congrArg (M 0 * ·) hm
      rw [← Matrix.mul_assoc, mul_inv_of_det_ne_zero hdet0, one_mul, Matrix.mul_smul,
        Matrix.mul_one] at h2
      exact h2
    rw [hadjinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
    have h2 := congrArg ((M 2).det⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hdet2, one_smul, smul_smul] at h2
    rw [h2, Matrix.mul_smul]
    congr 1
    field_simp [hdet0, hdet2]
  let KT : Submodule k (Matrix (Fin 3) (Fin 3) k) := Submodule.span k {1, T, T * T}
  have h1mem : (1 : Matrix (Fin 3) (Fin 3) k) ∈ KT := Submodule.subset_span (by simp)
  have hTmem : T ∈ KT := Submodule.subset_span (by simp)
  have hT2mem : T * T ∈ KT := Submodule.subset_span (by simp)
  have hT3mem : T * T * T ∈ KT := by
    rw [cayley_hamilton_fin3 T]
    exact KT.add_mem (KT.sub_mem (KT.smul_mem _ hT2mem) (KT.smul_mem _ hTmem))
      (KT.smul_mem _ h1mem)
  have hT4mem : (T * T) * (T * T) ∈ KT := by
    have hmul : (T * T) * (T * T) = (T * T * T) * T := by simp [Matrix.mul_assoc]
    rw [hmul, cayley_hamilton_fin3 T]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    exact KT.add_mem (KT.sub_mem (KT.smul_mem _ hT3mem) (KT.smul_mem _ hT2mem))
      (KT.smul_mem _ hTmem)
  have hmulKT : ∀ A ∈ KT, ∀ B ∈ KT, A * B ∈ KT := by
    intro A hA B hB
    refine Submodule.span_induction (p := fun X _ => X * B ∈ KT) ?_ ?_ ?_ ?_ hA
    · intro X hX
      refine Submodule.span_induction (p := fun Y _ => X * Y ∈ KT) ?_ ?_ ?_ ?_ hB
      · intro Y hY
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
        rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
        · simpa using h1mem
        · simpa using hTmem
        · simpa using hT2mem
        · simpa using hTmem
        · exact hT2mem
        · simpa [Matrix.mul_assoc] using hT3mem
        · simpa using hT2mem
        · exact hT3mem
        · exact hT4mem
      · simp [KT.zero_mem]
      · intro Y1 Y2 _ _ ih1 ih2; rw [Matrix.mul_add]; exact KT.add_mem ih1 ih2
      · intro c Y _ ih; rw [Matrix.mul_smul]; exact KT.smul_mem c ih
    · simp [KT.zero_mem]
    · intro X1 X2 _ _ ih1 ih2; rw [Matrix.add_mul]; exact KT.add_mem ih1 ih2
    · intro c X _ ih; rw [Matrix.smul_mul]; exact KT.smul_mem c ih
  have hadjKT : ∀ A ∈ KT, A.adjugate ∈ KT := fun A hA => by
    rw [adjugate_fin3_eq_poly A]
    exact KT.add_mem (KT.sub_mem (hmulKT A hA A hA) (KT.smul_mem _ hA)) (KT.smul_mem _ h1mem)
  have hRmem : R ∈ KT := KT.add_mem (KT.smul_mem _ h1mem) (KT.smul_mem _ (hadjKT T hTmem))
  have hQmem : Q ∈ KT := KT.smul_mem _ (hadjKT R hRmem)
  let φ : KT →ₗ[k] (Fin 6 → k) :=
    { toFun := fun X => vec6OfSymMat (X.1 * (M 0).adjugate)
      map_add' := fun X Y => by
        ext i; fin_cases i <;> simp [vec6OfSymMat, Matrix.add_mul]
      map_smul' := fun c X => by
        ext i; fin_cases i <;> simp [vec6OfSymMat] }
  have hcol_in : ∀ j : Fin 6, (fun i => adj6x6 M i j) ∈ LinearMap.range φ := by
    have hM0eq : M 0 = M 0 * (1 : Matrix (Fin 3) (Fin 3) k) := (Matrix.mul_one _).symm
    have hcol_adj : ∀ (A : Matrix (Fin 3) (Fin 3) k), A ∈ KT →
        vec6OfSymMat (M 0 * A).adjugate ∈ LinearMap.range φ := fun A hA =>
      ⟨⟨A.adjugate, hadjKT A hA⟩, by simp [φ, adjugate_mul_distrib_fin3]⟩
    have hcol_pol : ∀ (A B : Matrix (Fin 3) (Fin 3) k), A ∈ KT → B ∈ KT →
        vec6OfSymMat (adjPolar (M 0 * A) (M 0 * B)) ∈ LinearMap.range φ := fun A B hA hB => by
      refine ⟨⟨adjPolar A B, KT.sub_mem (KT.sub_mem (hadjKT _ (KT.add_mem hA hB))
        (hadjKT A hA)) (hadjKT B hB)⟩, ?_⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, adjPolar, ← Matrix.mul_add,
        adjugate_mul_distrib_fin3, Matrix.sub_mul]
    have hcols := adj6x6_col_eq_vec6 hM
    intro j
    match j with
    | 0 => rw [funext hcols.1, hM0eq]; exact hcol_adj 1 h1mem
    | 1 => rw [funext hcols.2.1, hM1]; exact hcol_adj T hTmem
    | 2 => rw [funext hcols.2.2.1, hM2]; exact hcol_adj Q hQmem
    | 3 => rw [funext hcols.2.2.2.1, hM0eq, hM1]; exact hcol_pol 1 T h1mem hTmem
    | 4 => rw [funext hcols.2.2.2.2.1, hM0eq, hM2]; exact hcol_pol 1 Q h1mem hQmem
    | 5 => rw [funext hcols.2.2.2.2.2, hM1, hM2]; exact hcol_pol T Q hTmem hQmem
  have hrange_le : LinearMap.range (adj6x6 M).mulVecLin ≤ LinearMap.range φ := by
    rintro _ ⟨v, rfl⟩
    have hsum : (adj6x6 M).mulVecLin v = ∑ j : Fin 6, v j • (fun i => adj6x6 M i j) := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcol_in j)
  have hKTle : Module.finrank k KT ≤ 3 := by
    let ψ : (Fin 3 → k) →ₗ[k] Matrix (Fin 3) (Fin 3) k :=
      { toFun := fun x => x 0 • 1 + x 1 • T + x 2 • (T * T)
        map_add' := fun x y => by simp [add_smul]; abel
        map_smul' := fun c x => by simp [smul_add, mul_smul] }
    have hle : KT ≤ LinearMap.range ψ := by
      rw [Submodule.span_le]
      rintro X (rfl | rfl | rfl)
      · exact ⟨![1, 0, 0], by simp [ψ]⟩
      · exact ⟨![0, 1, 0], by simp [ψ]⟩
      · exact ⟨![0, 0, 1], by simp [ψ]⟩
    calc Module.finrank k KT
        ≤ Module.finrank k (LinearMap.range ψ) := Submodule.finrank_mono hle
      _ ≤ Module.finrank k (Fin 3 → k) := LinearMap.finrank_range_le ψ
      _ = 3 := Module.finrank_fin_fun k
  have hrle : Module.finrank k (LinearMap.range (adj6x6 M).mulVecLin) ≤ 3 := by
    calc Module.finrank k (LinearMap.range (adj6x6 M).mulVecLin)
        ≤ Module.finrank k (LinearMap.range φ) := Submodule.finrank_mono hrange_le
      _ ≤ Module.finrank k KT := LinearMap.finrank_range_le φ
      _ ≤ 3 := hKTle
  have hge3 := finrank_ker_ge_of_range_le hrle
  omega

private lemma outer_collinear_of_sum_three_zero {k : Type*} [Field k]
    {β0 β1 β2 : k} {u0 u1 u2 : Fin 3 → k}
    (hβ0 : β0 ≠ 0) (hβ1 : β1 ≠ 0) (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0)
    (hsum : β0 • Matrix.of (fun i j => u0 i * u0 j) +
      β1 • Matrix.of (fun i j => u1 i * u1 j) +
      β2 • Matrix.of (fun i j => u2 i * u2 j) = 0) :
    ∃ c : k, u1 = c • u0 := by
  have hmul : ∀ w : Fin 3 → k,
      (β0 * (u0 ⬝ᵥ w)) • u0 + (β1 * (u1 ⬝ᵥ w)) • u1 + (β2 * (u2 ⬝ᵥ w)) • u2 = 0 := by
    intro w
    ext i
    have hi := congrFun (congrArg (· *ᵥ w) hsum) i
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.zero_mulVec] at hi
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, Fin.sum_univ_three] at hi ⊢
    linear_combination hi
  have hcol01 : ∃ c : k, u1 = c • u0 := by
    by_contra hni
    push Not at hni
    have hexpair : ∃ r s : Fin 3, u0 r * u1 s - u0 s * u1 r ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨r, hr⟩ : ∃ r : Fin 3, u0 r ≠ 0 := by
        by_contra h; push Not at h; exact hu0 (funext h)
      apply hni (u1 r / u0 r)
      ext s
      have h0 := hall r s
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hr]
      linear_combination h0
    obtain ⟨r, s, hrs⟩ := hexpair
    let Δ := u0 r * u1 s - u0 s * u1 r
    let w0 : Fin 3 → k := fun t => if t = r then u1 s / Δ else if t = s then -(u1 r / Δ) else 0
    let w1 : Fin 3 → k := fun t => if t = r then -(u0 s / Δ) else if t = s then u0 r / Δ else 0
    have hdots : u0 ⬝ᵥ w0 = 1 ∧ u1 ⬝ᵥ w0 = 0 ∧ u0 ⬝ᵥ w1 = 0 ∧ u1 ⬝ᵥ w1 = 1 := by
      have hrne : r ≠ s := fun h => hrs (by subst h; ring)
      have hdot : ∀ (v : Fin 3 → k) (a b : k),
          v ⬝ᵥ (fun t => if t = r then a else if t = s then b else 0) = v r * a + v s * b := by
        intro v a b
        change ∑ t : Fin 3, v t * (if t = r then a else if t = s then b else 0) = v r * a + v s * b
        rw [Finset.sum_eq_add r s hrne]
        · simp [hrne.symm]
        · rintro t _ ⟨htr, hts⟩; simp [htr, hts]
        · intro hr'; exact absurd (Finset.mem_univ r) hr'
        · intro hs'; exact absurd (Finset.mem_univ s) hs'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hdot, mul_neg, ← mul_div_assoc, ← mul_div_assoc, ← sub_eq_add_neg, ← sub_div]
        exact div_self hrs
      · rw [hdot]; ring
      · rw [hdot]; ring
      · rw [hdot, mul_neg, ← mul_div_assoc, ← mul_div_assoc, add_comm, ← sub_eq_add_neg,
          ← sub_div, mul_comm (u1 s), mul_comm (u1 r)]
        exact div_self hrs
    have hm0 := hmul w0
    rw [hdots.1, hdots.2.1, mul_one, mul_zero, zero_smul, add_zero] at hm0
    have hm1 := hmul w1
    rw [hdots.2.2.1, hdots.2.2.2, mul_zero, mul_one, zero_smul, zero_add] at hm1
    have hc20 : β2 * (u2 ⬝ᵥ w0) ≠ 0 := by
      intro hz; rw [hz, zero_smul, add_zero] at hm0
      exact hu0 ((smul_eq_zero.mp hm0).resolve_left hβ0)
    have hc21 : β2 * (u2 ⬝ᵥ w1) ≠ 0 := by
      intro hz; rw [hz, zero_smul, add_zero] at hm1
      exact hu1 ((smul_eq_zero.mp hm1).resolve_left hβ1)
    have hu0eq : u0 = (-(β2 * (u2 ⬝ᵥ w0)) / β0) • u2 := by
      have h1 := eq_neg_of_add_eq_zero_left hm0
      have h2 := congrArg (β0⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hβ0, one_smul, smul_neg, smul_smul] at h2
      simpa [div_eq_inv_mul, neg_smul] using h2
    have hu1eq : u1 = (-(β2 * (u2 ⬝ᵥ w1)) / β1) • u2 := by
      have h1 := eq_neg_of_add_eq_zero_left hm1
      have h2 := congrArg (β1⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hβ1, one_smul, smul_neg, smul_smul] at h2
      simpa [div_eq_inv_mul, neg_smul] using h2
    have hne : -(β2 * (u2 ⬝ᵥ w0)) / β0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc20) hβ0
    apply hni ((-(β2 * (u2 ⬝ᵥ w1)) / β1) / (-(β2 * (u2 ⬝ᵥ w0)) / β0))
    rw [hu0eq, hu1eq, smul_smul, div_mul_cancel₀ _ hne]
  exact hcol01

private lemma not_finrank_one_of_three_adj_rel_all_det_zero {k : Type*} [Field k]
    {M : MatTriple k} (hM : IsSymTriple M) {d0 d1 d2 : k}
    (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hdet1 : (M 1).det = 0) (hdet2 : (M 2).det = 0)
    (hrel : d0 • (M 0).adjugate + d1 • (M 1).adjugate + d2 • (M 2).adjugate = 0) :
    Module.finrank k (LinearMap.ker (adj6x6 M).mulVecLin) ≠ 1 := by
  obtain ⟨α1, u1, hA1⟩ := sym3_adjugate_eq_smul_outer_of_det_zero (hM 1) hdet1
  obtain ⟨α2, u2, hA2⟩ := sym3_adjugate_eq_smul_outer_of_det_zero (hM 2) hdet2
  have hdet0 : (M 0).det = 0 := by
    -- Image of (M 0).adjugate lies in span {u1, u2}, so det((M 0).adjugate) = 0
    have hA0eq : (M 0).adjugate = (-(d1 * α1 / d0)) • Matrix.of (fun i j => u1 i * u1 j) +
        (-(d2 * α2 / d0)) • Matrix.of (fun i j => u2 i * u2 j) := by
      have h1 : d0 • (M 0).adjugate = -(d1 • (M 1).adjugate + d2 • (M 2).adjugate) :=
        eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
      have h2 := congrArg (d0⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hd0, one_smul, hA1, hA2] at h2
      rw [h2]; ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]
      field_simp [hd0]; ring
    -- Pick a nonzero vector orthogonal to both u1 and u2 via cross product!
    let cr : Fin 3 → k := ![u1 1 * u2 2 - u1 2 * u2 1, u1 2 * u2 0 - u1 0 * u2 2,
      u1 0 * u2 1 - u1 1 * u2 0]
    have horth : ∃ w : Fin 3 → k, w ≠ 0 ∧ u1 ⬝ᵥ w = 0 ∧ u2 ⬝ᵥ w = 0 := by
      by_cases hcr : cr ≠ 0
      · exact ⟨cr, hcr, by simp [cr, dotProduct, Fin.sum_univ_three]; ring,
          by simp [cr, dotProduct, Fin.sum_univ_three]; ring⟩
      push Not at hcr
      by_cases hu1 : u1 = 0
      · by_cases hu2 : u2 = 0
        · exact ⟨![1, 0, 0], fun h => (one_ne_zero (α := k)) (by simpa using congrFun h 0),
            by simp [hu1], by simp [hu2]⟩
        · obtain ⟨g, hgdet, h0, _⟩ := exists_sl3_first_two_rows_perp hu2
          refine ⟨fun j => g 0 j, ?_, by simp [hu1], ?_⟩
          · intro hz
            have hdetz : g.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 (fun j => congrFun hz j)
            rw [hgdet] at hdetz; exact one_ne_zero hdetz
          · simpa [dotProduct, mul_comm] using h0
      · obtain ⟨g, hgdet, h0, _⟩ := exists_sl3_first_two_rows_perp hu1
        have hrow0 : (fun j => g 0 j) ≠ 0 := fun hz => by
          have hdetz : g.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 (fun j => congrFun hz j)
          rw [hgdet] at hdetz; exact one_ne_zero hdetz
        have hu2col : ∃ c : k, u2 = c • u1 := by
          obtain ⟨r, hr⟩ : ∃ r : Fin 3, u1 r ≠ 0 := by
            by_contra h; push Not at h; exact hu1 (funext h)
          refine ⟨u2 r / u1 r, ?_⟩
          have hc0 := congrFun hcr 0
          have hc1 := congrFun hcr 1
          have hc2 := congrFun hcr 2
          simp only [cr, Pi.zero_apply, Matrix.cons_val] at hc0 hc1 hc2
          have hcross : ∀ a b : Fin 3, u1 a * u2 b = u2 a * u1 b := by
            intro a b; revert a b; simp only [forall_fin3]; repeat' apply And.intro
            all_goals
              first
              | ring1
              | linear_combination hc0 | linear_combination -hc0
              | linear_combination hc1 | linear_combination -hc1
              | linear_combination hc2 | linear_combination -hc2
          ext s; simp only [Pi.smul_apply, smul_eq_mul]
          field_simp [hr]
          linear_combination hcross r s
        obtain ⟨c, rfl⟩ := hu2col
        have h0' : u1 ⬝ᵥ (fun j => g 0 j) = 0 := by simpa [dotProduct, mul_comm] using h0
        exact ⟨fun j => g 0 j, hrow0, h0', by rw [smul_dotProduct, h0', smul_zero]⟩
    obtain ⟨w, hw0, hw1, hw2⟩ := horth
    have hkill : (M 0).adjugate *ᵥ w = 0 := by
      rw [hA0eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, Fin.sum_univ_three] at hw1 hw2 ⊢
      linear_combination (-(d1 * α1 / d0) * u1 i) * hw1 + (-(d2 * α2 / d0) * u2 i) * hw2
    have hdetA0 : (M 0).adjugate.det = 0 := by
      obtain ⟨r, hr⟩ : ∃ r : Fin 3, w r ≠ 0 := by
        by_contra h; push Not at h; exact hw0 (funext h)
      exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hkill
        (mem_nonZeroDivisors_of_ne_zero hr)
    simp only [Matrix.det_adjugate, Fintype.card_fin, Nat.reduceSub] at hdetA0
    exact mul_self_eq_zero.mp (by simpa [sq] using hdetA0)
  obtain ⟨α0, u0, hA0⟩ := sym3_adjugate_eq_smul_outer_of_det_zero (hM 0) hdet0
  by_cases hz2 : (M 2).adjugate = 0
  · rw [hz2, smul_zero, add_zero] at hrel
    exact not_finrank_one_of_two_adj_rel hM hd0 hd1 hrel
  by_cases hz1 : (M 1).adjugate = 0
  · rw [hz1, smul_zero, add_zero] at hrel
    let P : Matrix (Fin 3) (Fin 3) k := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    have hPdet : P.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [P]
    let N := sl3Act P 1 M
    have hNsym : IsSymTriple N := isSymTriple_sl3Act P 1 hM
    have hN0 : N 0 = M 0 := by simp [N, sl3Act, P, Fin.sum_univ_three]
    have hN1 : N 1 = M 2 := by simp [N, sl3Act, P, Fin.sum_univ_three]
    have hne := not_finrank_one_of_two_adj_rel hNsym hd0 hd2 (by rwa [hN0, hN1])
    rwa [finrank_ker_adj6x6_sl3Act hPdet (by simp) hM] at hne
  by_cases hz0 : (M 0).adjugate = 0
  · rw [hz0, smul_zero, zero_add] at hrel
    let P : Matrix (Fin 3) (Fin 3) k := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    have hPdet : P.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [P]
    let N := sl3Act P 1 M
    have hNsym : IsSymTriple N := isSymTriple_sl3Act P 1 hM
    have hN0 : N 0 = M 1 := by simp [N, sl3Act, P, Fin.sum_univ_three]
    have hN1 : N 1 = M 2 := by simp [N, sl3Act, P, Fin.sum_univ_three]
    have hne := not_finrank_one_of_two_adj_rel hNsym hd1 hd2 (by rwa [hN0, hN1])
    rwa [finrank_ker_adj6x6_sl3Act hPdet (by simp) hM] at hne
  have hα0 : α0 ≠ 0 := fun h => hz0 (by rw [hA0, h, zero_smul])
  have hα1 : α1 ≠ 0 := fun h => hz1 (by rw [hA1, h, zero_smul])
  have hα2 : α2 ≠ 0 := fun h => hz2 (by rw [hA2, h, zero_smul])
  have hu0 : u0 ≠ 0 := fun h => hz0 (by rw [hA0, h]; ext i j; simp)
  have hu1 : u1 ≠ 0 := fun h => hz1 (by rw [hA1, h]; ext i j; simp)
  have hu2 : u2 ≠ 0 := fun h => hz2 (by rw [hA2, h]; ext i j; simp)
  have hrel' : (d0 * α0) • Matrix.of (fun i j => u0 i * u0 j) +
      (d1 * α1) • Matrix.of (fun i j => u1 i * u1 j) +
      (d2 * α2) • Matrix.of (fun i j => u2 i * u2 j) = 0 := by
    simpa [hA0, hA1, hA2, smul_smul] using hrel
  have hkill_of : ∀ (A : Matrix (Fin 3) (Fin 3) k) (α : k) (u : Fin 3 → k),
      A.det = 0 → α ≠ 0 → u ≠ 0 →
      A.adjugate = α • Matrix.of (fun i j => u i * u j) → A *ᵥ u = 0 := by
    intro A α u hdet hα hu hA
    have hm := Matrix.mul_adjugate A
    rw [hdet, zero_smul, hA, Matrix.mul_smul] at hm
    have hm0 : A * Matrix.of (fun i j => u i * u j) = 0 := (smul_eq_zero.mp hm).resolve_left hα
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, u j ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    ext i
    have hij := congrFun (congrFun hm0 i) j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] at hij ⊢
    have hfact : (A i 0 * u 0 + A i 1 * u 1 + A i 2 * u 2) * u j = 0 := by linear_combination hij
    exact (mul_eq_zero.mp hfact).resolve_right hj
  have hcol01 : ∃ c : k, u1 = c • u0 :=
    outer_collinear_of_sum_three_zero (mul_ne_zero hd0 hα0) (mul_ne_zero hd1 hα1) hu0 hu1 hrel'
  obtain ⟨c1, hc1⟩ := hcol01
  have hc1ne : c1 ≠ 0 := fun h => hu1 (by rw [hc1, h, zero_smul])
  have hk0 : M 0 *ᵥ u0 = 0 := hkill_of (M 0) α0 u0 hdet0 hα0 hu0 hA0
  have hk1 : M 1 *ᵥ u0 = 0 := by
    have hk := hkill_of (M 1) α1 u1 hdet1 hα1 hu1 hA1
    rw [hc1, Matrix.mulVec_smul] at hk
    exact (smul_eq_zero.mp hk).resolve_left hc1ne
  exact not_finrank_one_of_common_nullvec_two hM hu0 hk0 hk1

/-- **Pure Linear-Algebra Rank-1 Kernel Theorem**: over any field `k` with `(2 : k) ≠ 0`,
if a symmetric triple `M` has 1-dimensional kernel for `adj6x6 M`, then every nonzero kernel
vector is a scalar multiple of `quadVec (w 0) (w 1) (w 2)` for a unique projective point `[w]`,
and the linear combination `w 0 • M 0 + w 1 • M 1 + w 2 • M 2` has exact rank 1 (`adj = 0, ≠ 0`). -/
theorem ker_adj6x6_rank1_of_dim_one {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {M : MatTriple k} (hM : IsSymTriple M)
    (hdim : Module.finrank k (LinearMap.ker (adj6x6 M).mulVecLin) = 1) :
    ∃ w : Fin 3 → k, w ≠ 0 ∧
      (w 0 • M 0 + w 1 • M 1 + w 2 • M 2).adjugate = 0 ∧
      (w 0 • M 0 + w 1 • M 1 + w 2 • M 2) ≠ 0 ∧
      (∀ v : Fin 6 → k, adj6x6 M *ᵥ v = 0 → ∃ c : k, v = c • quadVec (w 0) (w 1) (w 2)) ∧
      (∀ w' : Fin 3 → k, w' ≠ 0 →
        (w' 0 • M 0 + w' 1 • M 1 + w' 2 • M 2).adjugate = 0 →
        ∃ c : k, w' = c • w) := by
  have hnebot : LinearMap.ker (adj6x6 M).mulVecLin ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim; exact zero_ne_one hdim
  obtain ⟨v0, hv0ker, hv0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnebot
  let C : Matrix (Fin 3) (Fin 3) k := symMatOfVec6 v0
  obtain ⟨P, d, hPdet, hPdiag⟩ := exists_congruence_diag_sym3 h2 C (symMatOfVec6_transpose v0)
  let g1 : Matrix (Fin 3) (Fin 3) k := P⁻¹
  have hg1det : g1.det ≠ 0 := inv_det_ne_zero hPdet
  let N : MatTriple k := sl3Act g1 1 M
  have hNsym : IsSymTriple N := isSymTriple_sl3Act g1 1 hM
  have hNdim : Module.finrank k (LinearMap.ker (adj6x6 N).mulVecLin) = 1 := by
    rw [finrank_ker_adj6x6_sl3Act hg1det (by simp) hM, hdim]
  let vd : Fin 6 → k := ![d 0, d 1, d 2, 0, 0, 0]
  have hRvd : rightSym6 g1 *ᵥ vd = v0 := by
    have hsym_eq : symMatOfVec6 (rightSym6 g1 *ᵥ vd) = symMatOfVec6 v0 := by
      rw [rightSym6, symMatOfVec6_sym2Mat_mulVec]
      have hvd : symMatOfVec6 vd = Matrix.diagonal d := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [symMatOfVec6, vd, Matrix.diagonal]
      rw [hvd, ← hPdiag]
      have hPt : g1.transpose * P.transpose = 1 := by
        rw [← Matrix.transpose_mul, mul_inv_of_det_ne_zero hPdet, Matrix.transpose_one]
      calc g1.transpose * (P.transpose * C * P) * g1
          = (g1.transpose * P.transpose) * C * (P * g1) := by simp [Matrix.mul_assoc]
        _ = C := by rw [hPt, mul_inv_of_det_ne_zero hPdet, one_mul, mul_one]
    have := congrArg vec6OfSymMat hsym_eq
    simpa [vec6OfSymMat_symMatOfVec6] using this
  have hvdker : adj6x6 N *ᵥ vd = 0 := by
    have hfac := adj6x6_sl3Act g1 1 hM
    rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRvd,
      show adj6x6 M *ᵥ v0 = 0 from hv0ker, Matrix.mulVec_zero]
  have hrel : d 0 • (N 0).adjugate + d 1 • (N 1).adjugate + d 2 • (N 2).adjugate = 0 := by
    have h1 := adj6x6_mulVec_diag hNsym d
    rw [hvdker] at h1
    have h2 := congrArg symMatOfVec6 h1.symm
    have hsym_sum : (d 0 • (N 0).adjugate + d 1 • (N 1).adjugate + d 2 • (N 2).adjugate).transpose
        = d 0 • (N 0).adjugate + d 1 • (N 1).adjugate + d 2 • (N 2).adjugate := by
      simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.adjugate_transpose, hNsym 0,
        hNsym 1, hNsym 2]
    have hrec : ∀ A : Matrix (Fin 3) (Fin 3) k, A.transpose = A →
        symMatOfVec6 (vec6OfSymMat A) = A := fun A hA => by
      ext i j
      have h10 : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
      have h20 : A 2 0 = A 0 2 := congrFun (congrFun hA 0) 2
      have h21 : A 2 1 = A 1 2 := congrFun (congrFun hA 1) 2
      fin_cases i <;> fin_cases j <;> simp [symMatOfVec6, vec6OfSymMat, h10, h20, h21]
    rw [hrec _ hsym_sum] at h2
    ext i j
    have hij := congrFun (congrFun h2 i) j
    revert i j hij; simp only [forall_fin3]; repeat' apply And.intro
    all_goals intro hij; simpa [symMatOfVec6] using hij
  -- Rule out rank 3 (d 0 ≠ 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0) and rank 2 (two of d i nonzero)
  have hnot3 : ¬ (d 0 ≠ 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0) := by
    rintro ⟨hd0, hd1, hd2⟩
    by_cases h02 : (N 0).det ≠ 0 ∧ (N 2).det ≠ 0
    · exact not_finrank_one_of_three_adj_rel_two_det_ne_zero hNsym hd2 h02.1 h02.2 hrel hNdim
    by_cases h01 : (N 0).det ≠ 0 ∧ (N 1).det ≠ 0
    · let S : Matrix (Fin 3) (Fin 3) k := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
      have hSdet : S.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [S]
      let N' := sl3Act S 1 N
      have hN'sym : IsSymTriple N' := isSymTriple_sl3Act S 1 hNsym
      have hN'0 : N' 0 = N 0 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'1 : N' 1 = N 2 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'2 : N' 2 = N 1 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hrel' : d 0 • (N' 0).adjugate + d 2 • (N' 1).adjugate + d 1 • (N' 2).adjugate = 0 := by
        rw [hN'0, hN'1, hN'2]; rw [← hrel]; abel
      have hne := not_finrank_one_of_three_adj_rel_two_det_ne_zero hN'sym
        hd1 (by rw [hN'0]; exact h01.1) (by rw [hN'2]; exact h01.2) hrel'
      rw [finrank_ker_adj6x6_sl3Act hSdet (by simp) hNsym] at hne
      exact hne hNdim
    by_cases h12 : (N 1).det ≠ 0 ∧ (N 2).det ≠ 0
    · let S : Matrix (Fin 3) (Fin 3) k := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
      have hSdet : S.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [S]
      let N' := sl3Act S 1 N
      have hN'sym : IsSymTriple N' := isSymTriple_sl3Act S 1 hNsym
      have hN'0 : N' 0 = N 1 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'1 : N' 1 = N 0 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'2 : N' 2 = N 2 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hrel' : d 1 • (N' 0).adjugate + d 0 • (N' 1).adjugate + d 2 • (N' 2).adjugate = 0 := by
        rw [hN'0, hN'1, hN'2]; rw [← hrel]; abel
      have hne := not_finrank_one_of_three_adj_rel_two_det_ne_zero hN'sym
        hd2 (by rw [hN'0]; exact h12.1) (by rw [hN'2]; exact h12.2) hrel'
      rw [finrank_ker_adj6x6_sl3Act hSdet (by simp) hNsym] at hne
      exact hne hNdim
    -- At most one of det(N 0), det(N 1), det(N 2) is nonzero!
    by_cases hz12 : (N 1).det = 0 ∧ (N 2).det = 0
    · exact not_finrank_one_of_three_adj_rel_all_det_zero hNsym hd0 hd1 hd2 hz12.1 hz12.2 hrel hNdim
    by_cases hz02 : (N 0).det = 0 ∧ (N 2).det = 0
    · let S : Matrix (Fin 3) (Fin 3) k := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
      have hSdet : S.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [S]
      let N' := sl3Act S 1 N
      have hN'sym : IsSymTriple N' := isSymTriple_sl3Act S 1 hNsym
      have hN'0 : N' 0 = N 1 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'1 : N' 1 = N 0 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'2 : N' 2 = N 2 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hrel' : d 1 • (N' 0).adjugate + d 0 • (N' 1).adjugate + d 2 • (N' 2).adjugate = 0 := by
        rw [hN'0, hN'1, hN'2]; rw [← hrel]; abel
      have hne := not_finrank_one_of_three_adj_rel_all_det_zero hN'sym
        hd1 hd0 hd2 (by rw [hN'1]; exact hz02.1) (by rw [hN'2]; exact hz02.2) hrel'
      rw [finrank_ker_adj6x6_sl3Act hSdet (by simp) hNsym] at hne
      exact hne hNdim
    · have hz01 : (N 0).det = 0 ∧ (N 1).det = 0 := by
        by_contra h
        push Not at h02 h01 h12 hz12 hz02 h
        by_cases h0 : (N 0).det = 0
        · exact hz02 h0 (h12 (h h0))
        · exact hz12 (h01 h0) (h02 h0)
      let S : Matrix (Fin 3) (Fin 3) k := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
      have hSdet : S.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [S]
      let N' := sl3Act S 1 N
      have hN'sym : IsSymTriple N' := isSymTriple_sl3Act S 1 hNsym
      have hN'0 : N' 0 = N 2 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'1 : N' 1 = N 0 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'2 : N' 2 = N 1 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hrel' : d 2 • (N' 0).adjugate + d 0 • (N' 1).adjugate + d 1 • (N' 2).adjugate = 0 := by
        rw [hN'0, hN'1, hN'2]; rw [← hrel]; abel
      have hne := not_finrank_one_of_three_adj_rel_all_det_zero hN'sym
        hd2 hd0 hd1 (by rw [hN'1]; exact hz01.1) (by rw [hN'2]; exact hz01.2) hrel'
      rw [finrank_ker_adj6x6_sl3Act hSdet (by simp) hNsym] at hne
      exact hne hNdim
  -- Rule out rank 2 and extract the unique nonzero entry k0 of d
  have hsingle : ∃ k0 : Fin 3, d k0 ≠ 0 ∧ ∀ j : Fin 3, j ≠ k0 → d j = 0 := by
    have hnot01 : ¬ (d 0 ≠ 0 ∧ d 1 ≠ 0) := by
      rintro ⟨hd0, hd1⟩
      have hd2 : d 2 = 0 := by_contra fun h => hnot3 ⟨hd0, hd1, h⟩
      rw [hd2, zero_smul, add_zero] at hrel
      exact not_finrank_one_of_two_adj_rel hNsym hd0 hd1 hrel hNdim
    have hnot02 : ¬ (d 0 ≠ 0 ∧ d 2 ≠ 0) := by
      rintro ⟨hd0, hd2⟩
      have hd1 : d 1 = 0 := by_contra fun h => hnot3 ⟨hd0, h, hd2⟩
      rw [hd1, zero_smul, add_zero] at hrel
      let S : Matrix (Fin 3) (Fin 3) k := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
      have hSdet : S.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [S]
      let N' := sl3Act S 1 N
      have hN'sym : IsSymTriple N' := isSymTriple_sl3Act S 1 hNsym
      have hN'0 : N' 0 = N 0 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'1 : N' 1 = N 2 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hne := not_finrank_one_of_two_adj_rel hN'sym hd0 hd2 (by rwa [hN'0, hN'1])
      rw [finrank_ker_adj6x6_sl3Act hSdet (by simp) hNsym] at hne
      exact hne hNdim
    have hnot12 : ¬ (d 1 ≠ 0 ∧ d 2 ≠ 0) := by
      rintro ⟨hd1, hd2⟩
      have hd0 : d 0 = 0 := by_contra fun h => hnot3 ⟨h, hd1, hd2⟩
      rw [hd0, zero_smul, zero_add] at hrel
      let S : Matrix (Fin 3) (Fin 3) k := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
      have hSdet : S.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [S]
      let N' := sl3Act S 1 N
      have hN'sym : IsSymTriple N' := isSymTriple_sl3Act S 1 hNsym
      have hN'0 : N' 0 = N 1 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hN'1 : N' 1 = N 2 := by simp [N', sl3Act, S, Fin.sum_univ_three]
      have hne := not_finrank_one_of_two_adj_rel hN'sym hd1 hd2 (by rwa [hN'0, hN'1])
      rw [finrank_ker_adj6x6_sl3Act hSdet (by simp) hNsym] at hne
      exact hne hNdim
    by_cases h0 : d 0 ≠ 0
    · refine ⟨0, h0, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · exact by_contra fun h => hnot01 ⟨h0, h⟩
      · exact by_contra fun h => hnot02 ⟨h0, h⟩
    push Not at h0
    by_cases h1 : d 1 ≠ 0
    · refine ⟨1, h1, fun j hj => ?_⟩
      fin_cases j
      · exact h0
      · exact absurd rfl hj
      · exact by_contra fun h => hnot12 ⟨h1, h⟩
    push Not at h1
    by_cases h2' : d 2 ≠ 0
    · refine ⟨2, h2', fun j hj => ?_⟩
      fin_cases j
      · exact h0
      · exact h1
      · exact absurd rfl hj
    push Not at h2'
    exfalso
    apply hv0ne
    rw [← hRvd]
    have hvd0 : vd = 0 := by ext i; fin_cases i <;> simp [vd, h0, h1, h2']
    rw [hvd0, Matrix.mulVec_zero]
  obtain ⟨k0, hk0ne, hk0rest⟩ := hsingle
  let w : Fin 3 → k := fun j => g1 k0 j
  have hwne : w ≠ 0 := fun hw => by
    have hdetz : g1.det = 0 := Matrix.det_eq_zero_of_row_eq_zero k0 (fun j => congrFun hw j)
    exact hg1det hdetz
  have hv0eq : v0 = d k0 • quadVec (w 0) (w 1) (w 2) := by
    rw [← hRvd]
    ext i
    have hvd' : vd = d k0 • Pi.single (k0.castLE (by omega)) (1 : k) := by
      ext j; fin_cases k0 <;> fin_cases j <;> simp [vd, hk0rest]
    rw [hvd', Matrix.mulVec_smul]
    fin_cases k0 <;> fin_cases i <;>
      simp [rightSym6, sym2Mat, mulLinQuad, quadVec, w, Matrix.mulVec, dotProduct,
        Pi.single_apply, sq]
  have hSadj : (w 0 • M 0 + w 1 • M 1 + w 2 • M 2).adjugate = 0 := by
    have hNk0 : N k0 = w 0 • M 0 + w 1 • M 1 + w 2 • M 2 := by
      simp [N, sl3Act, Fin.sum_univ_three, w]
    rw [← hNk0]
    have h1 : d k0 • (N k0).adjugate = 0 := by
      fin_cases k0
      · simpa [hk0rest 1 (by decide), hk0rest 2 (by decide)] using hrel
      · simpa [hk0rest 0 (by decide), hk0rest 2 (by decide)] using hrel
      · simpa [hk0rest 0 (by decide), hk0rest 1 (by decide)] using hrel
    exact (smul_eq_zero.mp h1).resolve_left hk0ne
  have hSne : w 0 • M 0 + w 1 • M 1 + w 2 • M 2 ≠ 0 :=
    fun h0 => not_finrank_one_of_zero_slice hM hwne h0 hdim
  have hspan : ∀ v : Fin 6 → k, adj6x6 M *ᵥ v = 0 →
      ∃ c : k, v = c • quadVec (w 0) (w 1) (w 2) := by
    intro v hv
    have hqne : quadVec (w 0) (w 1) (w 2) ≠ 0 := fun hq => by
      rw [hq, smul_zero] at hv0eq; exact hv0ne hv0eq
    have hqker : adj6x6 M *ᵥ quadVec (w 0) (w 1) (w 2) = 0 := by
      rw [adj6x6_mulVec_quadVec hM, hSadj]
      ext i; fin_cases i <;> rfl
    by_contra hni
    push Not at hni
    have hge2 := finrank_ker_ge_two_of_indep hqker hv hqne hni
    omega
  refine ⟨w, hwne, hSadj, hSne, hspan, ?_⟩
  intro w' hw'ne hS'adj
  have hq'ker : adj6x6 M *ᵥ quadVec (w' 0) (w' 1) (w' 2) = 0 := by
    rw [adj6x6_mulVec_quadVec hM, hS'adj]
    ext i; fin_cases i <;> rfl
  obtain ⟨c, hc⟩ := hspan _ hq'ker
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, w r ≠ 0 := by
    by_contra h; push Not at h; exact hwne (funext h)
  have hcne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc
    apply hw'ne
    ext j
    have hj : (w' j) ^ 2 = 0 := by
      fin_cases j
      · simpa [quadVec] using congrFun hc 0
      · simpa [quadVec] using congrFun hc 1
      · simpa [quadVec] using congrFun hc 2
    exact mul_self_eq_zero.mp (by simpa [sq] using hj)
  have hwr' : w' r ≠ 0 := by
    intro hz
    have hsq : (w' r) ^ 2 = c * (w r) ^ 2 := by
      fin_cases r
      · simpa [quadVec] using congrFun hc 0
      · simpa [quadVec] using congrFun hc 1
      · simpa [quadVec] using congrFun hc 2
    rw [hz, zero_pow (by decide)] at hsq
    exact mul_ne_zero hcne (pow_ne_zero 2 hr) hsq.symm
  refine ⟨w' r / w r, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsq : (w' r) ^ 2 = c * (w r) ^ 2 := by
    fin_cases r
    · simpa [quadVec] using congrFun hc 0
    · simpa [quadVec] using congrFun hc 1
    · simpa [quadVec] using congrFun hc 2
  have hprod : ∀ a b : Fin 3, w' a * w' b = c * (w a * w b) := by
    intro a b
    revert a b; simp only [forall_fin3]; repeat' apply And.intro
    · simpa [quadVec, sq] using congrFun hc 0
    · simpa [quadVec] using congrFun hc 3
    · simpa [quadVec] using congrFun hc 4
    · rw [mul_comm (w' 1), mul_comm (w 1)]; simpa [quadVec] using congrFun hc 3
    · simpa [quadVec, sq] using congrFun hc 1
    · simpa [quadVec] using congrFun hc 5
    · rw [mul_comm (w' 2), mul_comm (w 2)]; simpa [quadVec] using congrFun hc 4
    · rw [mul_comm (w' 2), mul_comm (w 2)]; simpa [quadVec] using congrFun hc 5
    · simpa [quadVec, sq] using congrFun hc 2
  have hlin : w' r * (w' j * w r - w' r * w j) = 0 := by
    calc w' r * (w' j * w r - w' r * w j)
        = (w' r * w' j) * w r - (w' r) ^ 2 * w j := by ring
      _ = (c * (w r * w j)) * w r - (c * (w r) ^ 2) * w j := by rw [hprod r j, hsq]
      _ = 0 := by ring
  have hdiff : w' j * w r - w' r * w j = 0 := (mul_eq_zero.mp hlin).resolve_left hwr'
  field_simp [hr]
  linear_combination hdiff


end Papers.bhargava_ho_line2180_disproof

end
