module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.bhargava_ho_line2180_disproof.AdjugateInvariants
public import Papers.bhargava_ho_line2180_disproof.DerivA4
public import Papers.bhargava_ho_line2180_disproof.ModP2ExpansionAndNodal
public import Papers.bhargava_ho_line2180_disproof.Rank1Kernel

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constructive Rank-1 Repair Theorem (Missing Lemma 8.6')

This module re-exports the rank-1 kernel theorem (`Rank1Kernel`) and mod-`p^2` expansion / nodal
locus theory (`ModP2ExpansionAndNodal`), and proves the complete **Constructive Rank-1 Repair
Theorem (Missing Lemma 8.6')** for every odd prime `p ≥ 3`:

1. `constructive_rank1_repair`: explicit `G'(ℚ)`-orbit map via
   `γ_p = (diag(1, 1, p^{-2}), diag(1, 1, p))` sending every `M ∈ W_p^{(α, 2)}` to an integral
   symmetric triple `M' ∈ Z_p ∩ {p ∤ 16 Δ'}` in the same `G'(ℚ)`-orbit (preserving `invA2`,
   `invA4`, `invDeltaPrime`, `invDelta` identically) with `p^2 ∣ a4Int (M' + p • W)` for all `W`.
2. `rank1_repair_well_defined_on_orbits`: well-definedness on `SL_3(ℤ) × SL_3(ℤ)`-orbits.
3. `rank1_repair_fiber_at_most_three`: exact at-most-3-to-1 fiber bound on
   `SL_3(ℤ) × SL_3(ℤ)`-orbits.
4. End-to-end non-vacuity bridge theorems linking `BhargavaHoLine2180Disproof` directly into
   `constructive_rank1_repair`: `kostantTriple_mem_rank1ModP2Locus`,
   `irrTriple_mem_rank1ModP2Locus`, `irrTriple_7_0_mem_rank1ModP2Locus`, and
   `irrTriple_7_0_constructive_repair`.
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

private lemma isSymTriple_mapTriple {R S : Type*} (f : R → S) {M : MatTriple R}
    (hM : IsSymTriple M) : IsSymTriple (mapTriple f M) := fun i => by
  ext r c; simp only [mapTriple, Matrix.transpose_apply, Matrix.map_apply]
  exact congrArg f (congrFun (congrFun (hM i) r) c)

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

/-! ### Section 5: Constructive Rank-1 Repair Theorem (Missing Lemma 8.6') -/

/-- `SL_3(ℤ) × SL_3(ℤ)`-orbit equivalence on integral matrix triples. -/
@[expose] def SL3IntOrbitEq (M1 M2 : MatTriple ℤ) : Prop :=
  ∃ g1 g2 : Matrix (Fin 3) (Fin 3) ℤ, g1.det = 1 ∧ g2.det = 1 ∧ M2 = sl3Act g1 g2 M1

/-- `G'(ℚ)`-orbit equivalence on integral triples, where
`G'(ℚ) = {(g1, g2) ∈ GL_3(ℚ)^2 | det(g1) * det(g2)^2 = 1}`. -/
@[expose] def GPrimeRatOrbitEq (M1 M2 : MatTriple ℤ) : Prop :=
  ∃ g1 g2 : Matrix (Fin 3) (Fin 3) ℚ, g1.det ≠ 0 ∧ g2.det ≠ 0 ∧ g1.det * g2.det ^ 2 = 1 ∧
    mapTriple (Int.castRingHom ℚ) M2 = sl3Act g1 g2 (mapTriple (Int.castRingHom ℚ) M1)

/-- The rank-1 mod-`p^2` locus `W_p^{(α, 2)}` of symmetric integral triples with
`p^2 ∣ a4Int M`, a non-mod-`p` reason for `p^2 ∣ a4Int M`, and `p ∤ 16 Δ'(M)`. -/
@[expose] def IsInRank1ModP2Locus (p : ℕ) (M : MatTriple ℤ) : Prop :=
  IsSymTriple M ∧ ((p : ℤ) ^ 2 ∣ a4Int M) ∧
    (∃ W : MatTriple ℤ, IsSymTriple W ∧ ¬ (((p : ℤ) ^ 2) ∣ a4Int (fun i => M i + (p : ℤ) • W i))) ∧
    ¬ ((p : ℤ) ∣ sixteenDeltaPrimeInt M)

/-- First `G'(ℚ)` scaling matrix `diag(1, 1, p^{-2})` of `γ_p`. -/
@[expose] def gamma1Rat (p : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal ![1, 1, ((p : ℚ) ^ 2)⁻¹]

/-- Second `G'(ℚ)` scaling matrix `diag(1, 1, p)` of `γ_p`. -/
@[expose] def gamma2Rat (p : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal ![1, 1, (p : ℚ)]

/-- Exact integrality domain of `γ_p`: `N 2` has upper-left `2 × 2` block divisible by `p^2` and
off-diagonal entries in row/col 2 divisible by `p`. -/
@[expose] def IsInGammaPDomain (p : ℕ) (N : MatTriple ℤ) : Prop :=
  ((p : ℤ) ^ 2 ∣ N 2 0 0) ∧ ((p : ℤ) ^ 2 ∣ N 2 0 1) ∧
  ((p : ℤ) ^ 2 ∣ N 2 1 0) ∧ ((p : ℤ) ^ 2 ∣ N 2 1 1) ∧
  ((p : ℤ) ∣ N 2 0 2) ∧ ((p : ℤ) ∣ N 2 2 0) ∧
  ((p : ℤ) ∣ N 2 1 2) ∧ ((p : ℤ) ∣ N 2 2 1)

/-- Explicit integral formula for `γ_p · N` on `IsInGammaPDomain p N`. -/
@[expose] def applyGammaPInt (p : ℕ) (N : MatTriple ℤ) : MatTriple ℤ :=
  fun i => Matrix.of fun r c =>
    if i = 2 then
      if r = 2 ∧ c = 2 then N 2 2 2
      else if r = 2 ∨ c = 2 then N 2 r c / (p : ℤ)
      else N 2 r c / ((p : ℤ) ^ 2)
    else
      (if r = 2 then (p : ℤ) else 1) * (if c = 2 then (p : ℤ) else 1) * N i r c

theorem sl3IntOrbitEq_refl (M : MatTriple ℤ) : SL3IntOrbitEq M M :=
  ⟨1, 1, Matrix.det_one, Matrix.det_one, (sl3Act_one M).symm⟩

theorem sl3IntOrbitEq_symm {M1 M2 : MatTriple ℤ} (h : SL3IntOrbitEq M1 M2) :
    SL3IntOrbitEq M2 M1 := by
  obtain ⟨g1, g2, h1, h2, rfl⟩ := h
  refine ⟨g1.adjugate, g2.adjugate, by rw [Matrix.det_adjugate, h1]; simp,
    by rw [Matrix.det_adjugate, h2]; simp, ?_⟩
  rw [sl3Act_mul_assoc, Matrix.adjugate_mul, Matrix.adjugate_mul, h1, h2, one_smul, sl3Act_one]

theorem sl3IntOrbitEq_trans {M1 M2 M3 : MatTriple ℤ}
    (h12 : SL3IntOrbitEq M1 M2) (h23 : SL3IntOrbitEq M2 M3) : SL3IntOrbitEq M1 M3 := by
  obtain ⟨g1, g2, hg1, hg2, rfl⟩ := h12
  obtain ⟨h1, h2, hh1, hh2, rfl⟩ := h23
  exact ⟨h1 * g1, h2 * g2, by rw [Matrix.det_mul, hh1, hg1, one_mul],
    by rw [Matrix.det_mul, hh2, hg2, one_mul], sl3Act_mul_assoc h1 g1 h2 g2 M1⟩

/-- Every `G'(ℚ)`-orbit preserves all rational and integral invariants identically. -/
theorem invariants_eq_of_gPrimeRatOrbitEq {M1 M2 : MatTriple ℤ}
    (h1 : IsSymTriple M1) (h2 : IsSymTriple M2) (hG : GPrimeRatOrbitEq M1 M2) :
    invA2 M2 = invA2 M1 ∧ invA4 M2 = invA4 M1 ∧ invDeltaPrime M2 = invDeltaPrime M1 ∧
      invDelta M2 = invDelta M1 ∧ fourA2Int M2 = fourA2Int M1 ∧ a4Int M2 = a4Int M1 ∧
      sixteenDeltaPrimeInt M2 = sixteenDeltaPrimeInt M1 := by
  obtain ⟨g1, g2, _, _, hdet, hact⟩ := hG
  have h1q : IsSymTriple (mapTriple (Int.castRingHom ℚ) M1) :=
    isSymTriple_mapTriple (Int.castRingHom ℚ) h1
  have h4a2q : ((fourA2Int M2 : ℤ) : ℚ) = ((fourA2Int M1 : ℤ) : ℚ) := by
    have h := congrArg fourA2Int hact
    rw [fourA2Int_sl3Act g1 g2 h1q, ← map_fourA2Int, ← map_fourA2Int] at h
    have hpow : g1.det ^ 2 * g2.det ^ 4 = (g1.det * g2.det ^ 2) ^ 2 := by ring
    rw [hpow, hdet, one_pow, one_mul] at h
    simpa using h
  have ha4q : ((a4Int M2 : ℤ) : ℚ) = ((a4Int M1 : ℤ) : ℚ) := by
    have h := congrArg a4Int hact
    rw [a4Int_sl3Act g1 g2 h1q, ← map_a4Int, ← map_a4Int] at h
    have hpow : g1.det ^ 4 * g2.det ^ 8 = (g1.det * g2.det ^ 2) ^ 4 := by ring
    rw [hpow, hdet, one_pow, one_mul] at h
    simpa using h
  have h4a2 : fourA2Int M2 = fourA2Int M1 := Int.cast_injective h4a2q
  have ha4 : a4Int M2 = a4Int M1 := Int.cast_injective ha4q
  have hdpInt : sixteenDeltaPrimeInt M2 = sixteenDeltaPrimeInt M1 := by
    simp [sixteenDeltaPrimeInt, h4a2, ha4]
  have ha2 : invA2 M2 = invA2 M1 := by
    have e1 := fourA2Int_eq_four_invA2 h1
    have e2 := fourA2Int_eq_four_invA2 h2
    rw [h4a2] at e2; linarith
  have ha4rat : invA4 M2 = invA4 M1 := by
    rw [invA4_eq_a4Int h2, invA4_eq_a4Int h1, ha4]
  have hdp : invDeltaPrime M2 = invDeltaPrime M1 := by
    simp [invDeltaPrime, ha2, ha4rat]
  have hd : invDelta M2 = invDelta M1 := by
    simp [invDelta, ha4rat, hdp]
  exact ⟨ha2, ha4rat, hdp, hd, h4a2, ha4, hdpInt⟩

private lemma isSymTriple_applyGammaPInt (p : ℕ) {N : MatTriple ℤ} (hN : IsSymTriple N) :
    IsSymTriple (applyGammaPInt p N) := by
  intro i; ext r c
  simp only [applyGammaPInt, Matrix.transpose_apply, Matrix.of_apply]
  have hsym : N i c r = N i r c := congrFun (congrFun (hN i) r) c
  by_cases hi : i = 2
  · subst hi
    by_cases h22 : r = 2 ∧ c = 2
    · rcases h22 with ⟨rfl, rfl⟩; simp
    · have h22' : ¬ (c = 2 ∧ r = 2) := fun ⟨hc, hr⟩ => h22 ⟨hr, hc⟩
      by_cases hor : r = 2 ∨ c = 2
      · have hor' : c = 2 ∨ r = 2 := hor.symm
        simp [h22, h22', hor, hor', hsym]
      · have hor' : ¬ (c = 2 ∨ r = 2) := fun h => hor h.symm
        simp [h22, h22', hor, hor', hsym]
  · simp only [hi, ↓reduceIte, hsym]
    by_cases hcr : c = 2
    · subst hcr; by_cases hr : r = 2 <;> simp [hr, mul_comm]
    · by_cases hr : r = 2 <;> simp [hcr, hr, mul_comm]

private lemma mapTriple_applyGammaPInt_eq_sl3Act_gammaRat (p : ℕ) (hp : p ≠ 0)
    {N : MatTriple ℤ} (hdom : IsInGammaPDomain p N) :
    mapTriple (Int.castRingHom ℚ) (applyGammaPInt p N) =
      sl3Act (gamma1Rat p) (gamma2Rat p) (mapTriple (Int.castRingHom ℚ) N) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hdiv : ∀ (z d : ℤ), d ∣ z → ((z / d : ℤ) : ℚ) = (z : ℚ) / (d : ℚ) := by
    rintro z d ⟨k, rfl⟩
    by_cases hd : d = 0
    · subst hd; simp
    · rw [Int.mul_ediv_cancel_left k hd]; push_cast; field_simp [Int.cast_ne_zero.mpr hd]
  funext i; ext r c
  simp only [mapTriple, applyGammaPInt, sl3Act, gamma1Rat, gamma2Rat, Matrix.map_apply,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Fin.sum_univ_three, smul_eq_mul, Int.coe_castRingHom]
  revert i r c; simp only [forall_fin3]; repeat' apply And.intro
  all_goals
    simp only [Fin.reduceEq, and_self, and_false, false_and, or_self, or_true, or_false,
      ↓reduceIte, Matrix.cons_val, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
    first
    | done
    | (push_cast; ring1)
    | (rw [hdiv _ _ hdom.1]; push_cast; field_simp [hpq])
    | (rw [hdiv _ _ hdom.2.1]; push_cast; field_simp [hpq])
    | (rw [hdiv _ _ hdom.2.2.1]; push_cast; field_simp [hpq])
    | (rw [hdiv _ _ hdom.2.2.2.1]; push_cast; field_simp [hpq])
    | (rw [hdiv _ _ hdom.2.2.2.2.1]; push_cast; field_simp [hpq])
    | (rw [hdiv _ _ hdom.2.2.2.2.2.1]; push_cast; field_simp [hpq])
    | (rw [hdiv _ _ hdom.2.2.2.2.2.2.1]; push_cast; field_simp [hpq])
    | (rw [hdiv _ _ hdom.2.2.2.2.2.2.2]; push_cast; field_simp [hpq])
    | field_simp [hpq]

private lemma gPrimeRatOrbitEq_applyGammaPInt (p : ℕ) (hp : p ≠ 0)
    {M N : MatTriple ℤ} (horb : SL3IntOrbitEq M N) (hdom : IsInGammaPDomain p N) :
    GPrimeRatOrbitEq M (applyGammaPInt p N) := by
  obtain ⟨g1, g2, hg1, hg2, rfl⟩ := horb
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  let q : ℤ →+* ℚ := Int.castRingHom ℚ
  have hg1q : (g1.map q).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hg1, map_one]
  have hg2q : (g2.map q).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hg2, map_one]
  have hgam1 : (gamma1Rat p).det = ((p : ℚ) ^ 2)⁻¹ := by
    simp [gamma1Rat, Matrix.det_diagonal, Fin.prod_univ_three]
  have hgam2 : (gamma2Rat p).det = (p : ℚ) := by
    simp [gamma2Rat, Matrix.det_diagonal, Fin.prod_univ_three]
  refine ⟨gamma1Rat p * g1.map q, gamma2Rat p * g2.map q, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, hgam1, hg1q, mul_one]; exact inv_ne_zero (pow_ne_zero 2 hpq)
  · rw [Matrix.det_mul, hgam2, hg2q, mul_one]; exact hpq
  · rw [Matrix.det_mul, Matrix.det_mul, hgam1, hgam2, hg1q, hg2q]; field_simp [hpq]
  · rw [mapTriple_applyGammaPInt_eq_sl3Act_gammaRat p hp hdom, ← sl3Act_mul_assoc]
    congr 1
    funext i; ext r c
    simp only [q, mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum, map_mul]

private lemma isInNodalCodim2_applyGammaPInt (p : ℕ) [Fact p.Prime] (N : MatTriple ℤ) :
    IsInNodalCodim2 (mapTriple (Int.castRingHom (ZMod p)) (applyGammaPInt p N)) := by
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  refine ⟨![0, 0, 1], mapTriple f (applyGammaPInt p N) 2 *ᵥ ![0, 0, 1],
    fun h => (one_ne_zero (α := ZMod p)) (by simpa using congrFun h 2), fun i => ?_⟩
  fin_cases i
  · refine ⟨0, ?_⟩
    ext r; simp [mapTriple, applyGammaPInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨0, ?_⟩
    ext r; simp [mapTriple, applyGammaPInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · exact ⟨1, by simp only [one_smul]; rfl⟩

private lemma not_dvd_fourA2Int_of_not_dvd_sixteenDeltaPrimeInt {p : ℕ} {M : MatTriple ℤ}
    (ha4 : (p : ℤ) ∣ a4Int M) (hdp : ¬ ((p : ℤ) ∣ sixteenDeltaPrimeInt M)) :
    ¬ ((p : ℤ) ∣ fourA2Int M) := by
  intro h4
  apply hdp
  exact dvd_sub (dvd_pow h4 (by decide)) (dvd_mul_of_dvd_right ha4 _)

private lemma exists_derivA4_ne_zero_mod_p (p : ℕ) [Fact p.Prime] {M : MatTriple ℤ}
    (ha4 : (p : ℤ) ^ 2 ∣ a4Int M)
    (hnon : ∃ W : MatTriple ℤ, IsSymTriple W ∧
      ¬ (((p : ℤ) ^ 2) ∣ a4Int (fun i => M i + (p : ℤ) • W i))) :
    ∃ Wp : MatTriple (ZMod p), IsSymTriple Wp ∧
      derivA4 (mapTriple (Int.castRingHom (ZMod p)) M) Wp ≠ 0 := by
  obtain ⟨W, hW, hndvd⟩ := hnon
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  refine ⟨mapTriple f W, isSymTriple_mapTriple f hW, ?_⟩
  rw [← map_derivA4]
  intro hzero
  have hdvd : (p : ℤ) ∣ derivA4 M W := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hmod := a4Int_add_smul_mod_sq M W (p : ℤ)
  have hrhs : (p : ℤ) ^ 2 ∣ a4Int M + (p : ℤ) * derivA4 M W := by
    refine dvd_add ha4 ?_
    rw [sq]; exact mul_dvd_mul_left (p : ℤ) hdvd
  exact hndvd ((Int.ModEq.dvd_iff hmod).mpr hrhs)

private lemma rank1_normal_properties (p : ℕ) [Fact p.Prime] {N : MatTriple ℤ}
    (hNsym : IsSymTriple N) (ha4 : (p : ℤ) ^ 2 ∣ a4Int N)
    (hnon : ∃ W : MatTriple ℤ, IsSymTriple W ∧
      ¬ (((p : ℤ) ^ 2) ∣ a4Int (fun i => N i + (p : ℤ) • W i)))
    (hdom : IsInGammaPDomain p N) :
    let f := Int.castRingHom (ZMod p)
    let Np := mapTriple f N
    (Np 2 2 2 ≠ 0) ∧ (apolarForm Np ≠ 0) ∧
      (∀ a b : ZMod p,
        a * Np 0 0 0 + b * Np 1 0 0 = 0 →
        a * Np 0 0 1 + b * Np 1 0 1 = 0 →
        a * Np 0 1 1 + b * Np 1 1 1 = 0 → a = 0 ∧ b = 0) := by
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let Np := mapTriple f N
  have hNpsym : IsSymTriple Np := isSymTriple_mapTriple f hNsym
  have hp0 : ∀ z : ℤ, (p : ℤ) ∣ z → f z = 0 := fun z hz =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hz
  have hp2 : ∀ z : ℤ, (p : ℤ) ^ 2 ∣ z → f z = 0 := fun z hz =>
    hp0 z (dvd_trans (dvd_pow_self _ (by decide)) hz)
  have hNp2 : Np 2 = Matrix.diagonal ![0, 0, Np 2 2 2] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Np, mapTriple, hp2 _ hdom.1, hp2 _ hdom.2.1, hp2 _ hdom.2.2.1, hp2 _ hdom.2.2.2.1,
        hp0 _ hdom.2.2.2.2.1, hp0 _ hdom.2.2.2.2.2.1, hp0 _ hdom.2.2.2.2.2.2.1,
        hp0 _ hdom.2.2.2.2.2.2.2]
  obtain ⟨Wp, hWp, hderne⟩ := exists_derivA4_ne_zero_mod_p p ha4 hnon
  rw [derivA4_rank1_normalForm (Np 2 2 2) hNp2] at hderne
  have hu : Np 2 2 2 ≠ 0 := fun h => hderne (by simp [h])
  have hap : apolarForm Np ≠ 0 := fun h => hderne (by simp [h])
  have hdet : det3Block (Wp 2) (Np 0) (Np 1) ≠ 0 := fun h => hderne (by simp [h])
  refine ⟨hu, hap, fun a b h00 h01 h11 => ?_⟩
  -- Row 1 and row 2 of the 3x3 matrix in det3Block are linearly independent since det ≠ 0
  let M3 : Matrix (Fin 3) (Fin 3) (ZMod p) :=
    ![![Wp 2 0 0, Wp 2 0 1, Wp 2 1 1], ![Np 0 0 0, Np 0 0 1, Np 0 1 1],
      ![Np 1 0 0, Np 1 0 1, Np 1 1 1]]
  have hkill : M3.transpose *ᵥ ![0, a, b] = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three, Pi.zero_apply]
    match j with
    | 0 =>
      simp only [M3, Matrix.cons_val, mul_zero, zero_add]
      linear_combination h00
    | 1 =>
      simp only [M3, Matrix.cons_val, mul_zero, zero_add]
      linear_combination h01
    | 2 =>
      simp only [M3, Matrix.cons_val, mul_zero, zero_add]
      linear_combination h11
  have hM3det : M3.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hv0 : (![0, a, b] : Fin 3 → ZMod p) = 0 := by
    have hmul := congrArg (M3.transpose.adjugate *ᵥ ·) hkill
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hM3det
  exact ⟨by simpa using congrFun hv0 1, by simpa using congrFun hv0 2⟩

/-- **Constructive Rank-1 Repair Theorem (Missing Lemma 8.6', Part 1: Existence & Invariant
Preservation)**: for EVERY odd prime `p ≥ 3` and every `M ∈ W_p^{(α, 2)}`, there exists an
explicit `N` in the same `SL_3(ℤ) × SL_3(ℤ)`-orbit lying in `IsInGammaPDomain p` such that
`M' := applyGammaPInt p N` is an integral symmetric triple in `Z_p ∩ {p ∤ 16 Δ'}` in the EXACT
same `G'(ℚ)`-orbit (via `γ_p`), with `p^2 ∣ a4Int (M' + p • W)` for all symmetric `W` and
identical `(invA2, invA4, invDeltaPrime, invDelta)`. -/
theorem constructive_rank1_repair (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {M : MatTriple ℤ} (hM : IsInRank1ModP2Locus p M) :
    ∃ N : MatTriple ℤ,
      SL3IntOrbitEq M N ∧ IsInGammaPDomain p N ∧
      let M' := applyGammaPInt p N
      IsSymTriple M' ∧
      GPrimeRatOrbitEq M M' ∧
      IsInNodalCodim2 (mapTriple (Int.castRingHom (ZMod p)) M') ∧
      ¬ ((p : ℤ) ∣ sixteenDeltaPrimeInt M') ∧
      (∀ W : MatTriple ℤ, IsSymTriple W → ((p : ℤ) ^ 2) ∣ a4Int (fun i => M' i + (p : ℤ) • W i)) ∧
      invA2 M' = invA2 M ∧ invA4 M' = invA4 M ∧
      invDeltaPrime M' = invDeltaPrime M ∧ invDelta M' = invDelta M := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := hp_prime.two_le
    omega
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let Mp := mapTriple f M
  have hMpsym : IsSymTriple Mp := isSymTriple_mapTriple f hM.1
  have ha4p : a4Int Mp = 0 := by
    rw [← map_a4Int]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_trans (dvd_pow_self _ (by decide)) hM.2.1)
  obtain ⟨Wp, hWp, hderne⟩ := exists_derivA4_ne_zero_mod_p p hM.2.1 hM.2.2.1
  have hadjne : (adj6x6 Mp).adjugate ≠ 0 := adjugate_ne_zero_of_derivA4_ne_zero hderne
  have hdet0 : (adj6x6 Mp).det = 0 := by simpa [a4Int] using ha4p
  have hdim : Module.finrank (ZMod p) (LinearMap.ker (adj6x6 Mp).mulVecLin) = 1 :=
    finrank_ker_eq_one_of_det_zero_adjugate_ne_zero hdet0 hadjne
  obtain ⟨w, hwne, hSadj, hSne, _, _⟩ := ker_adj6x6_rank1_of_dim_one h2ne hMpsym hdim
  -- Step 1: lift g1p ∈ SL_3(ZMod p) with row 2 = w
  obtain ⟨g1p, hg1pdet, hg1prow⟩ := exists_sl3_row2 hwne
  let S : Matrix (Fin 3) (Fin 3) (ZMod p) := w 0 • Mp 0 + w 1 • Mp 1 + w 2 • Mp 2
  have hSsym : S.transpose = S := by
    simp [S, Matrix.transpose_add, Matrix.transpose_smul, hMpsym 0, hMpsym 1, hMpsym 2]
  have hSdet : S.det = 0 := by
    have h := congrArg Matrix.det hSadj
    simp only [Matrix.det_adjugate, Matrix.det_zero, Fintype.card_fin, Nat.reduceSub] at h
    exact mul_self_eq_zero.mp (by simpa [sq] using h)
  -- Extract rank-1 vector u of S (S = α • u uᵀ): since S.adjugate = 0 and S ≠ 0, some diagonal ≠ 0
  have hSdiag : ∃ k0 : Fin 3, S k0 k0 ≠ 0 := by
    by_contra hd; push Not at hd
    apply hSne; ext i j
    have h00 : S 1 1 * S 2 2 - S 1 2 * S 2 1 = 0 := by
      have h := congrFun (congrFun hSadj 0) 0
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val,
        Matrix.zero_apply] at h; exact h
    have h11 : S 0 0 * S 2 2 - S 0 2 * S 2 0 = 0 := by
      have h := congrFun (congrFun hSadj 1) 1
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val,
        Matrix.zero_apply] at h; exact h
    have h22 : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 0 := by
      have h := congrFun (congrFun hSadj 2) 2
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val,
        Matrix.zero_apply] at h; exact h
    have h10 : S 1 0 = S 0 1 := congrFun (congrFun hSsym 0) 1
    have h20 : S 2 0 = S 0 2 := congrFun (congrFun hSsym 0) 2
    have h21 : S 2 1 = S 1 2 := congrFun (congrFun hSsym 1) 2
    rw [hd 1, hd 2, h21] at h00
    rw [hd 0, hd 2, h20] at h11
    rw [hd 0, hd 1, h10] at h22
    have e12 : S 1 2 = 0 := mul_self_eq_zero.mp (by linear_combination -h00)
    have e02 : S 0 2 = 0 := mul_self_eq_zero.mp (by linear_combination -h11)
    have e01 : S 0 1 = 0 := mul_self_eq_zero.mp (by linear_combination -h22)
    match i, j with
    | 0, 0 => exact hd 0
    | 1, 1 => exact hd 1
    | 2, 2 => exact hd 2
    | 0, 1 => exact e01
    | 1, 0 => exact h10.trans e01
    | 0, 2 => exact e02
    | 2, 0 => exact h20.trans e02
    | 1, 2 => exact e12
    | 2, 1 => exact h21.trans e12
  obtain ⟨k0, hk0⟩ := hSdiag
  let uvec : Fin 3 → ZMod p := fun i => S i k0
  have huvecne : uvec ≠ 0 := fun h => hk0 (congrFun h k0)
  have hSouter : S = (S k0 k0)⁻¹ • Matrix.of (fun i j => uvec i * uvec j) := by
    have h00 : S 1 1 * S 2 2 - S 1 2 * S 2 1 = 0 := by
      have h := congrFun (congrFun hSadj 0) 0
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val,
        Matrix.zero_apply] at h; exact h
    have h01 : -(S 0 1 * S 2 2) + S 0 2 * S 2 1 = 0 := by
      have h := congrFun (congrFun hSadj 0) 1
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val,
        Matrix.zero_apply] at h; exact h
    have h02 : S 0 1 * S 1 2 - S 0 2 * S 1 1 = 0 := by
      have h := congrFun (congrFun hSadj 0) 2
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val,
        Matrix.zero_apply] at h; exact h
    have h11 : S 0 0 * S 2 2 - S 0 2 * S 2 0 = 0 := by
      have h := congrFun (congrFun hSadj 1) 1
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val,
        Matrix.zero_apply] at h; exact h
    have h12 : -(S 0 0 * S 1 2) + S 0 2 * S 1 0 = 0 := by
      have h := congrFun (congrFun hSadj 1) 2
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val,
        Matrix.zero_apply] at h; exact h
    have h22 : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 0 := by
      have h := congrFun (congrFun hSadj 2) 2
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val,
        Matrix.zero_apply] at h; exact h
    have h10 : S 1 0 = S 0 1 := congrFun (congrFun hSsym 0) 1
    have h20 : S 2 0 = S 0 2 := congrFun (congrFun hSsym 0) 2
    have h21 : S 2 1 = S 1 2 := congrFun (congrFun hSsym 1) 2
    simp only [h10, h20, h21] at h00 h01 h02 h11 h12 h22
    ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, uvec]
    field_simp [hk0]
    have hmul : ∀ a b c : Fin 3, S a b * S c c = S a c * S b c := by
      intro a b c
      revert a b c; simp only [forall_fin3]; repeat' apply And.intro
      all_goals
        try simp only [h10, h20, h21]
        first
        | done
        | ring1
        | linear_combination h00
        | linear_combination -h00
        | linear_combination h01
        | linear_combination -h01
        | linear_combination h02
        | linear_combination -h02
        | linear_combination h11
        | linear_combination -h11
        | linear_combination h12
        | linear_combination -h12
        | linear_combination h22
    exact hmul i j k0
  -- Pick g2p ∈ SL_3(ZMod p) whose rows 0 and 1 are orthogonal to uvec (so g2p *ᵥ uvec = ![0, 0, c])
  obtain ⟨g2p, hg2pdet, hg2p0, hg2p1⟩ := exists_sl3_first_two_rows_perp huvecne
  obtain ⟨g1, hg1det, hg1map⟩ := exists_sl3_int_lift p g1p hg1pdet
  obtain ⟨g2, hg2det, hg2map⟩ := exists_sl3_int_lift p g2p hg2pdet
  let N1 : MatTriple ℤ := sl3Act g1 g2 M
  have hN1sym : IsSymTriple N1 := isSymTriple_sl3Act g1 g2 hM.1
  have hN1orb : SL3IntOrbitEq M N1 := ⟨g1, g2, hg1det, hg2det, rfl⟩
  have hN1map : mapTriple f N1 = sl3Act g1p g2p Mp := by
    funext i; ext r c
    simp only [N1, Mp, mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum, map_mul]
    simp_rw [show ∀ a b, f (g1 a b) = g1p a b from fun a b => by
        simpa [Matrix.map_apply] using congrFun (congrFun hg1map a) b,
      show ∀ a b, f (g2 a b) = g2p a b from fun a b => by
        simpa [Matrix.map_apply] using congrFun (congrFun hg2map a) b]
  have hN1p2 : mapTriple f N1 2 = Matrix.diagonal ![0, 0, mapTriple f N1 2 2 2] := by
    have hgu0 : (g2p *ᵥ uvec) 0 = 0 := by simpa [Matrix.mulVec] using hg2p0
    have hgu1 : (g2p *ᵥ uvec) 1 = 0 := by simpa [Matrix.mulVec] using hg2p1
    have hN1_2 : mapTriple f N1 2 = g2p * S * g2p.transpose := by
      rw [hN1map]
      simp only [sl3Act, Fin.sum_univ_three, S, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      rw [congrFun hg1prow 0, congrFun hg1prow 1, congrFun hg1prow 2]
    have houter : g2p * Matrix.of (fun i j => uvec i * uvec j) * g2p.transpose =
        Matrix.of (fun i j => (g2p *ᵥ uvec) i * (g2p *ᵥ uvec) j) := by
      ext r c; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hN1_2, hSouter, Matrix.mul_smul, Matrix.smul_mul, houter]
    ext r c
    match r, c with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp [hgu0, hgu1]
  -- Write N1 2 = diag(0, 0, u) + p • E over ℤ!
  have hdvd_N1 : ∀ r c : Fin 3, ¬ (r = 2 ∧ c = 2) → (p : ℤ) ∣ N1 2 r c := by
    intro r c hrc
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrFun (congrFun hN1p2 r) c
    match r, c with
    | 2, 2 => exact absurd ⟨rfl, rfl⟩ hrc
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 =>
      simpa [mapTriple, f] using h
  let u : ℤ := N1 2 2 2
  let E : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r c =>
    if r = 2 ∧ c = 2 then 0 else N1 2 r c / (p : ℤ)
  have hEsym : E.transpose = E := by
    ext r c; simp only [E, Matrix.transpose_apply, Matrix.of_apply, and_comm]
    have hsym : N1 2 c r = N1 2 r c := congrFun (congrFun (hN1sym 2) r) c
    rw [hsym]
  have hN1_2_eq : N1 2 = Matrix.diagonal ![0, 0, u] + (p : ℤ) • E := by
    ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, E,
      Matrix.of_apply, smul_eq_mul]
    revert r c; simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, Matrix.cons_val,
        zero_add, mul_zero, add_zero]
      first
      | rfl
      | exact (Int.mul_ediv_cancel' (hdvd_N1 _ _ (by decide))).symm
  -- By a4Int_mod_p2_rank1_linear + non-mod-p reason, det3Block E A B = 0 mod p and (A, B) indep!
  have ha4N1 : (p : ℤ) ^ 2 ∣ a4Int N1 := by
    rw [a4Int_sl3Act g1 g2 hM.1, hg1det, hg2det]; simpa using hM.2.1
  have hnonN1 : ∃ W : MatTriple ℤ, IsSymTriple W ∧
      ¬ (((p : ℤ) ^ 2) ∣ a4Int (fun i => N1 i + (p : ℤ) • W i)) := by
    obtain ⟨W, hW, hndvd⟩ := hM.2.2.1
    refine ⟨sl3Act g1 g2 W, isSymTriple_sl3Act g1 g2 hW, fun hd => hndvd ?_⟩
    have hadd : (fun i => N1 i + (p : ℤ) • sl3Act g1 g2 W i) =
        sl3Act g1 g2 (fun i => M i + (p : ℤ) • W i) := by
      funext i; ext r c
      simp only [N1, sl3Act, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, smul_eq_mul]
      ring
    rw [hadd, a4Int_sl3Act g1 g2 (fun i => by
      simp only [Matrix.transpose_add, Matrix.transpose_smul, hM.1 i, hW i]), hg1det, hg2det] at hd
    simpa using hd
  obtain ⟨Wp1, hWp1, hder1⟩ := exists_derivA4_ne_zero_mod_p p ha4N1 hnonN1
  rw [derivA4_rank1_normalForm (mapTriple f N1 2 2 2) hN1p2] at hder1
  have hup : f u ≠ 0 := fun h => hder1 (by simp [u, mapTriple, h])
  have happ : apolarForm (mapTriple f N1) ≠ 0 := fun h => hder1 (by simp [h])
  have hdetWp : det3Block (Wp1 2) (mapTriple f N1 0) (mapTriple f N1 1) ≠ 0 :=
    fun h => hder1 (by simp [h])
  -- Now a4Int_mod_p2_rank1_linear gives p ∣ det3Block E (N1 0) (N1 1)
  have hdetE0 : det3Block (E.map f) (mapTriple f N1 0) (mapTriple f N1 1) = 0 := by
    have hmod := a4Int_mod_p2_rank1_linear (p : ℤ) u hN1sym hEsym hN1_2_eq
    have hdvd_prod : (p : ℤ) ^ 2 ∣
        (p : ℤ) * u ^ 3 * apolarForm N1 * det3Block E (N1 0) (N1 1) :=
      (Int.ModEq.dvd_iff hmod).mp ha4N1
    have hdvd_rhs : (p : ℤ) ∣ u ^ 3 * apolarForm N1 * det3Block E (N1 0) (N1 1) := by
      rcases hdvd_prod with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      have h1 : (p : ℤ) * (u ^ 3 * apolarForm N1 * det3Block E (N1 0) (N1 1)) =
          (p : ℤ) * ((p : ℤ) * k) := by linear_combination hk
      exact mul_left_cancel₀ hpz h1
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_rhs
    change f (u ^ 3 * apolarForm N1 * det3Block E (N1 0) (N1 1)) = 0 at h0
    rw [map_mul, map_mul, map_pow, map_apolarForm, map_det3Block] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero 3 hup) happ)
  -- Since det3Block (Wp1 2) A B ≠ 0 and det3Block E A B = 0, E[:2,:2] ∈ span(A[:2,:2], B[:2,:2])!
  let M3 : Matrix (Fin 3) (Fin 3) (ZMod p) :=
    ![![E.map f 0 0, E.map f 0 1, E.map f 1 1],
      ![mapTriple f N1 0 0 0, mapTriple f N1 0 0 1, mapTriple f N1 0 1 1],
      ![mapTriple f N1 1 0 0, mapTriple f N1 1 0 1, mapTriple f N1 1 1 1]]
  have hM3det0 : M3.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdetE0
  obtain ⟨cvec, hcvec_ne, hcvec_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM3det0
  have hc0ne : cvec 0 ≠ 0 := by
    intro hc0
    let M3w : Matrix (Fin 3) (Fin 3) (ZMod p) :=
      ![![Wp1 2 0 0, Wp1 2 0 1, Wp1 2 1 1],
        ![mapTriple f N1 0 0 0, mapTriple f N1 0 0 1, mapTriple f N1 0 1 1],
        ![mapTriple f N1 1 0 0, mapTriple f N1 1 0 1, mapTriple f N1 1 1 1]]
    have hkillw : M3w.transpose *ᵥ cvec = 0 := by
      ext j
      have hj := congrFun hcvec_ker j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.zero_apply] at hj ⊢
      match j with
      | 0 | 1 | 2 =>
        simp only [M3, M3w, Matrix.cons_val, hc0, mul_zero, zero_add] at hj ⊢
        exact hj
    have hM3wdet : M3w.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hmul := congrArg (M3w.transpose.adjugate *ᵥ ·) hkillw
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hcvec_ne ((smul_eq_zero.mp hmul).resolve_left hM3wdet)
  -- Pick integer lifts lam, mu of cvec 1 / cvec 0 and cvec 2 / cvec 0
  let lam : ℤ := ((cvec 1 / cvec 0).val : ℤ)
  let mu : ℤ := ((cvec 2 / cvec 0).val : ℤ)
  have hlam : f lam = cvec 1 / cvec 0 := by simp [lam, f]
  have hmu : f mu = cvec 2 / cvec 0 := by simp [mu, f]
  let g1fix : Matrix (Fin 3) (Fin 3) ℤ :=
    ![![1, 0, 0], ![0, 1, 0], ![(p : ℤ) * lam, (p : ℤ) * mu, 1]]
  have hg1fix : g1fix.det = 1 := by rw [Matrix.det_fin_three]; simp [g1fix]
  let N : MatTriple ℤ := sl3Act g1fix 1 N1
  have hNorb : SL3IntOrbitEq M N :=
    sl3IntOrbitEq_trans hN1orb ⟨g1fix, 1, hg1fix, Matrix.det_one, rfl⟩
  have hN2eq : N 2 = ((p : ℤ) * lam) • N1 0 + ((p : ℤ) * mu) • N1 1 + N1 2 := by
    simp [N, sl3Act, g1fix, Fin.sum_univ_three]
  have hNdom : IsInGammaPDomain p N := by
    have hrel00 : f (E 0 0 + lam * N1 0 0 0 + mu * N1 1 0 0) = 0 := by
      have h0 := congrFun hcvec_ker 0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.zero_apply] at h0
      simp only [M3, Matrix.cons_val, Matrix.map_apply, mapTriple] at h0
      simp only [map_add, map_mul, hlam, hmu]
      field_simp [hc0ne]; linear_combination h0
    have hrel01 : f (E 0 1 + lam * N1 0 0 1 + mu * N1 1 0 1) = 0 := by
      have h1 := congrFun hcvec_ker 1
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.zero_apply] at h1
      simp only [M3, Matrix.cons_val, Matrix.map_apply, mapTriple] at h1
      simp only [map_add, map_mul, hlam, hmu]
      field_simp [hc0ne]; linear_combination h1
    have hrel11 : f (E 1 1 + lam * N1 0 1 1 + mu * N1 1 1 1) = 0 := by
      have h2 := congrFun hcvec_ker 2
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.zero_apply] at h2
      simp only [M3, Matrix.cons_val, Matrix.map_apply, mapTriple] at h2
      simp only [map_add, map_mul, hlam, hmu]
      field_simp [hc0ne]; linear_combination h2
    have h00d : (p : ℤ) ^ 2 ∣ N 2 0 0 := by
      have h1 : (p : ℤ) ∣ E 0 0 + lam * N1 0 0 0 + mu * N1 1 0 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hrel00
      have heq : N 2 0 0 = (p : ℤ) * (E 0 0 + lam * N1 0 0 0 + mu * N1 1 0 0) := by
        rw [hN2eq, hN1_2_eq]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.cons_val,
          smul_eq_mul, ↓reduceIte]
        ring
      rw [heq, sq]; exact mul_dvd_mul_left (p : ℤ) h1
    have h01d : (p : ℤ) ^ 2 ∣ N 2 0 1 := by
      have h1 : (p : ℤ) ∣ E 0 1 + lam * N1 0 0 1 + mu * N1 1 0 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hrel01
      have heq : N 2 0 1 = (p : ℤ) * (E 0 1 + lam * N1 0 0 1 + mu * N1 1 0 1) := by
        rw [hN2eq, hN1_2_eq]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
          Fin.reduceEq, ↓reduceIte]
        ring
      rw [heq, sq]; exact mul_dvd_mul_left (p : ℤ) h1
    have h11d : (p : ℤ) ^ 2 ∣ N 2 1 1 := by
      have h1 : (p : ℤ) ∣ E 1 1 + lam * N1 0 1 1 + mu * N1 1 1 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hrel11
      have heq : N 2 1 1 = (p : ℤ) * (E 1 1 + lam * N1 0 1 1 + mu * N1 1 1 1) := by
        rw [hN2eq, hN1_2_eq]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.cons_val,
          smul_eq_mul, ↓reduceIte]
        ring
      rw [heq, sq]; exact mul_dvd_mul_left (p : ℤ) h1
    have hNsym : IsSymTriple N := isSymTriple_sl3Act g1fix 1 hN1sym
    have h10d : (p : ℤ) ^ 2 ∣ N 2 1 0 := by
      have h : N 2 1 0 = N 2 0 1 := congrFun (congrFun (hNsym 2) 0) 1
      rw [h]; exact h01d
    have h02d : (p : ℤ) ∣ N 2 0 2 := by
      rw [hN2eq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (hdvd_N1 0 2 (by decide))
    have h20d : (p : ℤ) ∣ N 2 2 0 := by
      have h : N 2 2 0 = N 2 0 2 := congrFun (congrFun (hNsym 2) 0) 2
      rw [h]; exact h02d
    have h12d : (p : ℤ) ∣ N 2 1 2 := by
      rw [hN2eq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (hdvd_N1 1 2 (by decide))
    have h21d : (p : ℤ) ∣ N 2 2 1 := by
      have h : N 2 2 1 = N 2 1 2 := congrFun (congrFun (hNsym 2) 1) 2
      rw [h]; exact h12d
    exact ⟨h00d, h01d, h10d, h11d, h02d, h20d, h12d, h21d⟩
  have hNsym : IsSymTriple N := isSymTriple_sl3Act g1fix 1 hN1sym
  let M' := applyGammaPInt p N
  have hM'sym : IsSymTriple M' := isSymTriple_applyGammaPInt p hNsym
  have hGorb : GPrimeRatOrbitEq M M' := gPrimeRatOrbitEq_applyGammaPInt p hp0 hNorb hNdom
  have hinv := invariants_eq_of_gPrimeRatOrbitEq hM.1 hM'sym hGorb
  have hZ : IsInNodalCodim2 (mapTriple f M') := isInNodalCodim2_applyGammaPInt p N
  refine ⟨N, hNorb, hNdom, hM'sym, hGorb, hZ, ?_, ?_, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1⟩
  · rw [hinv.2.2.2.2.2.2]; exact hM.2.2.2
  · intro W hW; exact a4Int_on_nodalCodim2_mod_p_reasons p hM'sym hW hZ

/-- **Constructive Rank-1 Repair Theorem (Missing Lemma 8.6', Part 2: Well-Definedness on
`SL_3(ℤ) × SL_3(ℤ)`-Orbits)**: for every odd prime `p ≥ 3`, if `M1, M2 ∈ W_p^{(α, 2)}` lie in
the same `SL_3(ℤ) × SL_3(ℤ)`-orbit, then ANY two `γ_p`-images `applyGammaPInt p N1` and
`applyGammaPInt p N2` lie in the SAME `SL_3(ℤ) × SL_3(ℤ)`-orbit! -/
theorem rank1_repair_well_defined_on_orbits (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {M1 M2 N1 N2 : MatTriple ℤ}
    (hM1 : IsInRank1ModP2Locus p M1)
    (hM12 : SL3IntOrbitEq M1 M2)
    (hN1 : SL3IntOrbitEq M1 N1) (hdom1 : IsInGammaPDomain p N1)
    (hN2 : SL3IntOrbitEq M2 N2) (hdom2 : IsInGammaPDomain p N2) :
    SL3IntOrbitEq (applyGammaPInt p N1) (applyGammaPInt p N2) := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd; have hge := hp_prime.two_le; omega
  have hN12 : SL3IntOrbitEq N1 N2 :=
    sl3IntOrbitEq_trans (sl3IntOrbitEq_symm hN1) (sl3IntOrbitEq_trans hM12 hN2)
  obtain ⟨k1, k2, hk1det, hk2det, hN2eq⟩ := hN12
  obtain ⟨a1, a2, ha1, ha2, hN1eq⟩ := hN1
  have hN1sym : IsSymTriple N1 := hN1eq ▸ isSymTriple_sl3Act a1 a2 hM1.1
  have hN2sym : IsSymTriple N2 := hN2eq ▸ isSymTriple_sl3Act k1 k2 hN1sym
  have ha4N1 : (p : ℤ) ^ 2 ∣ a4Int N1 := by
    rw [hN1eq, a4Int_sl3Act a1 a2 hM1.1, ha1, ha2]; simpa using hM1.2.1
  have hnonN1 : ∃ W : MatTriple ℤ, IsSymTriple W ∧
      ¬ (((p : ℤ) ^ 2) ∣ a4Int (fun i => N1 i + (p : ℤ) • W i)) := by
    obtain ⟨W, hW, hndvd⟩ := hM1.2.2.1
    refine ⟨sl3Act a1 a2 W, isSymTriple_sl3Act a1 a2 hW, fun hd => hndvd ?_⟩
    have hadd : (fun i => N1 i + (p : ℤ) • sl3Act a1 a2 W i) =
        sl3Act a1 a2 (fun i => M1 i + (p : ℤ) • W i) := by
      funext i; ext r c
      simp only [hN1eq, sl3Act, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, smul_eq_mul]
      ring
    rw [hadd, a4Int_sl3Act a1 a2 (fun i => by
      simp only [Matrix.transpose_add, Matrix.transpose_smul, hM1.1 i, hW i]), ha1, ha2] at hd
    simpa using hd
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hpz0 : ∀ z : ℤ, (p : ℤ) ∣ z → f z = 0 := fun z hz =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hz
  have hpz2 : ∀ z : ℤ, (p : ℤ) ^ 2 ∣ z → f z = 0 := fun z hz =>
    hpz0 z (dvd_trans (dvd_pow_self _ (by decide)) hz)
  have hprops := rank1_normal_properties p hN1sym ha4N1 hnonN1 hdom1
  -- Step 1: p ∣ k1 2 0 and p ∣ k1 2 1 by uniqueness of rank-1 slice of N1 mod p
  let N1p := mapTriple f N1
  let N2p := mapTriple f N2
  have hN1psym : IsSymTriple N1p := isSymTriple_mapTriple f hN1sym
  have hN1p2 : N1p 2 = Matrix.diagonal ![0, 0, N1p 2 2 2] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [N1p, mapTriple, hpz2 _ hdom1.1, hpz2 _ hdom1.2.1, hpz2 _ hdom1.2.2.1,
        hpz2 _ hdom1.2.2.2.1, hpz0 _ hdom1.2.2.2.2.1, hpz0 _ hdom1.2.2.2.2.2.1,
        hpz0 _ hdom1.2.2.2.2.2.2.1, hpz0 _ hdom1.2.2.2.2.2.2.2]
  have hN2p2 : N2p 2 = Matrix.diagonal ![0, 0, N2p 2 2 2] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [N2p, mapTriple, hpz2 _ hdom2.1, hpz2 _ hdom2.2.1, hpz2 _ hdom2.2.2.1,
        hpz2 _ hdom2.2.2.2.1, hpz0 _ hdom2.2.2.2.2.1, hpz0 _ hdom2.2.2.2.2.2.1,
        hpz0 _ hdom2.2.2.2.2.2.2.1, hpz0 _ hdom2.2.2.2.2.2.2.2]
  have ha4p : a4Int N1p = 0 := by
    rw [← map_a4Int]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_trans (dvd_pow_self _ (by decide)) ha4N1)
  obtain ⟨Wp, _, hderne⟩ := exists_derivA4_ne_zero_mod_p p ha4N1 hnonN1
  have hdim1 : Module.finrank (ZMod p) (LinearMap.ker (adj6x6 N1p).mulVecLin) = 1 :=
    finrank_ker_eq_one_of_det_zero_adjugate_ne_zero (by simpa [a4Int] using ha4p)
      (adjugate_ne_zero_of_derivA4_ne_zero hderne)
  obtain ⟨w0, hw0ne, _, _, _, hw0uniq⟩ := ker_adj6x6_rank1_of_dim_one h2ne hN1psym hdim1
  have he2adj : ((![0, 0, 1] : Fin 3 → ZMod p) 0 • N1p 0 +
      (![0, 0, 1] : Fin 3 → ZMod p) 1 • N1p 1 +
      (![0, 0, 1] : Fin 3 → ZMod p) 2 • N1p 2).adjugate = 0 := by
    have hsum : (![0, 0, 1] : Fin 3 → ZMod p) 0 • N1p 0 +
        (![0, 0, 1] : Fin 3 → ZMod p) 1 • N1p 1 +
        (![0, 0, 1] : Fin 3 → ZMod p) 2 • N1p 2 = N1p 2 := by
      simp only [Matrix.cons_val, zero_smul, zero_add, one_smul]
    rw [hsum, hN1p2]
    ext i j
    simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.zero_apply]
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
  obtain ⟨ce2, hce2⟩ := hw0uniq ![0, 0, 1]
    (fun h => (one_ne_zero (α := ZMod p)) (by simpa using congrFun h 2)) he2adj
  have hk1pdet : (k1.map f).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hk1det, map_one]
  have hk2pdet : (k2.map f).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hk2det, map_one]
  have hN2pmap : N2p = sl3Act (k1.map f) (k2.map f) N1p := by
    funext i; ext r c
    simp only [N2p, N1p, hN2eq, mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum, map_mul]
  let w1 : Fin 3 → ZMod p := fun j => f (k1 2 j)
  have hw1ne : w1 ≠ 0 := fun h => by
    have hdz : (k1.map f).det = 0 := Matrix.det_eq_zero_of_row_eq_zero 2 (fun j => congrFun h j)
    rw [hk1pdet] at hdz; exact one_ne_zero hdz
  have hw1adj : (w1 0 • N1p 0 + w1 1 • N1p 1 + w1 2 • N1p 2).adjugate = 0 := by
    have hN2_2_eq : N2p 2 = (k2.map f) * (w1 0 • N1p 0 + w1 1 • N1p 1 + w1 2 • N1p 2) *
        (k2.map f).transpose := by
      rw [hN2pmap]
      simp [sl3Act, Fin.sum_univ_three, w1, Matrix.mul_add, Matrix.add_mul]
    have hN2adj : (N2p 2).adjugate = 0 := by
      rw [hN2p2]; ext i j
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.diagonal_apply]
      fin_cases i <;> fin_cases j <;> simp
    rw [hN2_2_eq, adjugate_mul_distrib_fin3, adjugate_mul_distrib_fin3] at hN2adj
    have hmul := congrArg (fun X => (k2.map f).transpose * X * (k2.map f)) hN2adj
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hmul
    have hL : (k2.map f).transpose * (k2.map f).transpose.adjugate = 1 := by
      rw [Matrix.mul_adjugate, Matrix.det_transpose, hk2pdet, one_smul]
    have hR : (k2.map f).adjugate * (k2.map f) = 1 := by
      rw [Matrix.adjugate_mul, hk2pdet, one_smul]
    calc (w1 0 • N1p 0 + w1 1 • N1p 1 + w1 2 • N1p 2).adjugate
        = 1 * (w1 0 • N1p 0 + w1 1 • N1p 1 + w1 2 • N1p 2).adjugate * 1 := by simp
      _ = ((k2.map f).transpose * (k2.map f).transpose.adjugate) *
          (w1 0 • N1p 0 + w1 1 • N1p 1 + w1 2 • N1p 2).adjugate *
          ((k2.map f).adjugate * (k2.map f)) := by rw [hL, hR]
      _ = 0 := by simpa [Matrix.mul_assoc] using hmul
  obtain ⟨cw1, hcw1⟩ := hw0uniq w1 hw1ne hw1adj
  have hce2ne : ce2 ≠ 0 :=
    fun h => (one_ne_zero (α := ZMod p)) (by simpa [h] using congrFun hce2 2)
  have hk1_20_p : (p : ℤ) ∣ k1 2 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hw00 : w0 0 = 0 :=
      (mul_eq_zero.mp (by simpa using congrFun hce2.symm 0)).resolve_left hce2ne
    simpa [w1, hw00] using congrFun hcw1 0
  have hk1_21_p : (p : ℤ) ∣ k1 2 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hw01 : w0 1 = 0 :=
      (mul_eq_zero.mp (by simpa using congrFun hce2.symm 1)).resolve_left hce2ne
    simpa [w1, hw01] using congrFun hcw1 1
  have hk1_22_ne : f (k1 2 2) ≠ 0 := fun h => hw1ne (by
    ext j; fin_cases j
    · exact hpz0 _ hk1_20_p
    · exact hpz0 _ hk1_21_p
    · exact h)
  -- Step 2: p ∣ k2 0 2 and p ∣ k2 1 2 from N2p 2 = (f k1 2 2) • (k2p * diag(0,0,u) * k2pᵀ)
  have hN2p2_entry : ∀ r : Fin 3, N2p 2 r r = f (k1 2 2) * N1p 2 2 2 * (f (k2 r 2)) ^ 2 := by
    intro r
    have h := congrFun (congrFun (congrArg (fun X => X 2) hN2pmap) r) r
    let u1 : ZMod p := N1p 2 2 2
    have hu1 : N1p 2 = Matrix.diagonal ![0, 0, u1] := hN1p2
    simp only [sl3Act, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three, smul_eq_mul,
      hpz0 _ hk1_20_p, hpz0 _ hk1_21_p, zero_mul, zero_add, hu1, Matrix.diagonal_apply,
      Fin.reduceEq, ↓reduceIte, Matrix.cons_val, mul_zero, add_zero] at h
    simpa [u1, sq, mul_comm, mul_left_comm, mul_assoc] using h
  have hk2_02_p : (p : ℤ) ∣ k2 0 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := hN2p2_entry 0
    have h0 : N2p 2 0 0 = 0 := by rw [hN2p2]; simp
    rw [h0] at h
    exact mul_self_eq_zero.mp (by
      simpa [sq] using (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hk1_22_ne hprops.1))
  have hk2_12_p : (p : ℤ) ∣ k2 1 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := hN2p2_entry 1
    have h0 : N2p 2 1 1 = 0 := by rw [hN2p2]; simp
    rw [h0] at h
    exact mul_self_eq_zero.mp (by
      simpa [sq] using (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hk1_22_ne hprops.1))
  -- Step 3: p^2 ∣ k1 2 0 and p^2 ∣ k1 2 1 from N2 2[:2,:2] mod p^2 + linear independence of (A, B)
  obtain ⟨a, ha⟩ := hk1_20_p
  obtain ⟨b, hb⟩ := hk1_21_p
  have hp2_k2N1_2 : ∀ r c : Fin 2, (p : ℤ) ^ 2 ∣
      (k2 * N1 2 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by
    intro r c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    have hkr2 : (p : ℤ) ∣ k2 ⟨r.1, by omega⟩ 2 := by fin_cases r <;> assumption
    have hkc2 : (p : ℤ) ∣ k2 ⟨c.1, by omega⟩ 2 := by fin_cases c <;> assumption
    have hterm : ∀ i j : Fin 3, (p : ℤ) ^ 2 ∣
        k2 ⟨r.1, by omega⟩ i * N1 2 i j * k2 ⟨c.1, by omega⟩ j := by
      intro i j; fin_cases i <;> fin_cases j
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdom1.1 _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdom1.2.1 _) _
      · rw [sq]; exact mul_dvd_mul (dvd_mul_of_dvd_right hdom1.2.2.2.2.1 _) hkc2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdom1.2.2.1 _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdom1.2.2.2.1 _) _
      · rw [sq]; exact mul_dvd_mul (dvd_mul_of_dvd_right hdom1.2.2.2.2.2.2.1 _) hkc2
      · rw [sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul hkr2 hdom1.2.2.2.2.2.1) _
      · rw [sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul hkr2 hdom1.2.2.2.2.2.2.2) _
      · rw [sq]; rw [mul_right_comm]; exact dvd_mul_of_dvd_left (mul_dvd_mul hkr2 hkc2) _
    have hexpand : ∀ x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℤ,
        (x0 + x1 + x2) * y0 + (z0 + z1 + z2) * y1 + ((k2 ⟨r.1, by omega⟩ 0 * N1 2 0 2 +
          k2 ⟨r.1, by omega⟩ 1 * N1 2 1 2 + k2 ⟨r.1, by omega⟩ 2 * N1 2 2 2) * y2) =
        x0 * y0 + x1 * y0 + x2 * y0 + z0 * y1 + z1 * y1 + z2 * y1 +
          k2 ⟨r.1, by omega⟩ 0 * N1 2 0 2 * y2 + k2 ⟨r.1, by omega⟩ 1 * N1 2 1 2 * y2 +
          k2 ⟨r.1, by omega⟩ 2 * N1 2 2 2 * y2 := by intros; ring
    rw [hexpand]
    exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
      (hterm 0 0) (hterm 1 0)) (hterm 2 0)) (hterm 0 1)) (hterm 1 1)) (hterm 2 1))
      (hterm 0 2)) (hterm 1 2)) (hterm 2 2)
  have hlin_comb : ∀ r c : Fin 2,
      f a * (k2.map f * N1p 0 * (k2.map f).transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ +
      f b * (k2.map f * N1p 1 * (k2.map f).transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ = 0 := by
    intro r c
    have hdN2 : (p : ℤ) ^ 2 ∣ N2 2 ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by
      fin_cases r <;> fin_cases c
      · exact hdom2.1
      · exact hdom2.2.1
      · exact hdom2.2.2.1
      · exact hdom2.2.2.2.1
    have hN2rc := congrFun (congrFun (congrArg (fun X => X 2) hN2eq) ⟨r.1, by omega⟩)
      ⟨c.1, by omega⟩
    simp only [sl3Act, Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_three, smul_eq_mul,
      ha, hb] at hN2rc
    have hdsum : (p : ℤ) ^ 2 ∣
        (p : ℤ) * (a * (k2 * N1 0 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ +
          b * (k2 * N1 1 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩) := by
      have hdiff := dvd_sub hdN2 (dvd_mul_of_dvd_right (hp2_k2N1_2 r c) (k1 2 2))
      have heq : N2 2 ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ -
          k1 2 2 * (k2 * N1 2 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ =
          (p : ℤ) * (a * (k2 * N1 0 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ +
            b * (k2 * N1 1 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩) := by
        linear_combination hN2rc
      rwa [heq] at hdiff
    have hdp1 : (p : ℤ) ∣ a * (k2 * N1 0 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ +
        b * (k2 * N1 1 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by
      rcases hdsum with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      have h1 : (p : ℤ) * (a * (k2 * N1 0 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ +
          b * (k2 * N1 1 * k2.transpose) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩) =
          (p : ℤ) * ((p : ℤ) * q) := by linear_combination hq
      exact mul_left_cancel₀ hpz h1
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdp1
    change f _ = 0 at h0
    simpa [N1p, mapTriple, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three] using h0
  -- Cancel invertible upper-left 2x2 block K of k2.map f
  let K : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ![![f (k2 0 0), f (k2 0 1)], ![f (k2 1 0), f (k2 1 1)]]
  have hKdet : K.det ≠ 0 := by
    have hdet3 : (k2.map f).det = K.det * f (k2 2 2) := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp only [K, Matrix.map_apply, Matrix.cons_val, hpz0 _ hk2_02_p, hpz0 _ hk2_12_p]
      ring
    rw [hk2pdet] at hdet3
    intro h0; rw [h0, zero_mul] at hdet3; exact one_ne_zero hdet3
  let M2 : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ![![f a * N1p 0 0 0 + f b * N1p 1 0 0, f a * N1p 0 0 1 + f b * N1p 1 0 1],
      ![f a * N1p 0 0 1 + f b * N1p 1 0 1, f a * N1p 0 1 1 + f b * N1p 1 1 1]]
  have hKMK : K * M2 * K.transpose = 0 := by
    have hs0 : N1p 0 1 0 = N1p 0 0 1 := congrFun (congrFun (hN1psym 0) 0) 1
    have hs1 : N1p 1 1 0 = N1p 1 0 1 := congrFun (congrFun (hN1psym 1) 0) 1
    have hk02 : f (k2 0 2) = 0 := hpz0 _ hk2_02_p
    have hk12 : f (k2 1 2) = 0 := hpz0 _ hk2_12_p
    ext r c
    match r, c with
    | 0, 0 =>
      have hrc : f a * (k2.map f * N1p 0 * (k2.map f).transpose) 0 0 +
          f b * (k2.map f * N1p 1 * (k2.map f).transpose) 0 0 = 0 := hlin_comb 0 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.zero_apply] at hrc ⊢
      simp only [K, M2, Matrix.cons_val, hk02, hs0, hs1] at hrc ⊢
      linear_combination hrc
    | 0, 1 =>
      have hrc : f a * (k2.map f * N1p 0 * (k2.map f).transpose) 0 1 +
          f b * (k2.map f * N1p 1 * (k2.map f).transpose) 0 1 = 0 := hlin_comb 0 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.zero_apply] at hrc ⊢
      simp only [K, M2, Matrix.cons_val, hk02, hk12, hs0, hs1] at hrc ⊢
      linear_combination hrc
    | 1, 0 =>
      have hrc : f a * (k2.map f * N1p 0 * (k2.map f).transpose) 1 0 +
          f b * (k2.map f * N1p 1 * (k2.map f).transpose) 1 0 = 0 := hlin_comb 1 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.zero_apply] at hrc ⊢
      simp only [K, M2, Matrix.cons_val, hk02, hk12, hs0, hs1] at hrc ⊢
      linear_combination hrc
    | 1, 1 =>
      have hrc : f a * (k2.map f * N1p 0 * (k2.map f).transpose) 1 1 +
          f b * (k2.map f * N1p 1 * (k2.map f).transpose) 1 1 = 0 := hlin_comb 1 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.zero_apply] at hrc ⊢
      simp only [K, M2, Matrix.cons_val, hk12, hs0, hs1] at hrc ⊢
      linear_combination hrc
  have hM2zero : M2 = 0 := by
    have h1 := congrArg (fun X => K.adjugate * X * K.transpose.adjugate) hKMK
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    have hL : K.adjugate * K = K.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
      Matrix.adjugate_mul K
    have hR : K.transpose * K.transpose.adjugate =
        K.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [Matrix.mul_adjugate, Matrix.det_transpose]
    have h2 : (K.det * K.det) • M2 = 0 := by
      calc (K.det * K.det) • M2
          = (K.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * M2 *
            (K.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
            simp [smul_smul]
        _ = (K.adjugate * K) * M2 * (K.transpose * K.transpose.adjugate) := by rw [hL, hR]
        _ = K.adjugate * (K * M2 * K.transpose) * K.transpose.adjugate := by
            simp [Matrix.mul_assoc]
        _ = 0 := h1
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero hKdet hKdet)
  have hab0 : f a = 0 ∧ f b = 0 :=
    hprops.2.2 (f a) (f b)
      (by simpa [M2, N1p, f] using congrFun (congrFun hM2zero 0) 0)
      (by simpa [M2, N1p, f] using congrFun (congrFun hM2zero 0) 1)
      (by simpa [M2, N1p, f] using congrFun (congrFun hM2zero 1) 1)
  have hk1_20_p2 : (p : ℤ) ^ 2 ∣ k1 2 0 := by
    rw [ha, sq]; exact mul_dvd_mul_left (p : ℤ) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hab0.1)
  have hk1_21_p2 : (p : ℤ) ^ 2 ∣ k1 2 1 := by
    rw [hb, sq]; exact mul_dvd_mul_left (p : ℤ) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hab0.2)
  -- Step 4: conjugate (k1, k2) by γ_p explicitly over ℤ!
  let q1 : Matrix (Fin 3) (Fin 3) ℤ :=
    ![![k1 0 0, k1 0 1, (p : ℤ) ^ 2 * k1 0 2],
      ![k1 1 0, k1 1 1, (p : ℤ) ^ 2 * k1 1 2],
      ![k1 2 0 / ((p : ℤ) ^ 2), k1 2 1 / ((p : ℤ) ^ 2), k1 2 2]]
  let q2 : Matrix (Fin 3) (Fin 3) ℤ :=
    ![![k2 0 0, k2 0 1, k2 0 2 / (p : ℤ)],
      ![k2 1 0, k2 1 1, k2 1 2 / (p : ℤ)],
      ![(p : ℤ) * k2 2 0, (p : ℤ) * k2 2 1, k2 2 2]]
  let q : ℤ →+* ℚ := Int.castRingHom ℚ
  have hdiv : ∀ (z d : ℤ), d ∣ z → ((z / d : ℤ) : ℚ) = (z : ℚ) / (d : ℚ) := by
    rintro z d ⟨c, rfl⟩
    by_cases hd : d = 0
    · subst hd; simp
    · rw [Int.mul_ediv_cancel_left c hd]; push_cast; field_simp [Int.cast_ne_zero.mpr hd]
  have hq1rat : q1.map q = gamma1Rat p * k1.map q * (gamma1Rat p)⁻¹ := by
    have hinv1 : (gamma1Rat p)⁻¹ = Matrix.diagonal ![1, 1, (p : ℚ) ^ 2] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gamma1Rat, Matrix.mul_apply, Fin.sum_univ_three, hpq]
    rw [hinv1]; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three, q, Int.coe_castRingHom]
    revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [q1, gamma1Rat, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
      first
      | done
      | (push_cast; ring1)
      | (rw [hdiv _ _ hk1_20_p2]; push_cast; field_simp [hpq])
      | (rw [hdiv _ _ hk1_21_p2]; push_cast; field_simp [hpq])
      | field_simp [hpq]
  have hq2rat : q2.map q = gamma2Rat p * k2.map q * (gamma2Rat p)⁻¹ := by
    have hinv2 : (gamma2Rat p)⁻¹ = Matrix.diagonal ![1, 1, (p : ℚ)⁻¹] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gamma2Rat, Matrix.mul_apply, Fin.sum_univ_three, hpq]
    rw [hinv2]; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three, q, Int.coe_castRingHom]
    revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [q2, gamma2Rat, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
      first
      | done
      | (push_cast; ring1)
      | (rw [hdiv _ _ hk2_02_p]; push_cast; field_simp [hpq])
      | (rw [hdiv _ _ hk2_12_p]; push_cast; field_simp [hpq])
      | field_simp [hpq]
  have hgam1det : (gamma1Rat p).det ≠ 0 := by
    simp [gamma1Rat, Matrix.det_diagonal, Fin.prod_univ_three, hpq]
  have hgam2det : (gamma2Rat p).det ≠ 0 := by
    simp [gamma2Rat, Matrix.det_diagonal, Fin.prod_univ_three, hpq]
  refine ⟨q1, q2, ?_, ?_, ?_⟩
  · apply Int.cast_injective (α := ℚ)
    have h := congrArg Matrix.det hq1rat
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, hk1det, map_one] at h
    simpa [q, Int.coe_castRingHom, hgam1det] using h
  · apply Int.cast_injective (α := ℚ)
    have h := congrArg Matrix.det hq2rat
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, hk2det, map_one] at h
    simpa [q, Int.coe_castRingHom, hgam2det] using h
  · funext i; ext r c
    apply Int.cast_injective (α := ℚ)
    have hact_rat : mapTriple q (applyGammaPInt p N2) =
        mapTriple q (sl3Act q1 q2 (applyGammaPInt p N1)) := by
      have hsl_map : ∀ (A B : Matrix (Fin 3) (Fin 3) ℤ) (X : MatTriple ℤ),
          mapTriple q (sl3Act A B X) = sl3Act (A.map q) (B.map q) (mapTriple q X) := by
        intro A B X; funext k; ext a b
        simp only [mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum, map_mul]
      rw [mapTriple_applyGammaPInt_eq_sl3Act_gammaRat p hp0 hdom2,
        hsl_map, mapTriple_applyGammaPInt_eq_sl3Act_gammaRat p hp0 hdom1,
        sl3Act_mul_assoc, hq1rat, hq2rat, Matrix.mul_assoc (gamma1Rat p * k1.map q),
        inv_mul_of_det_ne_zero hgam1det, Matrix.mul_one,
        Matrix.mul_assoc (gamma2Rat p * k2.map q), inv_mul_of_det_ne_zero hgam2det, Matrix.mul_one,
        ← sl3Act_mul_assoc, ← hsl_map, ← hN2eq]
    simpa [mapTriple, q] using congrFun (congrFun (congrFun hact_rat i) r) c

/-- **Constructive Rank-1 Repair Theorem (Missing Lemma 8.6', Part 3: Exact At-Most-3-to-1 Fiber
Bound)**: for every prime `p` (in particular every odd prime `p ≥ 3`) and every symmetric
`M' : MatTriple ℤ` with `p ∤ 16 Δ'(M')`, among any 4 triples `Ms : Fin 4 → MatTriple ℤ` in
`W_p^{(α, 2)}` whose `γ_p`-images lie in the `SL_3(ℤ) × SL_3(ℤ)`-orbit of `M'`, at least two lie
in the SAME `SL_3(ℤ) × SL_3(ℤ)`-orbit! -/
theorem rank1_repair_fiber_at_most_three (p : ℕ) [Fact p.Prime]
    {M' : MatTriple ℤ} (hM'sym : IsSymTriple M') (hM'dp : ¬ ((p : ℤ) ∣ sixteenDeltaPrimeInt M'))
    {Ms : Fin 4 → MatTriple ℤ}
    (hMs : ∀ t : Fin 4, IsInRank1ModP2Locus p (Ms t))
    (hfib : ∀ t : Fin 4, ∃ N : MatTriple ℤ,
      SL3IntOrbitEq (Ms t) N ∧ IsInGammaPDomain p N ∧ SL3IntOrbitEq (applyGammaPInt p N) M') :
    ∃ a b : Fin 4, a ≠ b ∧ SL3IntOrbitEq (Ms a) (Ms b) := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hpz0 : ∀ z : ℤ, (p : ℤ) ∣ z → f z = 0 := fun z hz =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hz
  choose N hNorb hNdom hLorb using hfib
  choose g1 g2 hg1det hg2det hM'eq using hLorb
  let L : Fin 4 → MatTriple ℤ := fun t => applyGammaPInt p (N t)
  have hNsym : ∀ t : Fin 4, IsSymTriple (N t) := fun t => by
    obtain ⟨a1, a2, _, _, heq⟩ := hNorb t
    exact heq ▸ isSymTriple_sl3Act a1 a2 (hMs t).1
  have hLsym : ∀ t : Fin 4, IsSymTriple (L t) := fun t => isSymTriple_applyGammaPInt p (hNsym t)
  -- Each t gives a nodal line v t = ((g2 t).map f)ᵀ⁻¹ *ᵥ e_2 for M' mod p
  let M'p := mapTriple f M'
  have hM'psym : IsSymTriple M'p := isSymTriple_mapTriple f hM'sym
  have hM'Z : IsInNodalCodim2 M'p := by
    have hL0Z := isInNodalCodim2_applyGammaPInt p (N 0)
    have hact0 : M'p = sl3Act ((g1 0).map f) ((g2 0).map f) (mapTriple f (L 0)) := by
      funext i; ext r c
      simp only [M'p, L, hM'eq 0, mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum, map_mul]
    rw [hact0]
    have hg20det : ((g2 0).map f).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hg2det 0, map_one]; exact one_ne_zero
    exact isInNodalCodim2_sl3Act hg20det hL0Z
  have hM'a4 : (p : ℤ) ^ 2 ∣ a4Int M' := by
    have h0sym : IsSymTriple (0 : MatTriple ℤ) := fun i => Matrix.transpose_zero
    have h := a4Int_on_nodalCodim2_mod_p_reasons p hM'sym h0sym hM'Z
    simpa only [Pi.zero_apply, smul_zero, add_zero] using h
  have hM'4a2 : fourA2Int M'p ≠ 0 := by
    rw [← map_fourA2Int]
    intro h0
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    exact not_dvd_fourA2Int_of_not_dvd_sixteenDeltaPrimeInt
      (dvd_trans (dvd_pow_self _ (by decide)) hM'a4) hM'dp hdvd
  let v : Fin 4 → Fin 3 → ZMod p := fun t => (((g2 t).map f).transpose)⁻¹ *ᵥ ![0, 0, 1]
  have hg2pdet : ∀ t : Fin 4, ((g2 t).map f).det = 1 := fun t => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hg2det t, map_one]
  have hg2tdet : ∀ t : Fin 4, ((g2 t).map f).transpose.det ≠ 0 := fun t => by
    rw [Matrix.det_transpose, hg2pdet t]; exact one_ne_zero
  have hvne : ∀ t : Fin 4, v t ≠ 0 := fun t h =>
    (one_ne_zero (α := ZMod p)) (by
      have := congrArg (((g2 t).map f).transpose *ᵥ ·) h
      rw [Matrix.mulVec_mulVec, mul_inv_of_det_ne_zero (hg2tdet t), Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      simpa using congrFun this 2)
  have hvcol : ∀ t : Fin 4, ∃ u : Fin 3 → ZMod p,
      ∀ i : Fin 3, ∃ c : ZMod p, M'p i *ᵥ v t = c • u := by
    intro t
    have hactt : M'p = sl3Act ((g1 t).map f) ((g2 t).map f) (mapTriple f (L t)) := by
      funext i; ext r c
      simp only [M'p, L, hM'eq t, mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum, map_mul]
    have hLt0 : mapTriple f (L t) 0 *ᵥ ![0, 0, 1] = 0 := by
      ext r; simp [L, mapTriple, applyGammaPInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hLt1 : mapTriple f (L t) 1 *ᵥ ![0, 0, 1] = 0 := by
      ext r; simp [L, mapTriple, applyGammaPInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨((g2 t).map f) *ᵥ (mapTriple f (L t) 2 *ᵥ ![0, 0, 1]), fun i => ⟨f (g1 t i 2), ?_⟩⟩
    rw [hactt]
    have hgv : ((g2 t).map f).transpose *ᵥ v t = ![0, 0, 1] := by
      simp [v, Matrix.mulVec_mulVec, mul_inv_of_det_ne_zero (hg2tdet t)]
    simp only [sl3Act, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec]
    have hm : ∀ r : Fin 3,
        (((g2 t).map f) * mapTriple f (L t) r * ((g2 t).map f).transpose) *ᵥ v t =
        ((g2 t).map f) *ᵥ (mapTriple f (L t) r *ᵥ ![0, 0, 1]) := fun r => by
      simp [← Matrix.mulVec_mulVec, hgv]
    rw [hm 0, hm 1, hm 2, hLt0, hLt1, Matrix.mulVec_zero, smul_zero, zero_add, smul_zero, zero_add]
    simp
  -- Pigeonhole via at_most_three_nodal_lines_of_fourA2Int_ne_zero!
  obtain ⟨a, b, hab, lam, hvab⟩ :=
    at_most_three_nodal_lines_of_fourA2Int_ne_zero hM'psym hM'4a2 hM'Z hvne hvcol
  refine ⟨a, b, hab, ?_⟩
  -- Compare L b = sl3Act q1 q2 (L a) where q1 = (g1 b).adjugate * g1 a, q2 = (g2 b).adjugate * g2 a
  let q1 : Matrix (Fin 3) (Fin 3) ℤ := (g1 b).adjugate * g1 a
  let q2 : Matrix (Fin 3) (Fin 3) ℤ := (g2 b).adjugate * g2 a
  have hq1det : q1.det = 1 := by
    simp [q1, Matrix.det_mul, Matrix.det_adjugate, hg1det a, hg1det b]
  have hq2det : q2.det = 1 := by
    simp [q2, Matrix.det_mul, Matrix.det_adjugate, hg2det a, hg2det b]
  have hLbeq : L b = sl3Act q1 q2 (L a) := by
    have h1 := congrArg (sl3Act (g1 b).adjugate (g2 b).adjugate) ((hM'eq b).symm.trans (hM'eq a))
    rw [sl3Act_mul_assoc, sl3Act_mul_assoc, Matrix.adjugate_mul, Matrix.adjugate_mul,
      hg1det b, hg2det b, one_smul, sl3Act_one] at h1
    exact h1
  -- Step 1: p ∣ q2 2 0 and p ∣ q2 2 1 from v a = lam • v b
  have hlamne : lam ≠ 0 := fun h => hvne a (by simp [hvab, h])
  have hq2t : ((q2.map f).transpose) *ᵥ ![0, 0, 1] = lam⁻¹ • ![0, 0, 1] := by
    have hgb_inv : ((g2 b).adjugate).map f = ((g2 b).map f)⁻¹ := by
      symm; apply Matrix.inv_eq_left_inv
      rw [← Matrix.map_mul, Matrix.adjugate_mul, hg2det b, one_smul]
      exact Matrix.map_one f (map_zero f) (map_one f)
    have hq2m : q2.map f = ((g2 b).map f)⁻¹ * (g2 a).map f := by
      simp [q2, Matrix.map_mul, hgb_inv]
    have h1 := congrArg (((g2 a).map f).transpose *ᵥ ·) hvab
    simp only [v, Matrix.mulVec_mulVec, mul_inv_of_det_ne_zero (hg2tdet a), Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    have htr : (q2.map f).transpose = ((g2 a).map f).transpose * (((g2 b).map f).transpose)⁻¹ := by
      rw [hq2m, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    have h2 := congrArg (lam⁻¹ • ·) h1.symm
    rw [smul_smul, inv_mul_cancel₀ hlamne, one_smul] at h2
    rw [htr]
    exact h2
  have hq2_20_p : (p : ℤ) ∣ q2 2 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hq2t 0
  have hq2_21_p : (p : ℤ) ∣ q2 2 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hq2t 1
  have hq2_22_ne : f (q2 2 2) ≠ 0 := by
    intro hz
    have hdz : (q2.map f).det = 0 := Matrix.det_eq_zero_of_row_eq_zero 2 (fun j => by
      fin_cases j
      · exact hpz0 _ hq2_20_p
      · exact hpz0 _ hq2_21_p
      · exact hz)
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hq2det, map_one] at hdz
    exact one_ne_zero hdz
  -- Step 2: ua := L a 2 2 2 is nonzero mod p (since fourA2Int (L a) = fourA2Int M' ≠ 0 mod p)
  have hua_ne : f (L a 2 2 2) ≠ 0 := by
    have hLa4a2 : fourA2Int (mapTriple f (L a)) ≠ 0 := by
      have hact : M'p = sl3Act ((g1 a).map f) ((g2 a).map f) (mapTriple f (L a)) := by
        funext i; ext r c
        simp only [M'p, L, hM'eq a, mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply,
          Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum,
          map_mul]
      have h1 := hM'4a2
      rw [hact, fourA2Int_sl3Act _ _ (isSymTriple_mapTriple f (hLsym a)),
        ← RingHom.mapMatrix_apply, ← RingHom.map_det, hg1det a, map_one,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det, hg2det a, map_one] at h1
      simpa using h1
    have h0 : ∀ r : Fin 3, mapTriple f (L a) 0 r 2 = 0 := fun r => by
      simp [L, mapTriple, applyGammaPInt]
    have h1 : ∀ r : Fin 3, mapTriple f (L a) 1 r 2 = 0 := fun r => by
      simp [L, mapTriple, applyGammaPInt]
    rw [fourA2Int_on_nodalCodim2_normalForm (isSymTriple_mapTriple f (hLsym a)) h0 h1] at hLa4a2
    intro hz; apply hLa4a2; simp [mapTriple, hz]
  -- Step 3: p^2 ∣ q1 0 2 and p^2 ∣ q1 1 2 from (L b i) 2 2 mod p^2!
  have hq1_i2_p2 : ∀ i : Fin 2, (p : ℤ) ^ 2 ∣ q1 ⟨i.1, by omega⟩ 2 := by
    intro i
    have hLbi_22 : (p : ℤ) ^ 2 ∣ L b ⟨i.1, by omega⟩ 2 2 := by
      have hi2 : (⟨i.1, by omega⟩ : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by dsimp; omega)
      simp [L, applyGammaPInt, hi2, sq]
    have hLa_r_22 : ∀ r : Fin 2, (p : ℤ) ^ 2 ∣ (q2 * L a ⟨r.1, by omega⟩ * q2.transpose) 2 2 := by
      intro r
      have hr2 : (⟨r.1, by omega⟩ : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      have hterm : ∀ s t : Fin 3, (p : ℤ) ^ 2 ∣
          q2 2 s * L a ⟨r.1, by omega⟩ s t * q2 2 t := by
        intro s t; fin_cases s <;> fin_cases t
        · rw [sq, mul_right_comm]; exact dvd_mul_of_dvd_left (mul_dvd_mul hq2_20_p hq2_20_p) _
        · rw [sq, mul_right_comm]; exact dvd_mul_of_dvd_left (mul_dvd_mul hq2_20_p hq2_21_p) _
        · rw [sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul hq2_20_p (by
            simp [L, applyGammaPInt, hr2])) _
        · rw [sq, mul_right_comm]; exact dvd_mul_of_dvd_left (mul_dvd_mul hq2_21_p hq2_20_p) _
        · rw [sq, mul_right_comm]; exact dvd_mul_of_dvd_left (mul_dvd_mul hq2_21_p hq2_21_p) _
        · rw [sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul hq2_21_p (by
            simp [L, applyGammaPInt, hr2])) _
        · rw [sq, mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul (by
            simp [L, applyGammaPInt, hr2]) hq2_20_p) _
        · rw [sq, mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul (by
            simp [L, applyGammaPInt, hr2]) hq2_21_p) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by
            simp [L, applyGammaPInt, hr2, sq]) _) _
      have hexpand : ∀ x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℤ,
          (x0 + x1 + x2) * y0 + (z0 + z1 + z2) * y1 +
            ((q2 2 0 * L a ⟨r.1, by omega⟩ 0 2 + q2 2 1 * L a ⟨r.1, by omega⟩ 1 2 +
              q2 2 2 * L a ⟨r.1, by omega⟩ 2 2) * y2) =
          x0 * y0 + x1 * y0 + x2 * y0 + z0 * y1 + z1 * y1 + z2 * y1 +
            q2 2 0 * L a ⟨r.1, by omega⟩ 0 2 * y2 + q2 2 1 * L a ⟨r.1, by omega⟩ 1 2 * y2 +
            q2 2 2 * L a ⟨r.1, by omega⟩ 2 2 * y2 := by intros; ring
      rw [hexpand]
      exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
        (hterm 0 0) (hterm 1 0)) (hterm 2 0)) (hterm 0 1)) (hterm 1 1)) (hterm 2 1))
        (hterm 0 2)) (hterm 1 2)) (hterm 2 2)
    have hprod_dvd : (p : ℤ) ^ 2 ∣
        q1 ⟨i.1, by omega⟩ 2 * (q2 * L a 2 * q2.transpose) 2 2 := by
      have h22 := congrFun (congrFun (congrArg (fun X => X ⟨i.1, by omega⟩) hLbeq) 2) 2
      simp only [sl3Act, Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_three,
        smul_eq_mul] at h22
      have hLa0 : (p : ℤ) ^ 2 ∣ (q2 * L a 0 * q2.transpose) 2 2 := hLa_r_22 0
      have hLa1 : (p : ℤ) ^ 2 ∣ (q2 * L a 1 * q2.transpose) 2 2 := hLa_r_22 1
      have hdiff := dvd_sub (dvd_sub hLbi_22
        (dvd_mul_of_dvd_right hLa0 (q1 ⟨i.1, by omega⟩ 0)))
        (dvd_mul_of_dvd_right hLa1 (q1 ⟨i.1, by omega⟩ 1))
      have heq : L b ⟨i.1, by omega⟩ 2 2 -
          q1 ⟨i.1, by omega⟩ 0 * (q2 * L a 0 * q2.transpose) 2 2 -
          q1 ⟨i.1, by omega⟩ 1 * (q2 * L a 1 * q2.transpose) 2 2 =
          q1 ⟨i.1, by omega⟩ 2 * (q2 * L a 2 * q2.transpose) 2 2 := by linear_combination h22
      rwa [heq] at hdiff
    have hcop : IsCoprime ((p : ℤ) ^ 2) ((q2 * L a 2 * q2.transpose) 2 2) := by
      have hnotp : ¬ ((p : ℤ) ∣ (q2 * L a 2 * q2.transpose) 2 2) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        change f ((q2 * L a 2 * q2.transpose) 2 2) ≠ 0
        have hval : f ((q2 * L a 2 * q2.transpose) 2 2) = f (q2 2 2) ^ 2 * f (L a 2 2 2) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, map_add,
            map_mul, hpz0 _ hq2_20_p, hpz0 _ hq2_21_p]
          ring
        rw [hval]; exact mul_ne_zero (pow_ne_zero 2 hq2_22_ne) hua_ne
      exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)).coprime_iff_not_dvd.mpr
        hnotp).pow_left
    exact hcop.dvd_of_dvd_mul_right hprod_dvd
  -- Step 4: conjugate (q1, q2) back by γ_p^{-1} over ℤ!
  have hq1_02_p2 : (p : ℤ) ^ 2 ∣ q1 0 2 := hq1_i2_p2 0
  have hq1_12_p2 : (p : ℤ) ^ 2 ∣ q1 1 2 := hq1_i2_p2 1
  let k1 : Matrix (Fin 3) (Fin 3) ℤ :=
    ![![q1 0 0, q1 0 1, q1 0 2 / ((p : ℤ) ^ 2)],
      ![q1 1 0, q1 1 1, q1 1 2 / ((p : ℤ) ^ 2)],
      ![(p : ℤ) ^ 2 * q1 2 0, (p : ℤ) ^ 2 * q1 2 1, q1 2 2]]
  let k2 : Matrix (Fin 3) (Fin 3) ℤ :=
    ![![q2 0 0, q2 0 1, (p : ℤ) * q2 0 2],
      ![q2 1 0, q2 1 1, (p : ℤ) * q2 1 2],
      ![q2 2 0 / (p : ℤ), q2 2 1 / (p : ℤ), q2 2 2]]
  let q : ℤ →+* ℚ := Int.castRingHom ℚ
  have hdiv : ∀ (z d : ℤ), d ∣ z → ((z / d : ℤ) : ℚ) = (z : ℚ) / (d : ℚ) := by
    rintro z d ⟨c, rfl⟩
    by_cases hd : d = 0
    · subst hd; simp
    · rw [Int.mul_ediv_cancel_left c hd]; push_cast; field_simp [Int.cast_ne_zero.mpr hd]
  have hk1rat : k1.map q = (gamma1Rat p)⁻¹ * q1.map q * gamma1Rat p := by
    have hinv1 : (gamma1Rat p)⁻¹ = Matrix.diagonal ![1, 1, (p : ℚ) ^ 2] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gamma1Rat, Matrix.mul_apply, Fin.sum_univ_three, hpq]
    rw [hinv1]; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three, q, Int.coe_castRingHom]
    revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [k1, gamma1Rat, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
      first
      | done
      | (push_cast; ring1)
      | (rw [hdiv _ _ hq1_02_p2]; push_cast; field_simp [hpq])
      | (rw [hdiv _ _ hq1_12_p2]; push_cast; field_simp [hpq])
      | field_simp [hpq]
  have hk2rat : k2.map q = (gamma2Rat p)⁻¹ * q2.map q * gamma2Rat p := by
    have hinv2 : (gamma2Rat p)⁻¹ = Matrix.diagonal ![1, 1, (p : ℚ)⁻¹] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gamma2Rat, Matrix.mul_apply, Fin.sum_univ_three, hpq]
    rw [hinv2]; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three, q, Int.coe_castRingHom]
    revert i j; simp only [forall_fin3]; repeat' apply And.intro
    all_goals
      simp only [k2, gamma2Rat, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
      first
      | done
      | (push_cast; ring1)
      | (rw [hdiv _ _ hq2_20_p]; push_cast; field_simp [hpq])
      | (rw [hdiv _ _ hq2_21_p]; push_cast; field_simp [hpq])
      | field_simp [hpq]
  have hgam1det : (gamma1Rat p).det ≠ 0 := by
    simp [gamma1Rat, Matrix.det_diagonal, Fin.prod_univ_three, hpq]
  have hgam2det : (gamma2Rat p).det ≠ 0 := by
    simp [gamma2Rat, Matrix.det_diagonal, Fin.prod_univ_three, hpq]
  have hNab : SL3IntOrbitEq (N a) (N b) := by
    refine ⟨k1, k2, ?_, ?_, ?_⟩
    · apply Int.cast_injective (α := ℚ)
      have h := congrArg Matrix.det hk1rat
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, hq1det, map_one] at h
      simpa [q, Int.coe_castRingHom, hgam1det] using h
    · apply Int.cast_injective (α := ℚ)
      have h := congrArg Matrix.det hk2rat
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, hq2det, map_one] at h
      simpa [q, Int.coe_castRingHom, hgam2det] using h
    · funext i; ext r c
      apply Int.cast_injective (α := ℚ)
      have hsl_map : ∀ (A B : Matrix (Fin 3) (Fin 3) ℤ) (X : MatTriple ℤ),
          mapTriple q (sl3Act A B X) = sl3Act (A.map q) (B.map q) (mapTriple q X) := by
        intro A B X; funext k; ext x y
        simp only [mapTriple, sl3Act, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum, map_mul]
      have hinvL : ∀ t : Fin 4, mapTriple q (N t) =
          sl3Act (gamma1Rat p)⁻¹ (gamma2Rat p)⁻¹ (mapTriple q (L t)) := fun t => by
        rw [show L t = applyGammaPInt p (N t) from rfl,
          mapTriple_applyGammaPInt_eq_sl3Act_gammaRat p hp0 (hNdom t), sl3Act_mul_assoc,
          inv_mul_of_det_ne_zero hgam1det, inv_mul_of_det_ne_zero hgam2det, sl3Act_one]
      have hNb_rat : mapTriple q (N b) = mapTriple q (sl3Act k1 k2 (N a)) := by
        rw [hsl_map, hinvL b, hLbeq, hsl_map, sl3Act_mul_assoc,
          show L a = applyGammaPInt p (N a) from rfl,
          mapTriple_applyGammaPInt_eq_sl3Act_gammaRat p hp0 (hNdom a), sl3Act_mul_assoc,
          hk1rat, hk2rat]
      simpa [mapTriple, q] using congrFun (congrFun (congrFun hNb_rat i) r) c
  exact sl3IntOrbitEq_trans (hNorb a) (sl3IntOrbitEq_trans hNab (sl3IntOrbitEq_symm (hNorb b)))

/-! ### Section 6: End-to-End Non-Vacuity Bridge to the Bhargava-Ho Line 2180 Counterexamples -/

private def e200Triple : MatTriple ℤ :=
  ![0, 0, ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

private lemma isSymTriple_e200Triple : IsSymTriple e200Triple := by
  intro i; ext r c; revert i r c; simp only [forall_fin3]; repeat' apply And.intro
  all_goals rfl

private lemma not_dvd_sixteen_mul_one_sub_four_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ((p : ℤ) ∣ 16 * (1 - 4 * (p : ℤ) ^ 2)) := by
  intro hdvd
  have h64 : (p : ℤ) ∣ 64 * (p : ℤ) ^ 2 := ⟨64 * (p : ℤ), by ring⟩
  have h16 : (p : ℤ) ∣ 16 := by
    have hsum := dvd_add hdvd h64
    simpa [show 16 * (1 - 4 * (p : ℤ) ^ 2) + 64 * (p : ℤ) ^ 2 = 16 by ring] using hsum
  have h16nat : p ∣ 16 := Int.natCast_dvd_natCast.mp h16
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by simpa using h16nat)
  have hle := Nat.le_of_dvd (by decide) h2
  have hge := hp.two_le
  omega

/-- Every odd-prime Kostant counterexample `kostantTriple (p^2)` from
`bhargava_ho_line2180_kostant_disproof` lies in the rank-1 mod-`p^2` locus
`IsInRank1ModP2Locus p`. -/
theorem kostantTriple_mem_rank1ModP2Locus (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsInRank1ModP2Locus p (kostantTriple ((p : ℤ) ^ 2)) := by
  have hp_prime : p.Prime := Fact.out
  have hK := bhargava_ho_line2180_kostant_disproof p hp_prime
  have hsym : IsSymTriple (kostantTriple ((p : ℤ) ^ 2)) := hK.1
  have ha4 : a4Int (kostantTriple ((p : ℤ) ^ 2)) = (p : ℤ) ^ 2 :=
    Int.cast_injective ((invA4_eq_a4Int hsym).symm.trans hK.2.2.1)
  have hshift :
      (fun i => kostantTriple ((p : ℤ) ^ 2) i + (p : ℤ) • e200Triple i) =
        kostantTriple ((p : ℤ) ^ 2 + (p : ℤ)) := by
    funext i; ext r c
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    revert i r c; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp [kostantTriple, e200Triple]
  have hsymp : IsSymTriple (kostantTriple ((p : ℤ) ^ 2 + (p : ℤ))) := hshift ▸ fun i => by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, hsym i, isSymTriple_e200Triple i]
  have ha4p : a4Int (kostantTriple ((p : ℤ) ^ 2 + (p : ℤ))) = (p : ℤ) ^ 2 + (p : ℤ) :=
    Int.cast_injective ((invA4_eq_a4Int hsymp).symm.trans hK.2.2.2.2.1)
  have hdp : sixteenDeltaPrimeInt (kostantTriple ((p : ℤ) ^ 2)) = 16 * (1 - 4 * (p : ℤ) ^ 2) := by
    apply Int.cast_injective (α := ℚ)
    rw [sixteenDeltaPrimeInt_eq_sixteen_invDeltaPrime hsym, hK.2.2.2.2.2.2.2.1]
    push_cast; ring
  refine ⟨hsym, by rw [ha4], ⟨e200Triple, isSymTriple_e200Triple, ?_⟩, ?_⟩
  · rw [hshift, ha4p]; exact hK.2.2.2.2.2.1
  · rw [hdp]; exact not_dvd_sixteen_mul_one_sub_four_sq hp_prime hp2

/-- Every odd-prime globally soluble counterexample `irrTriple p 0` from
`bhargava_ho_line2180_universal_disproof` lies in the rank-1 mod-`p^2` locus
`IsInRank1ModP2Locus p`. -/
theorem irrTriple_mem_rank1ModP2Locus (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsInRank1ModP2Locus p (irrTriple (p : ℤ) 0) := by
  have hp_prime : p.Prime := Fact.out
  have hI := bhargava_ho_line2180_universal_disproof p hp_prime
  have hsym : IsSymTriple (irrTriple (p : ℤ) 0) := hI.1
  have ha4 : a4Int (irrTriple (p : ℤ) 0) = (p : ℤ) ^ 2 :=
    Int.cast_injective ((invA4_eq_a4Int hsym).symm.trans hI.2.2.1)
  have hshift :
      (fun i => irrTriple (p : ℤ) 0 i + (p : ℤ) • e200Triple i) = irrTriple (p : ℤ) (p : ℤ) := by
    funext i; ext r c
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    revert i r c; simp only [forall_fin3]; repeat' apply And.intro
    all_goals simp [irrTriple, e200Triple]
  have hsymp : IsSymTriple (irrTriple (p : ℤ) (p : ℤ)) := hshift ▸ fun i => by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, hsym i, isSymTriple_e200Triple i]
  have ha4p : a4Int (irrTriple (p : ℤ) (p : ℤ)) = (p : ℤ) ^ 2 + (p : ℤ) :=
    Int.cast_injective ((invA4_eq_a4Int hsymp).symm.trans hI.2.2.2.2.1)
  have hdp : sixteenDeltaPrimeInt (irrTriple (p : ℤ) 0) = 16 * (1 - 4 * (p : ℤ) ^ 2) := by
    apply Int.cast_injective (α := ℚ)
    rw [sixteenDeltaPrimeInt_eq_sixteen_invDeltaPrime hsym, hI.2.2.2.2.2.2.2.1]
    push_cast; ring
  refine ⟨hsym, by rw [ha4], ⟨e200Triple, isSymTriple_e200Triple, ?_⟩, ?_⟩
  · rw [hshift, ha4p]; exact hI.2.2.2.2.2.1
  · rw [hdp]; exact not_dvd_sixteen_mul_one_sub_four_sq hp_prime hp2

/-- Explicit `p = 7` non-vacuity bridge: the certified `ℚ`-irreducible counterexample
`irrTriple 7 0` lies in `IsInRank1ModP2Locus 7`. -/
theorem irrTriple_7_0_mem_rank1ModP2Locus : IsInRank1ModP2Locus 7 (irrTriple 7 0) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa using irrTriple_mem_rank1ModP2Locus 7 (by decide)

/-- **End-to-End Non-Vacuity Corollary**: our globally `ℚ`-irreducible `p = 7` counterexample
`irrTriple 7 0` to Bhargava-Ho Proposition 8.5 (line 2180) is constructively repaired by
`constructive_rank1_repair 7` into `Z_7 ∩ {7 ∤ 16 Δ'}` with identical invariants
`(invA2, invA4, invDeltaPrime, invDelta) = (-1, 49, -195, -7491120)`, the same elliptic curve
`E_{7, 0}`, and `∀ P : curveE70Q.Point, 3 • P ≠ pointQ7`. -/
theorem irrTriple_7_0_constructive_repair :
    ∃ N : MatTriple ℤ,
      SL3IntOrbitEq (irrTriple 7 0) N ∧ IsInGammaPDomain 7 N ∧
      let M' := applyGammaPInt 7 N
      IsSymTriple M' ∧
      GPrimeRatOrbitEq (irrTriple 7 0) M' ∧
      IsInNodalCodim2 (mapTriple (Int.castRingHom (ZMod 7)) M') ∧
      ¬ ((7 : ℤ) ∣ sixteenDeltaPrimeInt M') ∧
      (∀ W : MatTriple ℤ, IsSymTriple W →
        ((7 : ℤ) ^ 2) ∣ a4Int (fun i => M' i + (7 : ℤ) • W i)) ∧
      invA2 M' = invA2 (irrTriple 7 0) ∧ invA4 M' = invA4 (irrTriple 7 0) ∧
      invDeltaPrime M' = invDeltaPrime (irrTriple 7 0) ∧ invDelta M' = invDelta (irrTriple 7 0) ∧
      (associatedCurve M').toAffine = curveE70Q ∧
      (∀ P : curveE70Q.Point, 3 • P ≠ pointQ7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨N, hNorb, hNdom, hsym, hG, hZ, hdp, hmod, ha2, ha4, hdpEq, hdEq⟩ :=
    constructive_rank1_repair 7 (by decide) irrTriple_7_0_mem_rank1ModP2Locus
  have hw := bhargava_ho_p7_irreducible_witness
  refine ⟨N, hNorb, hNdom, hsym, hG, hZ, hdp, hmod, ha2, ha4, hdpEq, hdEq, ?_, hw.2.2.2.2.2.2.2.2.2⟩
  have hcurve : associatedCurve (applyGammaPInt 7 N) = associatedCurve (irrTriple 7 0) := by
    simp only [associatedCurve, ha2, ha4]
  rw [hcurve]
  exact hw.2.1

end Papers.bhargava_ho_line2180_disproof

end
