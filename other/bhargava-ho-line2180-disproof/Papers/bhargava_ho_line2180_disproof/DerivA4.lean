module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.bhargava_ho_line2180_disproof.AdjugateInvariants

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Directional Derivative `derivA4`, Mod-`p^2` Taylor Expansion, Jacobi Trace, and `SL_3` Helpers

This submodule defines the polynomial directional derivative `derivA4 M W` and denominator-cleared
`sixteenDeltaPrimeInt M`, proves the mod-`p^2` Taylor expansion, `GL_3 × GL_3` equivariance,
Jacobi trace identity, 1-dimensional kernel characterization when `det A = 0 ∧ adj A ≠ 0`,
`3 × 3` Cayley-Hamilton identities, and explicit `SL_3(k)` basis-completion matrices.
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

/-! ### Section 1: Directional Derivative `derivA4`, Mod-`p^2` Taylor Expansion, and Jacobi -/

/-- Directional derivative of `a4Int` at `M` in direction `W`, defined as the coefficient of `X`
in `a4Int (M + X • W)` over `Polynomial R`. -/
@[expose] noncomputable def derivA4 {R : Type*} [CommRing R] (M W : MatTriple R) : R :=
  (a4Int (fun i => (M i).map Polynomial.C +
    (Polynomial.X : Polynomial R) • (W i).map Polynomial.C)).coeff 1

/-- Denominator-cleared integer `16 Δ'(M) = (4 a_2(M))^2 - 64 a_4(M)` over any commutative
ring `R`. -/
@[expose] def sixteenDeltaPrimeInt {R : Type*} [CommRing R] (M : MatTriple R) : R :=
  (fourA2Int M) ^ 2 - 64 * a4Int M

/-- Ring-homomorphism naturality of `sixteenDeltaPrimeInt`. -/
theorem map_sixteenDeltaPrimeInt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : MatTriple R) : f (sixteenDeltaPrimeInt M) = sixteenDeltaPrimeInt (mapTriple f M) := by
  simp only [sixteenDeltaPrimeInt, map_sub, map_pow, map_mul, map_ofNat, map_fourA2Int,
    map_a4Int]

/-- Exact relation `((sixteenDeltaPrimeInt M : ℤ) : ℚ) = 16 * invDeltaPrime M` on symmetric
integral triples. -/
theorem sixteenDeltaPrimeInt_eq_sixteen_invDeltaPrime {M : MatTriple ℤ} (hM : IsSymTriple M) :
    ((sixteenDeltaPrimeInt M : ℤ) : ℚ) = 16 * invDeltaPrime M := by
  have h2 := fourA2Int_eq_four_invA2 hM
  have h4 := invA4_eq_a4Int hM
  simp only [sixteenDeltaPrimeInt, invDeltaPrime]
  push_cast
  rw [h2, ← h4]
  ring

/-- Ring-homomorphism naturality of `derivA4`. -/
theorem map_derivA4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M W : MatTriple R) :
    f (derivA4 M W) = derivA4 (mapTriple f M) (mapTriple f W) := by
  simp only [derivA4]
  rw [← Polynomial.coeff_map]
  change ((Polynomial.mapRingHom f) _).coeff 1 = _
  rw [map_a4Int (Polynomial.mapRingHom f)]
  have heq : mapTriple (Polynomial.mapRingHom f)
      (fun i => (M i).map Polynomial.C + (Polynomial.X : Polynomial R) • (W i).map Polynomial.C) =
      fun i => (mapTriple f M i).map Polynomial.C +
        (Polynomial.X : Polynomial S) • (mapTriple f W i).map Polynomial.C := by
    funext i; ext r c
    simp [mapTriple, Polynomial.map_C, Polynomial.map_X]
  rw [heq]

/-- Exact Taylor expansion of `a4Int (M + p • W)` up to `O(p^2)` over any commutative ring `R`. -/
theorem a4Int_add_smul_eq {R : Type*} [CommRing R] (M W : MatTriple R) (p : R) :
    ∃ q : R, a4Int (fun i => M i + p • W i) = a4Int M + p * derivA4 M W + p ^ 2 * q := by
  let P : Polynomial R :=
    a4Int (fun i => (M i).map Polynomial.C +
      (Polynomial.X : Polynomial R) • (W i).map Polynomial.C)
  have h0 : P.coeff 0 = a4Int M := by
    have hev := map_a4Int (Polynomial.evalRingHom (0 : R))
      (fun i => (M i).map Polynomial.C + (Polynomial.X : Polynomial R) • (W i).map Polynomial.C)
    have hcoeff0 : Polynomial.evalRingHom (0 : R) P = P.coeff 0 :=
      (Polynomial.coeff_zero_eq_eval_zero P).symm
    rw [hcoeff0] at hev
    rw [hev]
    congr 1
    funext i
    ext r c
    simp [mapTriple]
  have hp : P.eval p = a4Int (fun i => M i + p • W i) := by
    have hev := map_a4Int (Polynomial.evalRingHom p)
      (fun i => (M i).map Polynomial.C + (Polynomial.X : Polynomial R) • (W i).map Polynomial.C)
    change P.eval p = _ at hev
    rw [hev]
    congr 1
    funext i
    ext r c
    simp only [mapTriple, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  let Q : Polynomial R := P - Polynomial.C (P.coeff 0) - Polynomial.C (P.coeff 1) * Polynomial.X
  have hQ0 : Q.coeff 0 = 0 := by simp [Q, Polynomial.coeff_X]
  have hQ1 : Q.coeff 1 = 0 := by simp [Q]
  obtain ⟨Q1, hQ1eq⟩ : Polynomial.X ∣ Q := Polynomial.X_dvd_iff.mpr hQ0
  have hQ10 : Q1.coeff 0 = 0 := by
    have := congrArg (fun f => f.coeff 1) hQ1eq
    simp only [hQ1, Polynomial.coeff_X_mul] at this
    exact this.symm
  obtain ⟨Q2, hQ2eq⟩ : Polynomial.X ∣ Q1 := Polynomial.X_dvd_iff.mpr hQ10
  refine ⟨Q2.eval p, ?_⟩
  have hPQ : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.X ^ 2 * Q2 := by
    have : Q = Polynomial.X ^ 2 * Q2 := by rw [hQ1eq, hQ2eq]; ring
    linear_combination this
  have hres := congrArg (Polynomial.eval p) hPQ
  simp only [hp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, h0] at hres
  change a4Int (fun i => M i + p • W i) = a4Int M + derivA4 M W * p + p ^ 2 * Q2.eval p at hres
  linear_combination hres

/-- Exact mod-`p^2` Taylor congruence `a4Int (M + p • W) ≡ a4Int M + p * derivA4 M W [ZMOD p^2]`. -/
theorem a4Int_add_smul_mod_sq (M W : MatTriple ℤ) (p : ℤ) :
    a4Int (fun i => M i + p • W i) ≡ a4Int M + p * derivA4 M W [ZMOD p ^ 2] := by
  obtain ⟨q, hq⟩ := a4Int_add_smul_eq M W p
  rw [Int.modEq_iff_dvd]
  refine ⟨-q, ?_⟩
  linarith

/-- Exact `GL_3 × GL_3` equivariance of `derivA4`. -/
theorem derivA4_sl3Act {R : Type*} [CommRing R] (g1 g2 : Matrix (Fin 3) (Fin 3) R)
    {M W : MatTriple R} (hM : IsSymTriple M) (hW : IsSymTriple W) :
    derivA4 (sl3Act g1 g2 M) (sl3Act g1 g2 W) = g1.det ^ 4 * g2.det ^ 8 * derivA4 M W := by
  let MX : MatTriple (Polynomial R) :=
    fun i => (M i).map Polynomial.C + (Polynomial.X : Polynomial R) • (W i).map Polynomial.C
  have hMX : IsSymTriple MX := fun i => by
    ext r c
    simp only [MX, Matrix.transpose_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [show M i c r = M i r c from congrFun (congrFun (hM i) r) c,
      show W i c r = W i r c from congrFun (congrFun (hW i) r) c]
  have hsl : sl3Act (g1.map Polynomial.C) (g2.map Polynomial.C) MX =
      fun i => ((sl3Act g1 g2 M) i).map Polynomial.C +
        (Polynomial.X : Polynomial R) • ((sl3Act g1 g2 W) i).map Polynomial.C := by
    funext i
    ext r c
    simp only [MX, sl3Act, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, Matrix.add_apply, smul_eq_mul,
      Fin.sum_univ_three, map_add, map_mul]
    ring_nf
  have hact := a4Int_sl3Act (g1.map Polynomial.C) (g2.map Polynomial.C) hMX
  rw [hsl, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.map_det] at hact
  have hmul : (Polynomial.C g1.det) ^ 4 * (Polynomial.C g2.det) ^ 8 =
      Polynomial.C (g1.det ^ 4 * g2.det ^ 8) := by simp
  rw [hmul] at hact
  unfold derivA4
  rw [hact, Polynomial.coeff_C_mul]

private lemma prod_coeff_zero {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) : (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih]

private lemma mul_coeff_one {R : Type*} [CommRing R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h1, Finset.sum_pair (by decide)]

private lemma prod_coeff_one {R ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial R) :
    (∏ i ∈ s, f i).coeff 1 =
      ∑ j ∈ s, (f j).coeff 1 * ∏ i ∈ s.erase j, (f i).coeff 0 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_coeff_one, ih, prod_coeff_zero, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma det_poly_coeff_one {R : Type*} [CommRing R] {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) R) :
    ((A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C +
        (Polynomial.X : Polynomial R) ^ 2 • C.map Polynomial.C).det).coeff 1 =
      (A.adjugate * B).trace := by
  let P : Matrix (Fin n) (Fin n) (Polynomial R) :=
    A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C +
      (Polynomial.X : Polynomial R) ^ 2 • C.map Polynomial.C
  have hP0 : ∀ i j, (P i j).coeff 0 = A i j := fun i j => by
    simp [P, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hP1 : ∀ i j, (P i j).coeff 1 = B i j := fun i j => by
    simp [P, Polynomial.coeff_X_pow]
  change (Polynomial.lcoeff R 1) P.det = _
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Polynomial.lcoeff R 1) (Equiv.Perm.sign σ • ∏ i : Fin n, P (σ i) i) =
        ∑ j : Fin n, Equiv.Perm.sign σ •
          (B (σ j) j * ∏ i ∈ Finset.univ.erase j, A (σ i) i) := by
    intro σ
    rw [Units.smul_def, map_zsmul]
    change (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin n, P (σ i) i).coeff 1 = _
    rw [prod_coeff_one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [hP1, hP0, Units.smul_def]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        (B (σ j) j * ∏ i ∈ Finset.univ.erase j, A (σ i) i) =
      (A.updateCol j (fun i => B i j)).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    exact (Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)).symm
  rw [hcol, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

private def dMulLinQuad {R : Type*} [CommRing R] (u v du dv : Fin 3 → R) : Fin 6 → R :=
  mulLinQuad u dv + mulLinQuad du v

private def dAdj6x6 {R : Type*} [CommRing R] (M W : MatTriple R) : Matrix (Fin 6) (Fin 6) R :=
  let S (r c : Fin 3) : Fin 3 → R := fun k => M k r c
  let T (r c : Fin 3) : Fin 3 → R := fun k => W k r c
  ![dMulLinQuad (S 1 1) (S 2 2) (T 1 1) (T 2 2) - dMulLinQuad (S 1 2) (S 1 2) (T 1 2) (T 1 2),
    dMulLinQuad (S 0 0) (S 2 2) (T 0 0) (T 2 2) - dMulLinQuad (S 0 2) (S 0 2) (T 0 2) (T 0 2),
    dMulLinQuad (S 0 0) (S 1 1) (T 0 0) (T 1 1) - dMulLinQuad (S 0 1) (S 0 1) (T 0 1) (T 0 1),
    dMulLinQuad (S 0 2) (S 1 2) (T 0 2) (T 1 2) - dMulLinQuad (S 0 1) (S 2 2) (T 0 1) (T 2 2),
    dMulLinQuad (S 0 1) (S 1 2) (T 0 1) (T 1 2) - dMulLinQuad (S 1 1) (S 0 2) (T 1 1) (T 0 2),
    dMulLinQuad (S 0 1) (S 0 2) (T 0 1) (T 0 2) - dMulLinQuad (S 0 0) (S 1 2) (T 0 0) (T 1 2)]

private lemma adj6x6_poly_split {R : Type*} [CommRing R] (M W : MatTriple R) :
    adj6x6 (fun i => (M i).map Polynomial.C +
        (Polynomial.X : Polynomial R) • (W i).map Polynomial.C) =
      (adj6x6 M).map Polynomial.C + (Polynomial.X : Polynomial R) • (dAdj6x6 M W).map Polynomial.C +
        (Polynomial.X : Polynomial R) ^ 2 • (adj6x6 W).map Polynomial.C := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  revert i j
  simp only [forall_fin6]
  repeat' apply And.intro
  all_goals
    simp only [adj6x6, dAdj6x6, dMulLinQuad, mulLinQuad, Pi.sub_apply, Pi.add_apply,
      Matrix.cons_val, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sub, map_add, map_mul]
    ring_nf

private lemma derivA4_eq_neg_trace {R : Type*} [CommRing R] (M W : MatTriple R) :
    derivA4 M W = -((adj6x6 M).adjugate * dAdj6x6 M W).trace := by
  simp only [derivA4, a4Int, Polynomial.coeff_neg, adj6x6_poly_split, det_poly_coeff_one]

/-- Additivity of `derivA4 M W` in the perturbation `W`. -/
theorem derivA4_add_right {R : Type*} [CommRing R] (M W1 W2 : MatTriple R) :
    derivA4 M (fun i => W1 i + W2 i) = derivA4 M W1 + derivA4 M W2 := by
  rw [derivA4_eq_neg_trace, derivA4_eq_neg_trace, derivA4_eq_neg_trace]
  have hd : dAdj6x6 M (fun i => W1 i + W2 i) = dAdj6x6 M W1 + dAdj6x6 M W2 := by
    ext i j
    rw [Matrix.add_apply]
    revert i j; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      simp only [dAdj6x6, dMulLinQuad, mulLinQuad, Pi.sub_apply, Pi.add_apply,
        Matrix.cons_val, Matrix.add_apply]
      ring
  rw [hd, Matrix.mul_add, Matrix.trace_add, neg_add]

/-- Scalar homogeneity of `derivA4 M W` in the perturbation `W`. -/
theorem derivA4_smul_right {R : Type*} [CommRing R] (M W : MatTriple R) (c : R) :
    derivA4 M (fun i => c • W i) = c * derivA4 M W := by
  rw [derivA4_eq_neg_trace, derivA4_eq_neg_trace]
  have hd : dAdj6x6 M (fun i => c • W i) = c • dAdj6x6 M W := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    revert i j; simp only [forall_fin6]; repeat' apply And.intro
    all_goals
      simp only [dAdj6x6, dMulLinQuad, mulLinQuad, Pi.sub_apply, Pi.add_apply,
        Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
      ring
  rw [hd, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_neg]

/-- Nonvanishing of `derivA4 M W` forces `(adj6x6 M).adjugate ≠ 0`. -/
theorem adjugate_ne_zero_of_derivA4_ne_zero {R : Type*} [CommRing R] {M W : MatTriple R}
    (h : derivA4 M W ≠ 0) : (adj6x6 M).adjugate ≠ 0 := by
  intro hadj
  rw [derivA4_eq_neg_trace, hadj, zero_mul, Matrix.trace_zero, neg_zero] at h
  exact h rfl

/-- Over any field `k`, a square matrix with `det A = 0` and `adjugate A ≠ 0` has 1-dimensional
kernel. -/
theorem finrank_ker_eq_one_of_det_zero_adjugate_ne_zero {k : Type*} [Field k] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) k} (hdet : A.det = 0) (hadj : A.adjugate ≠ 0) :
    Module.finrank k (LinearMap.ker A.mulVecLin) = 1 := by
  have hge1 : 1 ≤ Module.finrank k (LinearMap.ker A.mulVecLin) := by
    by_contra hlt
    have h0 : Module.finrank k (LinearMap.ker A.mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker A.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hbot
    have hbij : Function.Bijective A.mulVecLin := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective A.mulVecLin hbij
    let B : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix' e.symm.toLinearMap
    have hAB : A * B = 1 := by
      ext i j
      have h := congrFun (e.apply_symm_apply (Pi.single j (1 : k))) i
      have hmul : (A * B) i j = (A *ᵥ (B *ᵥ Pi.single j 1)) i := by
        rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hB : B *ᵥ Pi.single j (1 : k) = e.symm (Pi.single j 1) := by
        simpa [B] using LinearMap.toMatrix'_mulVec e.symm.toLinearMap (Pi.single j 1)
      rw [hmul, hB]
      change (e (e.symm (Pi.single j 1))) i = (1 : Matrix (Fin n) (Fin n) k) i j
      rw [h, Matrix.one_apply, Pi.single_apply, eq_comm]
    have h1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
    rw [hdet, zero_mul] at h1
    exact zero_ne_one h1
  have hle1 : Module.finrank k (LinearMap.ker A.mulVecLin) ≤ 1 := by
    have hex : ∃ i j : Fin n, A.adjugate i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hadj (Matrix.ext fun i j => hall i j)
    obtain ⟨i, j, hij⟩ := hex
    let B : Matrix (Fin n) (Fin n) k := A.updateRow j (Pi.single i 1)
    have hBdet : B.det ≠ 0 := by
      rwa [← Matrix.adjugate_apply]
    let f : LinearMap.ker A.mulVecLin →ₗ[k] k :=
      { toFun := fun v => v.1 i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hvi : v.1 i = 0 := hv
      have hBv : B *ᵥ v.1 = 0 := by
        ext r
        by_cases hr : r = j
        · subst hr
          simp [B, Matrix.mulVec, Matrix.updateRow_self, hvi]
        · have hv0 : (A *ᵥ v.1) r = 0 := congrFun v.2 r
          simpa [B, Matrix.mulVec, dotProduct, Matrix.updateRow_ne hr] using hv0
      have hzero : v.1 = 0 := by
        have hmul := congrArg (B.adjugate *ᵥ ·) hBv
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hmul
        exact (smul_eq_zero.mp hmul).resolve_left hBdet
      exact Subtype.ext hzero
    calc Module.finrank k (LinearMap.ker A.mulVecLin)
        ≤ Module.finrank k k := LinearMap.finrank_le_finrank_of_injective hfinj
      _ = 1 := Module.finrank_self k
  omega


theorem adjugate_adjugate_fin3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.adjugate.adjugate = A.det • A := by
  ext i j
  simp only [Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  revert i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals simp only [Matrix.cons_val]; ring

theorem adjugate_mul_distrib_fin3 {R : Type*} [CommRing R]
    (A B : Matrix (Fin 3) (Fin 3) R) : (A * B).adjugate = B.adjugate * A.adjugate := by
  ext i j
  simp only [Matrix.adjugate_fin_three, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
  revert i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals simp only [Matrix.cons_val]; ring

theorem adjugate_fin3_eq_poly {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.adjugate = A * A - A.trace • A + A.adjugate.trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  simp only [Matrix.adjugate_fin_three, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag, Matrix.of_apply,
    Matrix.cons_val, Fin.sum_univ_three, smul_eq_mul]
  revert i j; simp only [forall_fin3]; repeat' apply And.intro
  all_goals simp; ring

theorem cayley_hamilton_fin3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    A * A * A = A.trace • (A * A) - A.adjugate.trace • A +
      A.det • (1 : Matrix (Fin 3) (Fin 3) R) := by
  have h1 := Matrix.mul_adjugate A
  rw [adjugate_fin3_eq_poly A, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, ← Matrix.mul_assoc] at h1
  have h2 := congrArg (fun X => X + A.trace • (A * A) - A.adjugate.trace • A) h1
  ext i j
  have h3 := congrFun (congrFun h2 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h3 ⊢
  linear_combination h3

theorem sl3Act_mul_assoc {R : Type*} [CommRing R]
    (g1 h1 g2 h2 : Matrix (Fin 3) (Fin 3) R) (M : MatTriple R) :
    sl3Act g1 g2 (sl3Act h1 h2 M) = sl3Act (g1 * h1) (g2 * h2) M := by
  funext i
  simp only [sl3Act, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Finset.sum_smul, smul_smul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem sl3Act_one {R : Type*} [CommRing R] (M : MatTriple R) :
    sl3Act (1 : Matrix (Fin 3) (Fin 3) R) 1 M = M := by
  funext i
  simp [sl3Act, Matrix.one_apply]


theorem adj6x6_mulVec_diag {R : Type*} [CommRing R] {M : MatTriple R} (hM : IsSymTriple M)
    (d : Fin 3 → R) :
    adj6x6 M *ᵥ ![d 0, d 1, d 2, 0, 0, 0] =
      vec6OfSymMat (d 0 • (M 0).adjugate + d 1 • (M 1).adjugate + d 2 • (M 2).adjugate) := by
  have hsym : ∀ k : Fin 3, M k 1 0 = M k 0 1 ∧ M k 2 0 = M k 0 2 ∧ M k 2 1 = M k 1 2 := fun k =>
    ⟨congrFun (congrFun (hM k) 0) 1, congrFun (congrFun (hM k) 0) 2,
     congrFun (congrFun (hM k) 1) 2⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.cons_val]
  revert i; simp only [forall_fin6]; repeat' apply And.intro
  all_goals
    simp only [adj6x6, mulLinQuad, vec6OfSymMat, Matrix.add_apply, Matrix.smul_apply,
      Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val, Pi.sub_apply, smul_eq_mul,
      (hsym 0).1, (hsym 0).2.1, (hsym 0).2.2, (hsym 1).1, (hsym 1).2.1, (hsym 1).2.2,
      (hsym 2).1, (hsym 2).2.1, (hsym 2).2.2]
    ring


/-- Complete a nonzero vector `w : Fin 3 → k` to row 2 of a matrix in `SL_3(k)`. -/
theorem exists_sl3_row2 {k : Type*} [Field k] {w : Fin 3 → k} (hw : w ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) k, g.det = 1 ∧ (fun j => g 2 j) = w := by
  by_cases h2 : w 2 ≠ 0
  · let g : Matrix (Fin 3) (Fin 3) k := ![![(w 2)⁻¹, 0, 0], ![0, 1, 0], ![w 0, w 1, w 2]]
    refine ⟨g, ?_, ?_⟩
    · rw [Matrix.det_fin_three]; simp only [g, Matrix.cons_val]; field_simp [h2]; ring
    · ext j; fin_cases j <;> rfl
  by_cases h1 : w 1 ≠ 0
  · let g : Matrix (Fin 3) (Fin 3) k := ![![(w 1)⁻¹, 0, 0], ![0, 0, -1], ![w 0, w 1, w 2]]
    refine ⟨g, ?_, ?_⟩
    · rw [Matrix.det_fin_three]; simp only [g, Matrix.cons_val]; field_simp [h1]; ring
    · ext j; fin_cases j <;> rfl
  have h0 : w 0 ≠ 0 := fun h0 => hw (by
    ext j; fin_cases j
    · exact h0
    · exact not_not.mp h1
    · exact not_not.mp h2)
  let g : Matrix (Fin 3) (Fin 3) k := ![![0, 1, 0], ![0, 0, (w 0)⁻¹], ![w 0, w 1, w 2]]
  refine ⟨g, ?_, ?_⟩
  · rw [Matrix.det_fin_three]; simp only [g, Matrix.cons_val]; field_simp [h0]; ring
  · ext j; fin_cases j <;> rfl

/-- Complete a nonzero vector `w : Fin 3 → k` to column 2 of a matrix in `SL_3(k)`. -/
theorem exists_sl3_col2 {k : Type*} [Field k] {w : Fin 3 → k} (hw : w ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) k, g.det = 1 ∧ (fun i => g i 2) = w := by
  obtain ⟨g, hdet, hrow⟩ := exists_sl3_row2 hw
  exact ⟨g.transpose, by rw [Matrix.det_transpose, hdet], hrow⟩

/-- Construct `g ∈ SL_3(k)` whose rows 0 and 1 are orthogonal to a nonzero vector
`h : Fin 3 → k`. -/
theorem exists_sl3_first_two_rows_perp {k : Type*} [Field k] {h : Fin 3 → k} (hh : h ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) k, g.det = 1 ∧
      (fun j => g 0 j) ⬝ᵥ h = 0 ∧ (fun j => g 1 j) ⬝ᵥ h = 0 := by
  by_cases h2 : h 2 ≠ 0
  · let g : Matrix (Fin 3) (Fin 3) k :=
      ![![1, 0, -(h 0 / h 2)], ![0, 1, -(h 1 / h 2)], ![0, 0, 1]]
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_three]; simp only [g, Matrix.cons_val]; ring
    · simp only [g, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; field_simp [h2]; ring
    · simp only [g, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; field_simp [h2]; ring
  by_cases h1 : h 1 ≠ 0
  · let g : Matrix (Fin 3) (Fin 3) k :=
      ![![1, -(h 0 / h 1), 0], ![0, -(h 2 / h 1), 1], ![0, -1, 0]]
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_three]; simp only [g, Matrix.cons_val]; ring
    · simp only [g, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; field_simp [h1]; ring
    · simp only [g, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; field_simp [h1]; ring
  have h0 : h 0 ≠ 0 := fun h0 => hh (by
    ext j; fin_cases j
    · exact h0
    · exact not_not.mp h1
    · exact not_not.mp h2)
  let g : Matrix (Fin 3) (Fin 3) k :=
    ![![-(h 1 / h 0), 1, 0], ![-(h 2 / h 0), 0, 1], ![1, 0, 0]]
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]; simp only [g, Matrix.cons_val]; ring
  · simp only [g, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; field_simp [h0]; ring
  · simp only [g, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; field_simp [h0]; ring


end Papers.bhargava_ho_line2180_disproof

end
