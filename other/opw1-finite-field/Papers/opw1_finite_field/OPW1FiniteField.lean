module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Finite-Field Resolution of Conjecture OPW(1) Over `ZMod 2`

Standalone complete proof of Conjecture OPW(1) (Paper B Theorem 4O-A): for every `g ≥ 1`, at
least a `1 - (4 / 5) ^ (g + 1)` fraction of linear-length `m = 7 * g` outer-product flip tuples
(both shifted-hyperplane `u j ∈ ξ v j + H0` and uniform `(v, u)`) simultaneously satisfies
`#{τ : Fin (7 * g) → ZMod 2 | (C0 + ∑ j, (τ j) • altOuterMat (v j) (u j)).det = 1}`
`≥ (1 / 93391) * 2 ^ (7 * g)` for EVERY adversarial alternating matrix `C0 ∈ Alt_{2g}(ZMod 2)`.
-/

open scoped BigOperators
open Module (finrank)
public section
namespace Papers.opw1_finite_field
private abbrev SubF2 (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

/-! ### Section 1: Alternating Matrices Over `ZMod 2` and Even Corank -/
/-- A square matrix over `ZMod 2` is alternating if it is symmetric with zero diagonal. -/
@[expose] def IsAlt {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  M.transpose = M ∧ ∀ i : Fin n, M i i = 0
/-- Alternating rank-2 outer product `(v ∧ u)_{a, b} = v a * u b + u a * v b` over `ZMod 2`. -/
@[expose] def altOuterMat {n : ℕ} (v u : Fin n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun a b => v a * u b + u a * v b
/-- The all-ones vector in `Fin n → ZMod 2`. -/
@[expose] def onesVec (n : ℕ) : Fin n → ZMod 2 := fun _ => 1
/-- Linear functional `x ↦ 1 · x` on `Fin n → ZMod 2`. -/
@[expose] def onesDotLin (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := dotProduct (onesVec n) x
  map_add' x y := dotProduct_add (onesVec n) x y
  map_smul' c x := by simp only [RingHom.id_apply, dotProduct_smul, smul_eq_mul]
/-- The zero-sum hyperplane `H0 = {x ∈ F_2^n : 1 · x = 0}`. -/
@[expose] def zeroSumHyperplane (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker (onesDotLin n)
/-- The `m`-flip outer-product walk `C0 + ∑ j, (τ j) • (v j ∧ u j)`. -/
@[expose] def flipSum {n m : ℕ} (C0 : Matrix (Fin n) (Fin n) (ZMod 2))
    (v u : Fin m → Fin n → ZMod 2) (τ : Fin m → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  C0 + ∑ j : Fin m, (τ j) • altOuterMat (v j) (u j)
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
private lemma zmod2_mod_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
private lemma finrank_fin_zmod2 (n : ℕ) : finrank (ZMod 2) (Fin n → ZMod 2) = n := by
  simp only [Module.finrank_pi, Fintype.card_fin]
private lemma isAlt_altOuterMat {n : ℕ} (v u : Fin n → ZMod 2) : IsAlt (altOuterMat v u) :=
  ⟨by ext a b; simp only [Matrix.transpose_apply, altOuterMat, Matrix.of_apply]; ring, fun a => by
    simp only [altOuterMat, Matrix.of_apply]
    rw [show v a * u a + u a * v a = v a * u a + v a * u a by ring, zmod2_add_self]⟩
private lemma isAlt_add {n : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsAlt A)
    (hB : IsAlt B) : IsAlt (A + B) :=
  ⟨by rw [Matrix.transpose_add, hA.1, hB.1],
   fun i => by simp only [Matrix.add_apply, hA.2 i, hB.2 i, add_zero]⟩
private lemma isAlt_flipSum {n m : ℕ} {C0 : Matrix (Fin n) (Fin n) (ZMod 2)} (hC0 : IsAlt C0)
    (v u : Fin m → Fin n → ZMod 2) (τ : Fin m → ZMod 2) : IsAlt (flipSum C0 v u τ) := by
  refine isAlt_add hC0 (Finset.sum_induction _ IsAlt (fun _ _ => isAlt_add)
    ⟨by simp, fun _ => by simp⟩ fun j _ =>
      ⟨by rw [Matrix.transpose_smul, (isAlt_altOuterMat _ _).1], fun i => by
        simp only [Matrix.smul_apply, smul_eq_mul, (isAlt_altOuterMat _ _).2 i, mul_zero]⟩)
private lemma alternating_bilinear_even_codim_ker :
    ∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V],
      finrank (ZMod 2) V = d → ∀ (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
        (∀ x, B x x = 0) → Even (d - finrank (ZMod 2) (LinearMap.ker B)) := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro V _ _ _ hd B hB
    have hBsym : ∀ x y : V, B x y = B y x := fun x y =>
      (zmod2_eq_of_add_eq_zero <| by
        simpa only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] using hB (x + y)
      ).symm
    by_cases hall : ∀ x y : V, B x y = 0
    · rw [show LinearMap.ker B = ⊤ by ext x; simp [LinearMap.ext_iff, hall], finrank_top, hd,
        Nat.sub_self]; exact ⟨0, rfl⟩
    · push Not at hall; obtain ⟨x, y, hxy_ne⟩ := hall
      have hBxy : B x y = 1 := (zmod2_eq_zero_or_one (B x y)).resolve_left hxy_ne
      have hByx : B y x = 1 := by rw [hBsym y x, hBxy]
      let π : V →ₗ[ZMod 2] ZMod 2 × ZMod 2 := LinearMap.prod (B x) (B y)
      have hπ_surj : Function.Surjective π := fun ⟨a, b⟩ => ⟨b • x + a • y, Prod.ext
        (by change B x (b • x + a • y) = a; simp [hB x, hBxy])
        (by change B y (b • x + a • y) = b; simp [hB y, hByx])⟩
      let U := LinearMap.ker π
      have hdim_sum := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, Module.finrank_prod,
        Module.finrank_self, hd] at hdim_sum
      change (1 + 1) + finrank (ZMod 2) U = d at hdim_sum
      let BU : U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2 := (B.comp U.subtype).compl₂ U.subtype
      have hker_eq : (LinearMap.ker BU).map U.subtype = LinearMap.ker B := by
        ext z; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
        refine ⟨fun ⟨u, hu, hzu⟩ => hzu ▸ LinearMap.ext fun v => ?_, fun hz => ⟨⟨z, Prod.ext
          (by change B x z = 0; rw [hBsym, hz, LinearMap.zero_apply])
          (by change B y z = 0; rw [hBsym, hz, LinearMap.zero_apply])⟩,
          LinearMap.ext fun u => by change B z u.1 = 0; rw [hz, LinearMap.zero_apply], rfl⟩⟩
        let h : V := (B y v) • x + (B x v) • y
        have hwU : v + h ∈ U := Prod.ext
          (by change B x (v + h) = 0; simp [h, hB x, hBxy, zmod2_add_self])
          (by change B y (v + h) = 0; simp [h, hB y, hByx, zmod2_add_self])
        have h1 : B u.1 h = 0 := by
          have hx0 : B x u.1 = 0 := congrArg Prod.fst u.2
          have hy0 : B y u.1 = 0 := congrArg Prod.snd u.2
          rw [hBsym, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, hx0, hy0, smul_zero, smul_zero, add_zero]
        have h2 : B u.1 (v + h) = 0 := LinearMap.congr_fun hu ⟨v + h, hwU⟩
        rw [show v = (v + h) + h by rw [add_assoc, zmod2_mod_add_self, add_zero], map_add, h2, h1,
          add_zero, LinearMap.zero_apply]
      have hfin : finrank (ZMod 2) (LinearMap.ker BU) = finrank (ZMod 2) (LinearMap.ker B) := by
        rw [← Submodule.finrank_map_subtype_eq U (LinearMap.ker BU), hker_eq]
      have := Submodule.finrank_le (LinearMap.ker BU)
      obtain ⟨r, hr⟩ := ih (finrank (ZMod 2) U) (by omega) U rfl BU (fun u => hB u.1)
      exact ⟨r + 1, by omega⟩
/-- Every alternating `n × n` matrix over `ZMod 2` has even rank `n - dim(ker M)`. -/
theorem isAlt_even_rank {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsAlt M) :
    Even (n - finrank (ZMod 2) (LinearMap.ker M.mulVecLin)) := by
  let B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x =>
        { toFun := fun y => dotProduct x (M.mulVec y)
          map_add' := fun _ _ => by rw [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun _ _ => by
            simp only [Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply] }
      map_add' := fun _ _ => LinearMap.ext fun y => add_dotProduct _ _ (M.mulVec y)
      map_smul' := fun _ _ => LinearMap.ext fun y => smul_dotProduct _ _ (M.mulVec y) }
  have hBalt : ∀ x : Fin n → ZMod 2, B x x = 0 := fun x => by
    change dotProduct x (M.mulVec x) = 0; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_product', Finset.univ_product_univ, Finset.sum_congr rfl fun p _ =>
      (show x p.1 * (M p.1 p.2 * x p.2) = (if p.1 < p.2 then x p.1 * (M p.1 p.2 * x p.2) else 0) +
            (if p.2 < p.1 then x p.1 * (M p.1 p.2 * x p.2) else 0) by
        split_ifs with h1 h2 h3
        · exact (lt_asymm h1 h2).elim
        · exact (add_zero _).symm
        · exact (zero_add _).symm
        · rw [le_antisymm (not_lt.mp h3) (not_lt.mp h1), hM.2, zero_mul, mul_zero, add_zero]),
      Finset.sum_add_distrib, show (∑ p : Fin n × Fin n,
          if p.2 < p.1 then x p.1 * (M p.1 p.2 * x p.2) else 0) =
          ∑ p : Fin n × Fin n, if p.1 < p.2 then x p.1 * (M p.1 p.2 * x p.2) else 0 by
        rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hsym : M p.2 p.1 = M p.1 p.2 := congrFun (congrFun hM.1 p.1) p.2
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hsym]; split_ifs <;> ring,
      zmod2_add_self]
  rw [← show LinearMap.ker B = LinearMap.ker M.mulVecLin by
    ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hx => funext fun i => ?_, fun hx => LinearMap.ext fun y => ?_⟩
    · have hi : dotProduct x (M.mulVec (Pi.single i 1)) = 0 := LinearMap.congr_fun hx _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.1] at hi
      simpa only [dotProduct_single, mul_one, Pi.zero_apply] using hi
    · change dotProduct x (M.mulVec y) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.1, hx, zero_dotProduct]]
  exact alternating_bilinear_even_codim_ker n (Fin n → ZMod 2) (finrank_fin_zmod2 n) B hBalt
/-- Every alternating matrix of even dimension `2 * g` over `ZMod 2` has even kernel dimension. -/
private theorem isAlt_even_corank {g : ℕ} (M : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod 2))
    (hM : IsAlt M) : Even (finrank (ZMod 2) (LinearMap.ker M.mulVecLin)) := by
  have := Submodule.finrank_le (LinearMap.ker M.mulVecLin); have := finrank_fin_zmod2 (2 * g)
  obtain ⟨r, hr⟩ := isAlt_even_rank M hM; exact ⟨g - r, by omega⟩
/-- Over `ZMod 2`, a square matrix has `det = 1` iff its kernel has dimension `0`. -/
private theorem det_eq_one_iff_finrank_ker_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M.det = 1 ↔ finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 0 := by
  refine ⟨fun hdet => ?_, fun hrank => ?_⟩
  · obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr (by rw [hdet]; exact isUnit_one)
    rw [show LinearMap.ker M.mulVecLin = ⊥ from (Submodule.eq_bot_iff _).mpr fun x hx => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hmul : (u.inv : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec (M.mulVec x) = 0 := by
        rw [hx, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, ← hu, u.inv_val, Matrix.one_mulVec] at hmul, finrank_bot]
  · have hinj : Function.Injective M.mulVecLin :=
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hrank)
    let e := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let N : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' (e.symm : _ →ₗ[ZMod 2] _)
    have hdet : M.det * N.det = 1 := by
      rw [← Matrix.det_mul, show M * N = 1 from Matrix.toLin'.injective <| LinearMap.ext fun x => by
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one,
          LinearMap.id_apply]; exact e.apply_symm_apply x, Matrix.det_one]
    exact (zmod2_eq_zero_or_one M.det).resolve_left fun h0 => by
      rw [h0, zero_mul] at hdet; exact absurd hdet (by decide)

/-! ### Section 2: Exact Rank-Jump, Rank-Drop, and `1`-Ejection Trichotomy Over `ZMod 2` -/
/-- Restriction of the dot-product functional `x · _` to a subspace `W ≤ F_2^n`. -/
private def resDual {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) where
  toFun x :=
    { toFun := fun w => dotProduct x w.1
      map_add' := fun w1 w2 => dotProduct_add x w1.1 w2.1
      map_smul' := fun c w => by simp only [Submodule.coe_smul, dotProduct_smul, RingHom.id_apply] }
  map_add' x1 x2 := LinearMap.ext fun w => add_dotProduct x1 x2 w.1
  map_smul' c x := LinearMap.ext fun w => smul_dotProduct c x w.1
/-- Rank-jump predicate: `v|_W` and `u|_W` are linearly independent in `W^*`. -/
private def IsRankJump {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v u : Fin n → ZMod 2) : Prop :=
  resDual W v ≠ 0 ∧ resDual W u ≠ 0 ∧ resDual W v ≠ resDual W u
/-- Zero-restriction predicate: both `v|_W = 0` and `u|_W = 0`. -/
private def IsZeroRes {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v u : Fin n → ZMod 2) : Prop :=
  resDual W v = 0 ∧ resDual W u = 0
private lemma altOuterMat_mulVec {n : ℕ} (v u x : Fin n → ZMod 2) :
    (altOuterMat v u).mulVec x = (dotProduct u x) • v + (dotProduct v x) • u := by
  ext i; simp only [altOuterMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
private lemma altOuter_rankJump_ker_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hSym : M.transpose = M) (v u : Fin n → ZMod 2)
    (hJump : IsRankJump (LinearMap.ker M.mulVecLin) v u) :
    ∀ x : Fin n → ZMod 2, (M + altOuterMat v u).mulVec x = 0 ↔
      M.mulVec x = 0 ∧ dotProduct v x = 0 ∧ dotProduct u x = 0 := fun x => by
  refine ⟨fun hx => ?_, fun ⟨hMx, hvx, hux⟩ => by
    rw [Matrix.add_mulVec, altOuterMat_mulVec, hMx, hvx, hux,
      zero_smul, zero_smul, add_zero, add_zero]⟩
  rw [Matrix.add_mulVec, altOuterMat_mulVec] at hx
  have hdot : ∀ w : LinearMap.ker M.mulVecLin,
      dotProduct u x * dotProduct v w.1 + dotProduct v x * dotProduct u w.1 = 0 := fun w => by
    have h0 : dotProduct w.1 (M.mulVec x + (dotProduct u x • v + dotProduct v x • u)) = 0 := by
      rw [hx, dotProduct_zero]
    have hw : M.mulVec w.1 = 0 := w.2
    rwa [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hSym, hw, zero_dotProduct, zero_add, smul_eq_mul, smul_eq_mul,
      dotProduct_comm w.1 v, dotProduct_comm w.1 u] at h0
  have ⟨hux, hvx⟩ : dotProduct u x = 0 ∧ dotProduct v x = 0 := by
    rcases zmod2_eq_zero_or_one (dotProduct u x) with hu0 | hu1 <;>
      rcases zmod2_eq_zero_or_one (dotProduct v x) with hv0 | hv1
    · exact ⟨hu0, hv0⟩
    · exact absurd (LinearMap.ext fun w => by
        have hw := hdot w; rwa [hu0, hv1, zero_mul, one_mul, zero_add] at hw) hJump.2.1
    · exact absurd (LinearMap.ext fun w => by
        have hw := hdot w; rwa [hu1, hv0, zero_mul, one_mul, add_zero] at hw) hJump.1
    · exact absurd (LinearMap.ext fun w => by
        have hw := hdot w; rw [hu1, hv1, one_mul, one_mul] at hw
        exact zmod2_eq_of_add_eq_zero hw) hJump.2.2
  rw [hux, hvx, zero_smul, zero_smul, add_zero, add_zero] at hx; exact ⟨hx, hvx, hux⟩
private lemma pairEval_surjective_of_isRankJump {n : ℕ} (W : SubF2 n) (v u : Fin n → ZMod 2)
    (hJump : IsRankJump W v u) :
    Function.Surjective (LinearMap.prod (resDual W v) (resDual W u)) := by
  let φ := LinearMap.prod (resDual W v) (resDual W u)
  have hfour : ∀ p q z : ZMod 2 × ZMod 2, p ≠ 0 → q ≠ 0 → p ≠ q →
      z = 0 ∨ z = p ∨ z = q ∨ z = p + q := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩; revert a b c d e f; decide
  have hne : ∀ (f : W →ₗ[ZMod 2] ZMod 2), f ≠ 0 → ∃ w : W, f w = 1 := fun f hf => by
    by_contra h; push Not at h
    exact hf (LinearMap.ext fun w => (zmod2_eq_zero_or_one (f w)).resolve_right (h w))
  obtain ⟨w1, hw1⟩ := hne (resDual W v) hJump.1; obtain ⟨w2, hw2⟩ := hne (resDual W u) hJump.2.1
  obtain ⟨w3, hw3⟩ := hne (resDual W v + resDual W u) fun h0 =>
    hJump.2.2 (LinearMap.ext fun w => zmod2_eq_of_add_eq_zero (LinearMap.congr_fun h0 w))
  have hcov : ∀ a b : W, φ a ≠ 0 → φ b ≠ 0 → φ a ≠ φ b → Function.Surjective φ :=
    fun a b ha hb hab z => (hfour (φ a) (φ b) z ha hb hab).elim
      (fun h => ⟨0, h ▸ map_zero φ⟩) fun h => h.elim (fun h => ⟨a, h.symm⟩) fun h =>
        h.elim (fun h => ⟨b, h.symm⟩) fun h => ⟨a + b, h ▸ map_add φ a b⟩
  have hp : φ w1 ≠ 0 := fun h => by
    have : resDual W v w1 = 0 := congrArg Prod.fst h; simp [hw1] at this
  by_cases h12 : φ w1 = φ w2
  · refine hcov w1 w3 hp (fun h => ?_) (fun h13 => ?_)
    · have h1 : resDual W v w3 = 0 := congrArg Prod.fst h
      have h2 : resDual W u w3 = 0 := congrArg Prod.snd h; simp [h1, h2] at hw3
    · have h1 : resDual W v w3 = 1 := by rw [← hw1]; exact (congrArg Prod.fst h13).symm
      have h2 : resDual W u w3 = 1 := by
        rw [← hw2]; exact (congrArg Prod.snd (h12.symm.trans h13)).symm
      simp only [LinearMap.add_apply, h1, h2] at hw3; exact absurd hw3 (by decide)
  · exact hcov w1 w2 hp (fun h => by
      have : resDual W u w2 = 0 := congrArg Prod.snd h; simp [hw2] at this) h12
private lemma ker_pairEval_map_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (v u : Fin n → ZMod 2) :
    (LinearMap.ker (LinearMap.prod (resDual (LinearMap.ker M.mulVecLin) v)
      (resDual (LinearMap.ker M.mulVecLin) u))).map (LinearMap.ker M.mulVecLin).subtype ≤
      LinearMap.ker (M + altOuterMat v u).mulVecLin := by
  rintro x ⟨w, hw, rfl⟩
  have hv : dotProduct v w.1 = 0 := congrArg Prod.fst hw
  have hu : dotProduct u w.1 = 0 := congrArg Prod.snd hw; have hMw : M.mulVec w.1 = 0 := w.2
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, altOuterMat_mulVec,
    Submodule.coe_subtype, hMw, hv, hu, zero_smul, zero_smul, add_zero, add_zero]

/-- For alternating `M`, `dim ker(M + v ∧ u) + 2 = dim ker M` iff `IsRankJump (ker M) v u`. -/
private theorem finrank_ker_altOuter_jump_iff {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsAlt M) (v u : Fin n → ZMod 2) :
    finrank (ZMod 2) (LinearMap.ker (M + altOuterMat v u).mulVecLin) + 2 =
        finrank (ZMod 2) (LinearMap.ker M.mulVecLin) ↔
      IsRankJump (LinearMap.ker M.mulVecLin) v u := by
  let W := LinearMap.ker M.mulVecLin
  let φ : W →ₗ[ZMod 2] (ZMod 2 × ZMod 2) := LinearMap.prod (resDual W v) (resDual W u)
  refine ⟨fun hdrop => by_contra fun hnot => ?_, fun hJump => ?_⟩
  · have hne_top : LinearMap.range φ ≠ ⊤ := fun htop => by
      rcases (show resDual W v = 0 ∨ resDual W u = 0 ∨ resDual W v = resDual W u by
          unfold IsRankJump at hnot; tauto) with hv0 | hu0 | hvu
      · obtain ⟨w, hw⟩ : (1, 0) ∈ LinearMap.range φ := htop ▸ Submodule.mem_top
        have h : resDual W v w = 1 := congrArg Prod.fst hw; simp [hv0] at h
      · obtain ⟨w, hw⟩ : (0, 1) ∈ LinearMap.range φ := htop ▸ Submodule.mem_top
        have h : resDual W u w = 1 := congrArg Prod.snd hw; simp [hu0] at h
      · obtain ⟨w, hw⟩ : (1, 0) ∈ LinearMap.range φ := htop ▸ Submodule.mem_top
        have h1 : resDual W v w = 1 := congrArg Prod.fst hw
        have h2 : resDual W u w = 0 := congrArg Prod.snd hw
        rw [hvu, h2] at h1; exact absurd h1 (by decide)
    have hlt := Submodule.finrank_lt hne_top; rw [Module.finrank_prod, Module.finrank_self] at hlt
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hle1 := Submodule.finrank_mono (ker_pairEval_map_le M v u)
    rw [Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)] at hle1
    change finrank (ZMod 2) (LinearMap.ker (M + altOuterMat v u).mulVecLin) + 2 =
      finrank (ZMod 2) W at hdrop; omega
  · have hker_eq : (LinearMap.ker φ).map W.subtype =
        LinearMap.ker (M + altOuterMat v u).mulVecLin := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
        Matrix.mulVecLin_apply, altOuter_rankJump_ker_eq M hM.1 v u hJump x]
      exact ⟨fun ⟨w, hw0, h⟩ => h ▸ ⟨w.2, congrArg Prod.fst hw0, congrArg Prod.snd hw0⟩,
        fun ⟨hMx, hv, hu⟩ => ⟨⟨x, hMx⟩, Prod.ext hv hu, rfl⟩⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr (pairEval_surjective_of_isRankJump W v u hJump), finrank_top,
      Module.finrank_prod, Module.finrank_self,
      ← Submodule.finrank_map_subtype_eq W (LinearMap.ker φ), hker_eq] at hrn
    change _ = finrank (ZMod 2) W; omega
private lemma matrix_add_self_cancel {n : ℕ} (M D : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (M + D) + D = M := by
  ext i j; simp only [Matrix.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
/-- If `dim ker(M + v ∧ u) = dim ker M + 2`, then `IsZeroRes (ker M) v u`. -/
private theorem altOuter_rankDrop_implies_isZeroRes {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsAlt M) (v u : Fin n → ZMod 2)
    (hDrop : finrank (ZMod 2) (LinearMap.ker (M + altOuterMat v u).mulVecLin) =
      finrank (ZMod 2) (LinearMap.ker M.mulVecLin) + 2) :
    IsZeroRes (LinearMap.ker M.mulVecLin) v u := by
  let M' := M + altOuterMat v u; have hM' := isAlt_add hM (isAlt_altOuterMat v u)
  have hback : M' + altOuterMat v u = M := matrix_add_self_cancel M (altOuterMat v u)
  have hJump : IsRankJump (LinearMap.ker M'.mulVecLin) v u := by
    rw [← finrank_ker_altOuter_jump_iff M' hM' v u, hback]; exact hDrop.symm
  exact ⟨LinearMap.ext fun w => ((altOuter_rankJump_ker_eq M' hM'.1 v u hJump w.1).mp
      (hback.symm ▸ w.2)).2.1,
    LinearMap.ext fun w => ((altOuter_rankJump_ker_eq M' hM'.1 v u hJump w.1).mp
      (hback.symm ▸ w.2)).2.2⟩
/-- Paper B Lemma 4.4 (`1`-ejection): if `M * 1 = 0`, `v · 1 = 1`, `u ≠ 0`, `u ≠ v`, then
`(M + v ∧ u) * 1 ≠ 0` and `dim ker(M + v ∧ u) ≤ dim ker M`. -/
private theorem altOuter_ones_ejection {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsAlt M)
    (v u : Fin n → ZMod 2) (hM1 : M.mulVec (onesVec n) = 0)
    (hv1 : dotProduct v (onesVec n) = 1) (hu0 : u ≠ 0) (huv : u ≠ v) :
    (M + altOuterMat v u).mulVec (onesVec n) ≠ 0 ∧
      finrank (ZMod 2) (LinearMap.ker (M + altOuterMat v u).mulVecLin) ≤
        finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.add_mulVec, hM1, zero_add, altOuterMat_mulVec, hv1, one_smul]
    rcases zmod2_eq_zero_or_one (dotProduct u (onesVec n)) with h0 | h1
    · rwa [h0, zero_smul, zero_add]
    · rw [h1, one_smul]; intro hsum
      exact huv (funext fun i => (zmod2_eq_of_add_eq_zero (congrFun hsum i)).symm)
  · have hM' := isAlt_add hM (isAlt_altOuterMat v u)
    have hle2 : finrank (ZMod 2) (LinearMap.ker (M + altOuterMat v u).mulVecLin) ≤
        finrank (ZMod 2) (LinearMap.ker M.mulVecLin) + 2 := by
      let W' := LinearMap.ker (M + altOuterMat v u).mulVecLin
      let φ := LinearMap.prod (resDual W' v) (resDual W' u)
      have hle1 := Submodule.finrank_mono (ker_pairEval_map_le (M + altOuterMat v u) v u)
      rw [Submodule.finrank_map_subtype_eq W' (LinearMap.ker φ), matrix_add_self_cancel] at hle1
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have h2 := Submodule.finrank_le (LinearMap.range φ)
      rw [Module.finrank_prod, Module.finrank_self] at h2; change finrank (ZMod 2) W' ≤ _; omega
    have hne2 : finrank (ZMod 2) (LinearMap.ker (M + altOuterMat v u).mulVecLin) ≠
        finrank (ZMod 2) (LinearMap.ker M.mulVecLin) + 2 := fun heq => by
      have h0 : dotProduct v (onesVec n) = 0 :=
        LinearMap.congr_fun (altOuter_rankDrop_implies_isZeroRes M hM v u heq).1 ⟨onesVec n, hM1⟩
      rw [hv1] at h0; exact absurd h0 (by decide)
    obtain ⟨_, _⟩ := isAlt_even_rank M hM
    obtain ⟨_, _⟩ := isAlt_even_rank (M + altOuterMat v u) hM'
    have := Submodule.finrank_le (LinearMap.ker M.mulVecLin)
    have := Submodule.finrank_le (LinearMap.ker (M + altOuterMat v u).mulVecLin)
    have := finrank_fin_zmod2 n; omega

/-! ### Section 3: Exact Grassmannian Subspace Bound Over `ZMod 2` -/
private lemma prod_one_sub_inv_two_pow_ge (k : ℕ) :
    (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) ≤ ∏ j ∈ Finset.range k, (1 - (1 / 2 : ℝ) ^ (j + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have := mul_le_mul_of_nonneg_right ih (by
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (n := k + 2)] : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (k + 2))
    have : (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 3) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have : (1 / 2 : ℝ) ^ (k + 1) = 2 * (1 / 2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring
    have : (1 / 2 : ℝ) ^ (k + 2) = 2 * (1 / 2 : ℝ) ^ (k + 3) := by rw [pow_succ]; ring
    linarith
private lemma gl_card_lower_bound (d : ℕ) :
    ((2 : ℝ) ^ (d * d)) ≤ 4 * ∏ i ∈ Finset.range d, ((2 : ℝ) ^ d - (2 : ℝ) ^ i) := by
  have hprod_ge : (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range d, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
    cases d with
    | zero => norm_num
    | succ k =>
      rw [Finset.prod_range_succ']; simp only [zero_add, pow_one]
      linarith [prod_one_sub_inv_two_pow_ge k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
  rw [show ∏ i ∈ Finset.range d, ((2 : ℝ) ^ d - (2 : ℝ) ^ i) =
      (2 : ℝ) ^ (d * d) * ∏ j ∈ Finset.range d, (1 - (1 / 2 : ℝ) ^ (j + 1)) by
    rw [show ∏ j ∈ Finset.range d, (1 - (1 / 2 : ℝ) ^ (j + 1)) =
        ∏ i ∈ Finset.range d, (1 - (1 / 2 : ℝ) ^ (d - i)) by
      rw [← Finset.prod_range_reflect]; refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; congr 2; omega,
      show (2 : ℝ) ^ (d * d) = ∏ _i ∈ Finset.range d, (2 : ℝ) ^ d by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    linarith [show (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (d - i) = (2 : ℝ) ^ i by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add,
        Nat.add_sub_of_le (le_of_lt (Finset.mem_range.mp hi))]]]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d * d)]
private lemma card_linearIndependent_fin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Finite E] (d : ℕ) :
    Nat.card {f : Fin d → E // LinearIndependent (ZMod 2) f} =
      ∏ i ∈ Finset.range d, (2 ^ finrank (ZMod 2) E - 2 ^ i) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = 2 ^ finrank (ZMod 2) E := by
    simpa only [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
  induction d with
  | zero =>
    rw [Finset.prod_range_zero, Nat.card_eq_fintype_card]; exact Fintype.card_eq_one_iff.mpr
      ⟨⟨Fin.elim0, linearIndependent_empty_type⟩, fun ⟨_, _⟩ => by ext i; exact Fin.elim0 i⟩
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih]
    let e : {f : Fin (d + 1) → E // LinearIndependent (ZMod 2) f} ≃
        Σ g : {g : Fin d → E // LinearIndependent (ZMod 2) g},
          {x : E // x ∉ Submodule.span (ZMod 2) (Set.range g.1)} :=
      { toFun := fun f =>
          ⟨⟨fun i => f.1 i.castSucc, f.2.comp Fin.castSucc (Fin.castSucc_injective d)⟩,
            ⟨f.1 (Fin.last d), fun hmem =>
              (linearIndependent_iff_notMem_span.mp f.2 (Fin.last d)) (Submodule.span_mono
                (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, ⟨Set.mem_univ _, Fin.castSucc_ne_last i⟩,
                  rfl⟩) hmem)⟩⟩
        invFun := fun ⟨g, x⟩ => ⟨Fin.snoc g.1 x.1, Fintype.linearIndependent_iff.mpr fun c hc => by
          rw [Fin.sum_univ_castSucc] at hc; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
          have hclast : c (Fin.last d) = 0 := (zmod2_eq_zero_or_one _).resolve_right fun h1 => by
            apply x.2; rw [h1, one_smul] at hc
            rw [show x.1 = ∑ i : Fin d, c i.castSucc • g.1 i by
              let s := ∑ i : Fin d, c i.castSucc • g.1 i
              rw [← zero_add x.1, ← zmod2_mod_add_self s, add_assoc, hc, add_zero]]
            exact Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          rw [hclast, zero_smul, add_zero] at hc; exact fun i => Fin.lastCases hclast
            (Fintype.linearIndependent_iff.mp g.2 (fun i => c i.castSucc) hc) i⟩
        left_inv := fun ⟨_, _⟩ => by ext i; exact Fin.lastCases (by simp) (fun _ => by simp) i
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by ext i <;> simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card,
      Finset.sum_congr rfl fun g _ => show
          Fintype.card {x : E // x ∉ Submodule.span (ZMod 2) (Set.range g.1)} =
            2 ^ finrank (ZMod 2) E - 2 ^ d by
        rw [Fintype.card_subtype_compl, hcardE, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
          finrank_span_eq_card g.2, Fintype.card_fin],
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
private lemma finite_submodule_fin_zmod2 (n : ℕ) : Finite (SubF2 n) :=
  Finite.of_injective (fun W : SubF2 n => (W : Set (Fin n → ZMod 2))) SetLike.coe_injective
/-- Grassmannian bound over `ZMod 2`: at most `4 * 2 ^ (d * (n - d))` subspaces of dimension `d`. -/
private theorem card_submodules_finrank_eq_le (n d : ℕ) (hd : d ≤ n) :
    (Nat.card {W : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) W = d} : ℝ) ≤
      4 * (2 : ℝ) ^ (d * (n - d)) := by
  classical
  have : Finite (SubF2 n) := finite_submodule_fin_zmod2 n
  let _ : Fintype (SubF2 n) := Fintype.ofFinite _
  let SubD := {W : SubF2 n // finrank (ZMod 2) W = d}
  let P := Σ W : SubD, {f : Fin d → W.1 // LinearIndependent (ZMod 2) f}
  let φ : P → {g : Fin d → Fin n → ZMod 2 // LinearIndependent (ZMod 2) g} :=
    fun ⟨W, f⟩ => ⟨W.1.subtype ∘ f.1, f.2.map' W.1.subtype (Submodule.ker_subtype W.1)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨W1, hW1⟩, ⟨f1, hf1⟩⟩ ⟨⟨W2, hW2⟩, ⟨f2, hf2⟩⟩ heq
    have hfun : W1.subtype ∘ f1 = W2.subtype ∘ f2 := congrArg Subtype.val heq
    have hspan : ∀ (W : SubF2 n) (f : Fin d → W), LinearIndependent (ZMod 2) f →
        finrank (ZMod 2) W = d → Submodule.span (ZMod 2) (Set.range (W.subtype ∘ f)) = W :=
      fun W f hf hW => Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ (f i).2)
        (by rw [finrank_span_eq_card (hf.map' W.subtype (Submodule.ker_subtype W)),
          Fintype.card_fin, hW])
    have hW_eq : W1 = W2 := by rw [← hspan W1 f1 hf1 hW1, ← hspan W2 f2 hf2 hW2, hfun]
    subst hW_eq; congr 1; exact Subtype.ext (funext fun i => Subtype.ext (congrFun hfun i))
  have hnat : Fintype.card SubD * ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i) ≤ 2 ^ (d * n) := by
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun W _ => (by
        rw [← Nat.card_eq_fintype_card, card_linearIndependent_fin d, W.2]),
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    refine hle.trans ?_
    rw [← Nat.card_eq_fintype_card, card_linearIndependent_fin d, finrank_fin_zmod2 n]
    exact (Finset.prod_le_prod fun _ _ => Nat.sub_le _ _).trans <| by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  have hreal : (Fintype.card SubD : ℝ) * ∏ i ∈ Finset.range d, ((2 : ℝ) ^ d - (2 : ℝ) ^ i) ≤
      (2 : ℝ) ^ (d * n) := by
    have hcast : ((Fintype.card SubD * ∏ i ∈ Finset.range d, (2 ^ d - 2 ^ i) : ℕ) : ℝ) ≤
        ((2 ^ (d * n) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; convert hcast using 2
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (le_of_lt (Finset.mem_range.mp hi)))]
    push_cast; rfl
  have hmul : (Fintype.card SubD : ℝ) * (2 : ℝ) ^ (d * d) ≤ 4 * (2 : ℝ) ^ (d * n) := by
    linarith [mul_le_mul_of_nonneg_left (gl_card_lower_bound d)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card SubD))]
  rw [show (2 : ℝ) ^ (d * n) = (2 : ℝ) ^ (d * (n - d)) * (2 : ℝ) ^ (d * d) by
    rw [← pow_add, ← mul_add, Nat.sub_add_cancel hd]] at hmul
  rw [Nat.card_eq_fintype_card]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (d * d)]

/-! ### Section 4: Shifted-Hyperplane Single-Flip Counting and Product Moment Bounds -/
private lemma onesDotLin_surjective (n : ℕ) (hn : 1 ≤ n) : Function.Surjective (onesDotLin n) :=
  fun c => ⟨c • Pi.single ⟨0, by omega⟩ (1 : ZMod 2), by
    simp only [onesDotLin, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_smul, dotProduct_single,
      onesVec, mul_one, smul_eq_mul]⟩
private lemma card_ker_of_surjective {E F : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup F] [Module (ZMod 2) F] [Finite E]
    (L : E →ₗ[ZMod 2] F) (hL : Function.Surjective L) :
    Nat.card (LinearMap.ker L) = 2 ^ (finrank (ZMod 2) E - finrank (ZMod 2) F) := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hL, finrank_top] at hrn
  let _ : Fintype (LinearMap.ker L) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]; congr 1; omega
private lemma finrank_zeroSumHyperplane (n : ℕ) (hn : 1 ≤ n) :
    finrank (ZMod 2) (zeroSumHyperplane n) = n - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (onesDotLin n)
  rw [LinearMap.range_eq_top.mpr (onesDotLin_surjective n hn), finrank_top, Module.finrank_self,
    finrank_fin_zmod2 n] at hrn
  change finrank (ZMod 2) (LinearMap.ker (onesDotLin n)) = n - 1; omega
private lemma card_zeroSumHyperplane (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (zeroSumHyperplane n) = 2 ^ (n - 1) := by
  simpa only [zeroSumHyperplane, finrank_fin_zmod2, Module.finrank_self] using
    card_ker_of_surjective (onesDotLin n) (onesDotLin_surjective n hn)
private lemma sum_comp_surjective_linear {E F : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup F] [Module (ZMod 2) F] [Fintype E] [Fintype F]
    (L : E →ₗ[ZMod 2] F) (hL : Function.Surjective L) (g : F → ℝ) :
    ∑ x : E, g (L x) = (Nat.card (LinearMap.ker L) : ℝ) * ∑ y : F, g y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_; obtain ⟨x0, hx0⟩ := hL y
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul]; congr 1
  let e : {x : E // x ∈ Finset.univ.filter (fun x : E => L x = y)} ≃ LinearMap.ker L :=
    { toFun := fun x => ⟨x.1 + x0, by
        rw [LinearMap.mem_ker, map_add, (Finset.mem_filter.mp x.2).2, hx0, zmod2_mod_add_self]⟩
      invFun := fun z => ⟨z.1 + x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hz : L z.1 = 0 := z.2; rw [map_add, hz, zero_add, hx0]⟩⟩
      left_inv := fun x => Subtype.ext (by simp [add_assoc, zmod2_mod_add_self])
      right_inv := fun z => Subtype.ext (by simp [add_assoc, zmod2_mod_add_self]) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]
private lemma sum_ite_le_of_card_le {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    {a b : ℝ} (hab : a ≤ b) {r : ℕ} (hr : (Finset.univ.filter P).card ≤ r) :
    ∑ x : α, (if P x then b else a) ≤ (r : ℝ) * b + ((Fintype.card α : ℝ) - r) * a := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hsum : ((Finset.univ.filter fun x => P x).card : ℝ) +
      ((Finset.univ.filter fun x => ¬ P x).card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) P
  have : ((Finset.univ.filter fun x => P x).card : ℝ) ≤ r := by exact_mod_cast hr
  rw [show ((Finset.univ.filter fun x => ¬ P x).card : ℝ) =
      (Fintype.card α : ℝ) - ((Finset.univ.filter fun x => P x).card : ℝ) by linarith]; nlinarith
private lemma dotProduct_rep {n : ℕ} (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ x : Fin n → ZMod 2, ∀ y, dotProduct x y = f y := by
  refine ⟨fun i => f (Pi.single i 1), fun y => ?_⟩
  conv_rhs => rw [show y = ∑ i : Fin n, y i • Pi.single i (1 : ZMod 2) by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
  rw [map_sum]; simp only [dotProduct, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private lemma resDual_surjective {n : ℕ} (W : SubF2 n) :
    Function.Surjective (resDual W) := fun ℓ => by
  obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W; let e := Submodule.prodEquivOfIsCompl W W' hcomp
  obtain ⟨x, hx⟩ := dotProduct_rep ((ℓ.comp (LinearMap.fst (ZMod 2) W W')).comp e.symm.toLinearMap)
  refine ⟨x, LinearMap.ext fun w => ?_⟩
  have hew : e (w, 0) = w.1 := add_zero w.1
  have hsw : e.symm w.1 = (w, 0) := by rw [← hew, e.symm_apply_apply]
  change dotProduct x w.1 = ℓ w; rw [hx w.1]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsw, LinearMap.fst_apply]
private lemma finrank_dual_submodule {n : ℕ} (W : SubF2 n) :
    finrank (ZMod 2) (W →ₗ[ZMod 2] ZMod 2) = finrank (ZMod 2) W := by
  rw [← ((Module.finBasis (ZMod 2) W).constr (ZMod 2)).finrank_eq, finrank_fin_zmod2]
private lemma resDual_H0_surjective_of_notMem {n : ℕ} (W : SubF2 n) (h1 : onesVec n ∉ W) :
    Function.Surjective ((resDual W).comp (zeroSumHyperplane n).subtype) := fun ℓ => by
  have hrn := LinearMap.finrank_range_add_finrank_ker (resDual W)
  rw [LinearMap.range_eq_top.mpr (resDual_surjective W), finrank_top, finrank_dual_submodule W,
    finrank_fin_zmod2 n] at hrn
  have hW_eq : W = LinearMap.ker (resDual (LinearMap.ker (resDual W))) :=
    Submodule.eq_of_le_of_finrank_eq
      (fun w hw => LinearMap.ext fun k => by
        change dotProduct w k.1 = 0; rw [dotProduct_comm]; exact LinearMap.congr_fun k.2 ⟨w, hw⟩)
      (by
        have hrn2 := LinearMap.finrank_range_add_finrank_ker (resDual (LinearMap.ker (resDual W)))
        rw [LinearMap.range_eq_top.mpr (resDual_surjective _), finrank_top, finrank_dual_submodule,
          finrank_fin_zmod2 n] at hrn2
        have := Submodule.finrank_le W; have := finrank_fin_zmod2 n; omega)
  have hy_ex : ∃ y : LinearMap.ker (resDual W), dotProduct (onesVec n) y.1 = 1 := by
    by_contra hall; push Not at hall; apply h1; rw [hW_eq]
    exact LinearMap.ext fun k => (zmod2_eq_zero_or_one _).resolve_right (hall k)
  obtain ⟨⟨y, hyW⟩, hy1⟩ := hy_ex; obtain ⟨x, hx⟩ := resDual_surjective W ℓ
  refine ⟨⟨x + (dotProduct (onesVec n) x) • y, by
    change dotProduct (onesVec n) _ = 0
    rw [dotProduct_add, dotProduct_smul, hy1, smul_eq_mul, mul_one, zmod2_add_self]⟩,
    LinearMap.ext fun w => ?_⟩
  have hyw : dotProduct y w.1 = 0 := LinearMap.congr_fun hyW w
  change dotProduct (x + (dotProduct (onesVec n) x) • y) w.1 = ℓ w
  rw [add_dotProduct, smul_dotProduct, hyw, smul_zero, add_zero]; exact LinearMap.congr_fun hx w
/-- Step weight `a2` on rank-jump, `a0` on zero-restriction, `a1` on rank-1 restriction. -/
private noncomputable def stepWeight {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (a2 a1 a0 : ℝ) (v u : Fin n → ZMod 2) : ℝ :=
  open scoped Classical in if IsRankJump W v u then a2 else if IsZeroRes W v u then a0 else a1
/-- Single-flip shifted-hyperplane MGF factor `M_flip(W; a2, a1, a0)` (Paper B Lemma 4.7). -/
private noncomputable def flipFactor {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (a2 a1 a0 : ℝ) : ℝ :=
  let d := finrank (ZMod 2) W
  open scoped Classical in
  if onesVec n ∈ W then
    (2 * ((2 : ℝ) ^ (d - 1) - 1) ^ 2 * a2 + ((2 : ℝ) ^ (d + 1) - 3) * a1 + a0) /
      (2 : ℝ) ^ (2 * d - 1)
  else
    (((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ d - 2) * a2 + (3 * (2 : ℝ) ^ d - 3) * a1 + a0) /
      (2 : ℝ) ^ (2 * d)

private lemma card_coset_eq_le_one {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    (K : Submodule (ZMod 2) D) [Fintype K] (c y : D) :
    open scoped Classical in (Finset.univ.filter fun k : K => c + k.1 = y).card ≤ 1 := by
  classical
  exact Finset.card_le_one.mpr fun k1 h1 k2 h2 => Subtype.ext <| by
    rw [← zero_add k1.1, ← zmod2_mod_add_self c, add_assoc, (Finset.mem_filter.mp h1).2,
      ← (Finset.mem_filter.mp h2).2, ← add_assoc, zmod2_mod_add_self, zero_add]
private lemma card_coset_zero_or_eq_le_one {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    (K : Submodule (ZMod 2) D) [Fintype K] {f : D} (hfK : f ∉ K) (c : D) :
    open scoped Classical in
    (Finset.univ.filter fun k : K => c + k.1 = 0 ∨ c + k.1 = f).card ≤ 1 := by
  classical
  have hcross : ∀ a b : K, c + a.1 = 0 → c + b.1 = f → False := fun a b ha hb => hfK <| by
    rw [show f = a.1 + b.1 by
      calc f = (c + a.1) + (c + b.1) := by rw [ha, hb, zero_add]
        _ = (c + c) + (a.1 + b.1) := by abel
        _ = a.1 + b.1 := by rw [zmod2_mod_add_self, zero_add]]; exact K.add_mem a.2 b.2
  refine Finset.card_le_one.mpr fun k1 hk1 k2 hk2 => ?_
  have huniq : c + k1.1 = c + k2.1 → k1 = k2 := fun h => Subtype.ext <| by
    rw [← zero_add k1.1, ← zmod2_mod_add_self c, add_assoc, h, ← add_assoc, zmod2_mod_add_self,
      zero_add]
  exact (Finset.mem_filter.mp hk1).2.elim
    (fun h1 => (Finset.mem_filter.mp hk2).2.elim (fun h2 => huniq (h1.trans h2.symm))
      fun h2 => (hcross k1 k2 h1 h2).elim)
    (fun h1 => (Finset.mem_filter.mp hk2).2.elim (fun h2 => (hcross k2 k1 h2 h1).elim)
      fun h2 => huniq (h1.trans h2.symm))
private lemma sum_dual_coset_le {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    (K : Submodule (ZMod 2) D) [Fintype K] {a2 a1 a0 : ℝ} (ha21 : a2 ≤ a1) (ha10 : a1 ≤ a0)
    (f c : D) :
    open scoped Classical in
    ∑ k : K, (if f ≠ 0 ∧ c + k.1 ≠ 0 ∧ f ≠ c + k.1 then a2
      else if f = 0 ∧ c + k.1 = 0 then a0 else a1) ≤
      if f = 0 then a0 + ((Fintype.card K : ℝ) - 1) * a1
      else if f ∈ K then 2 * a1 + ((Fintype.card K : ℝ) - 2) * a2
      else a1 + ((Fintype.card K : ℝ) - 1) * a2 := by
  classical
  have hrew : f ≠ 0 → ∀ k : K, (if f ≠ 0 ∧ c + k.1 ≠ 0 ∧ f ≠ c + k.1 then a2
      else if f = 0 ∧ c + k.1 = 0 then a0 else a1) =
      if c + k.1 = 0 ∨ c + k.1 = f then a1 else a2 := fun hf k => by
    by_cases h0 : c + k.1 = 0 <;> by_cases h1 : c + k.1 = f <;> simp [hf, h0, h1, Ne.symm]
  split_ifs with hf hfK
  · subst hf
    rw [Finset.sum_congr rfl fun k _ => by
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, true_and]; rfl]
    simpa only [Nat.cast_one, one_mul] using
      sum_ite_le_of_card_le _ ha10 (card_coset_eq_le_one K c 0)
  · simp_rw [hrew hf]
    simpa only [Nat.cast_ofNat] using sum_ite_le_of_card_le _ ha21 (r := 2) <|
      (Finset.card_le_card (t := (Finset.univ.filter fun k : K => c + k.1 = 0) ∪
          (Finset.univ.filter fun k : K => c + k.1 = f)) fun k hk => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      ).trans ((Finset.card_union_le _ _).trans (by
        have := card_coset_eq_le_one K c 0; have := card_coset_eq_le_one K c f; omega))
  · simp_rw [hrew hf]
    simpa only [Nat.cast_one, one_mul] using
      sum_ite_le_of_card_le _ ha21 (card_coset_zero_or_eq_le_one K hfK c)
private lemma sum_prod_shifted_le {V H : Type*} [Fintype V] [Fintype H] {m : ℕ}
    (f : V → V → H → ℝ) (hf_nn : ∀ v ξ0 h, 0 ≤ f v ξ0 h)
    (ξ : (Fin m → V) → Fin m → V) (ψ : V → ℝ) (M : ℝ)
    (hψ_le : ∀ v ξ0, ∑ h : H, f v ξ0 h ≤ ψ v) (hψ_sum : ∑ v : V, ψ v = M) :
    ∑ v : Fin m → V, ∑ b : Fin m → H, ∏ j : Fin m, f (v j) (ξ v j) (b j) ≤ M ^ m := by
  calc ∑ v : Fin m → V, ∑ b : Fin m → H, ∏ j : Fin m, f (v j) (ξ v j) (b j)
      = ∑ v : Fin m → V, ∏ j : Fin m, ∑ h : H, f (v j) (ξ v j) h :=
        Finset.sum_congr rfl fun _ _ => (Fintype.prod_sum _).symm
    _ ≤ ∑ v : Fin m → V, ∏ j : Fin m, ψ (v j) := Finset.sum_le_sum fun _ _ => by
        gcongr with j _
        · exact fun _ _ => Finset.sum_nonneg fun _ _ => hf_nn _ _ _
        · exact hψ_le _ _
    _ = ∏ _j : Fin m, ∑ x : V, ψ x := (Fintype.prod_sum (fun (_ : Fin m) x => ψ x)).symm
    _ = M ^ m := by rw [hψ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private lemma single_flip_coset_total {n : ℕ} (hn : 2 ≤ n) (W : SubF2 n)
    (K : Submodule (ZMod 2) (W →ₗ[ZMod 2] ZMod 2)) (L : zeroSumHyperplane n →ₗ[ZMod 2] K)
    (hL_surj : Function.Surjective L) (hL_val : ∀ h, (L h).1 = resDual W h.1)
    {a2 a1 a0 : ℝ} (ha21 : a2 ≤ a1) (ha10 : a1 ≤ a0) :
    let _ : Fintype (zeroSumHyperplane n) := Fintype.ofFinite _
    let d := finrank (ZMod 2) W; let k := finrank (ZMod 2) K
    ∃ ψ : (Fin n → ZMod 2) → ℝ,
      (∀ v ξ0, ∑ h : zeroSumHyperplane n, stepWeight W a2 a1 a0 v (ξ0 + h.1) ≤ ψ v) ∧
      ∑ v : Fin n → ZMod 2, ψ v = (2 : ℝ) ^ (2 * n - 1) *
        ((((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ d - 2) * a2 +
          ((2 : ℝ) ^ d + 2 * (2 : ℝ) ^ k - 3) * a1 + a0) / (2 : ℝ) ^ (d + k)) := by
  intro instH; classical
  let D := W →ₗ[ZMod 2] ZMod 2
  have : Finite D := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype D := Fintype.ofFinite D; let _ : Fintype K := Fintype.ofFinite K
  set d := finrank (ZMod 2) W; set k := finrank (ZMod 2) K
  have hdn : d ≤ n := by have := Submodule.finrank_le W; have := finrank_fin_zmod2 n; omega
  have hkn1 : k ≤ n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top,
      finrank_zeroSumHyperplane n (by omega)] at hrn; change k + _ = n - 1 at hrn; omega
  have hcardD : Fintype.card D = 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, finrank_dual_submodule W]
  have hcardK : Fintype.card K = 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  let gK : D → ℝ := fun ℓ =>
    if ℓ = 0 then a0 + ((2 : ℝ) ^ k - 1) * a1
    else if ℓ ∈ K then 2 * a1 + ((2 : ℝ) ^ k - 2) * a2 else a1 + ((2 : ℝ) ^ k - 1) * a2
  refine ⟨fun v => (2 : ℝ) ^ (n - 1 - k) * gK (resDual W v), fun v ξ0 => ?_, ?_⟩
  · let fk : K → ℝ := fun x =>
      if resDual W v ≠ 0 ∧ resDual W ξ0 + x.1 ≠ 0 ∧ resDual W v ≠ resDual W ξ0 + x.1 then a2
      else if resDual W v = 0 ∧ resDual W ξ0 + x.1 = 0 then a0 else a1
    rw [Finset.sum_congr rfl fun h _ => show stepWeight W a2 a1 a0 v (ξ0 + h.1) = fk (L h) by
        simp only [stepWeight, IsRankJump, IsZeroRes, map_add, fk, hL_val],
      sum_comp_surjective_linear L hL_surj fk, card_ker_of_surjective L hL_surj,
      finrank_zeroSumHyperplane n (by omega)]; push_cast
    have hbd := sum_dual_coset_le K ha21 ha10 (resDual W v) (resDual W ξ0)
    rw [hcardK] at hbd; push_cast at hbd; exact mul_le_mul_of_nonneg_left hbd (by positivity)
  · rw [← Finset.mul_sum, sum_comp_surjective_linear (resDual W) (resDual_surjective W) gK,
      card_ker_of_surjective (resDual W) (resDual_surjective W), finrank_fin_zmod2,
      finrank_dual_submodule]; push_cast
    rw [show ∑ ℓ : D, gK ℓ = ((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ d - 2) * a2 +
          ((2 : ℝ) ^ d + 2 * (2 : ℝ) ^ k - 3) * a1 + a0 by
        rw [Finset.sum_congr rfl fun ℓ _ => show gK ℓ = (a1 + ((2 : ℝ) ^ k - 1) * a2) +
              (if ℓ ∈ K then a1 - a2 else 0) +
              (if ℓ = 0 then a0 - a1 + ((2 : ℝ) ^ k - 2) * (a1 - a2) else 0) by
            simp only [gK]; split_ifs with h0 hK <;>
              first | exact (hK (h0 ▸ K.zero_mem)).elim | ring,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          hcardD, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
          nsmul_eq_mul, show (Finset.univ.filter fun ℓ : D => ℓ ∈ K).card = 2 ^ k by
            rw [← Fintype.card_subtype, hcardK]]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; push_cast; ring,
      ← mul_assoc, show (2 : ℝ) ^ (n - 1 - k) * (2 : ℝ) ^ (n - d) =
        (2 : ℝ) ^ (2 * n - 1) / (2 : ℝ) ^ (d + k) by
        rw [eq_div_iff (by positivity), ← pow_add, ← pow_add]; congr 1; omega,
      div_mul_eq_mul_div, mul_div_assoc]
/-- Paper B Lemma 4.7: shifted-hyperplane product moment bound on `(F_2^n)^m × (H0 n)^m`. -/
private theorem shifted_hyperplane_product_moment_bound {n m : ℕ} (hn : 2 ≤ n)
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (hd : 2 ≤ finrank (ZMod 2) W)
    {a2 a1 a0 : ℝ} (ha2 : 0 ≤ a2) (ha21 : a2 ≤ a1) (ha10 : a1 ≤ a0)
    (ξ : (Fin m → Fin n → ZMod 2) → Fin m → Fin n → ZMod 2) :
    let _ : Fintype (zeroSumHyperplane n) := Fintype.ofFinite _
    ∑ v : Fin m → Fin n → ZMod 2, ∑ b : Fin m → zeroSumHyperplane n,
        ∏ j : Fin m, stepWeight W a2 a1 a0 (v j) (ξ v j + (b j).1) ≤
      ((2 : ℝ) ^ (2 * n - 1) * flipFactor W a2 a1 a0) ^ m := by
  intro instH
  let V := Fin n → ZMod 2; let D := W →ₗ[ZMod 2] ZMod 2; set d := finrank (ZMod 2) W
  let hRes : zeroSumHyperplane n →ₗ[ZMod 2] D := (resDual W).comp (zeroSumHyperplane n).subtype
  obtain ⟨ψ, hψ_le, hψ_sum⟩ : ∃ ψ : V → ℝ, (∀ v ξ0 : V,
      ∑ h : zeroSumHyperplane n, stepWeight W a2 a1 a0 v (ξ0 + h.1) ≤ ψ v) ∧
      ∑ v : V, ψ v = (2 : ℝ) ^ (2 * n - 1) * flipFactor W a2 a1 a0 := by
    classical
    by_cases h1W : onesVec n ∈ W
    · let eval1 : D →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun ℓ => ℓ ⟨onesVec n, h1W⟩, map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have h0n : 0 < n := by omega
      have hK1_dim : finrank (ZMod 2) (LinearMap.ker eval1) = d - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker eval1
        rw [LinearMap.range_eq_top.mpr (fun c => ⟨resDual W (c • Pi.single ⟨0, h0n⟩ 1), by
            change dotProduct (c • Pi.single ⟨0, h0n⟩ (1 : ZMod 2)) (onesVec n) = c
            simp only [smul_dotProduct, single_dotProduct, onesVec, smul_eq_mul, mul_one]⟩),
          finrank_top, Module.finrank_self, finrank_dual_submodule W] at hrn; omega
      let L := hRes.codRestrict (LinearMap.ker eval1) fun h => by
        change dotProduct h.1 (onesVec n) = 0; rw [dotProduct_comm]; exact h.2
      have hL_surj : Function.Surjective L := fun ⟨ℓ, hℓ⟩ => by
        obtain ⟨x, hx⟩ := resDual_surjective W ℓ; refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
        change dotProduct (onesVec n) x = 0
        rw [dotProduct_comm]; exact (LinearMap.congr_fun hx ⟨onesVec n, h1W⟩).trans hℓ
      obtain ⟨ψ, hle, hsum⟩ := single_flip_coset_total hn W _ L hL_surj (fun _ => rfl) ha21 ha10
      refine ⟨ψ, hle, hsum.trans ?_⟩
      rw [hK1_dim]; unfold flipFactor; simp only [h1W, ↓reduceIte, d]
      rw [show d + (d - 1) = 2 * d - 1 by omega,
        show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ, mul_comm],
        show (2 : ℝ) ^ (d + 1) = 4 * (2 : ℝ) ^ (d - 1) by
          rw [show d + 1 = (d - 1) + 2 by omega, pow_add]; ring]; ring
    · let L := hRes.codRestrict ⊤ fun _ => Submodule.mem_top
      have hL_surj : Function.Surjective L := fun ⟨ℓ, _⟩ => by
        obtain ⟨h, hh⟩ := resDual_H0_surjective_of_notMem W h1W ℓ; exact ⟨h, Subtype.ext hh⟩
      obtain ⟨ψ, hle, hsum⟩ := single_flip_coset_total hn W ⊤ L hL_surj (fun _ => rfl) ha21 ha10
      refine ⟨ψ, hle, hsum.trans ?_⟩
      rw [finrank_top, finrank_dual_submodule W]; unfold flipFactor
      simp only [h1W, ↓reduceIte, d, show d + d = 2 * d by omega]; ring
  exact @sum_prod_shifted_le V (zeroSumHyperplane n) _ instH m
    (fun v ξ0 h => stepWeight W a2 a1 a0 v (ξ0 + h.1))
    (fun _ _ _ => by unfold stepWeight; split_ifs <;> linarith) ξ
    ψ ((2 : ℝ) ^ (2 * n - 1) * flipFactor W a2 a1 a0) hψ_le hψ_sum
/-- Ejection predicate for a single flip `(v, u)`: `v · 1 = 1 ∧ u ≠ 0 ∧ u ≠ v`. -/
private def IsEject {n : ℕ} (v u : Fin n → ZMod 2) : Prop :=
  dotProduct v (onesVec n) = 1 ∧ u ≠ 0 ∧ u ≠ v
private lemma ejection_product_moment_bound {n m : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ξ : (Fin m → Fin n → ZMod 2) → Fin m → Fin n → ZMod 2) :
    let _ : Fintype (zeroSumHyperplane n) := Fintype.ofFinite _
    ∑ v : Fin m → Fin n → ZMod 2, ∑ b : Fin m → zeroSumHyperplane n,
        ∏ j : Fin m, (open scoped Classical in
          if IsEject (v j) (ξ v j + (b j).1) then θ else (1 : ℝ)) ≤
      ((2 : ℝ) ^ (2 * n - 1) * (3 / 4 + (1 / 4) * θ)) ^ m := by
  intro instH; let V := Fin n → ZMod 2
  have hcardH0 : Fintype.card (zeroSumHyperplane n) = 2 ^ (n - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact card_zeroSumHyperplane n (by omega)
  have h2leH0 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast (Nat.le_self_pow (by omega) 2 : 2 ≤ 2 ^ (n - 1))
  let gz : ZMod 2 → ℝ := fun z =>
    if z = 1 then (2 : ℝ) ^ (n - 1) * (1 / 2 + (1 / 2) * θ) else (2 : ℝ) ^ (n - 1)
  refine @sum_prod_shifted_le V (zeroSumHyperplane n) _ instH m
    (fun v ξ0 h => open scoped Classical in if IsEject v (ξ0 + h.1) then θ else (1 : ℝ))
    (fun _ _ _ => by split_ifs <;> linarith) ξ (fun v => gz (onesDotLin n v))
    ((2 : ℝ) ^ (2 * n - 1) * (3 / 4 + (1 / 4) * θ)) (fun v ξ0 => ?_) ?_
  · classical
    have hv_eq : onesDotLin n v = dotProduct v (onesVec n) := dotProduct_comm (onesVec n) v
    by_cases hv1 : dotProduct v (onesVec n) = 1
    · simp only [gz, hv_eq, hv1, ↓reduceIte]
      rw [Finset.sum_congr rfl fun h _ => show (if IsEject v (ξ0 + h.1) then θ else (1 : ℝ)) =
          if ξ0 + h.1 = 0 ∨ ξ0 + h.1 = v then (1 : ℝ) else θ by
        unfold IsEject; by_cases h0 : ξ0 + h.1 = 0 <;> by_cases hv : ξ0 + h.1 = v <;>
          simp [hv1, h0, hv]]
      have hv_not : v ∉ zeroSumHyperplane n := fun hmem => by
        change dotProduct (onesVec n) v = 0 at hmem
        rw [dotProduct_comm, hv1] at hmem; exact absurd hmem (by decide)
      have hbd := sum_ite_le_of_card_le (fun h : zeroSumHyperplane n => ξ0 + h.1 = 0 ∨ ξ0 + h.1 = v)
        hθ1 (by convert card_coset_zero_or_eq_le_one (zeroSumHyperplane n) hv_not ξ0)
      rw [hcardH0] at hbd; push_cast at hbd; nlinarith
    · simp only [gz, hv_eq, hv1, ↓reduceIte]
      rw [Finset.sum_congr rfl fun h _ => show (if IsEject v (ξ0 + h.1) then θ else (1 : ℝ)) = 1 by
        simp [IsEject, hv1], Finset.sum_const, Finset.card_univ, hcardH0, nsmul_eq_mul, mul_one]
      push_cast; rfl
  · classical
    rw [sum_comp_surjective_linear (onesDotLin n) (onesDotLin_surjective n (by omega)) gz,
      show Nat.card (LinearMap.ker (onesDotLin n)) = 2 ^ (n - 1) from
        card_zeroSumHyperplane n (by omega),
      show ∑ z : ZMod 2, gz z = (2 : ℝ) ^ (n - 1) * (3 / 2 + (1 / 2) * θ) by
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
          Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
        simp only [gz, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]; ring,
      ← mul_assoc, show ((2 ^ (n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (2 * n - 1) / 2 by
        push_cast; rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_add, ← pow_succ]
        congr 1; omega]; ring

/-! ### Section 5: Finite Markov and Exponential-Moment Union Bound Across All Subspaces -/
/-- Number of flips `j : Fin m` producing a rank jump on subspace `W`. -/
private noncomputable def jumpCount {n m : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v u : Fin m → Fin n → ZMod 2) : ℕ :=
  open scoped Classical in (Finset.univ.filter fun j : Fin m => IsRankJump W (v j) (u j)).card
/-- Number of flips `j : Fin m` vanishing identically on subspace `W`. -/
private noncomputable def zeroCount {n m : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v u : Fin m → Fin n → ZMod 2) : ℕ :=
  open scoped Classical in (Finset.univ.filter fun j : Fin m => IsZeroRes W (v j) (u j)).card
/-- Number of flips `j : Fin m` satisfying the `1`-ejection condition. -/
private noncomputable def ejectCount {n m : ℕ} (v u : Fin m → Fin n → ZMod 2) : ℕ :=
  open scoped Classical in (Finset.univ.filter fun j : Fin m => IsEject (v j) (u j)).card
/-- Regularity predicate guaranteeing constant survival across all `C0 ∈ Alt_{2g}(ZMod 2)`. -/
private def GoodFlipTuple (g : ℕ) (v u : Fin (7 * g) → Fin (2 * g) → ZMod 2) : Prop :=
  (∀ W : Submodule (ZMod 2) (Fin (2 * g) → ZMod 2),
      finrank (ZMod 2) W = 2 → onesVec (2 * g) ∉ W → 7 * g ≤ 192 * jumpCount W v u) ∧
  g ≤ 3 * ejectCount v u ∧
  (∀ s ∈ Finset.Icc 2 g, ∀ W : Submodule (ZMod 2) (Fin (2 * g) → ZMod 2),
      finrank (ZMod 2) W = 2 * s → g + 3 * zeroCount W v u ≤ 3 * jumpCount W v u)

private lemma prod_stepWeight_eq {n m : ℕ} (W : SubF2 n) (a2 a0 : ℝ)
    (v u : Fin m → Fin n → ZMod 2) :
    ∏ j : Fin m, stepWeight W a2 1 a0 (v j) (u j) =
      a2 ^ jumpCount W v u * a0 ^ zeroCount W v u := by
  classical
  rw [Finset.prod_congr rfl fun j _ => (show stepWeight W a2 1 a0 (v j) (u j) =
        (if IsRankJump W (v j) (u j) then a2 else 1) *
          (if IsZeroRes W (v j) (u j) then a0 else 1) by
      unfold stepWeight; split_ifs with h1 h2 <;> first | exact (h1.1 h2.1).elim | ring),
    Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    Finset.prod_const, Finset.prod_const, one_pow, one_pow, mul_one, mul_one]; rfl
private lemma prod_ejectWeight_eq {n m : ℕ} (θ : ℝ) (v u : Fin m → Fin n → ZMod 2) :
    open scoped Classical in
    ∏ j : Fin m, (if IsEject (v j) (u j) then θ else (1 : ℝ)) = θ ^ ejectCount v u := by
  classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
private lemma card_filter_le_sum_of_one_le {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P]
    (Φ : Ω → ℝ) (hnn : ∀ ω, 0 ≤ Φ ω) (hge : ∀ ω, P ω → 1 ≤ Φ ω) :
    ((Finset.univ.filter P).card : ℝ) ≤ ∑ ω : Ω, Φ ω :=
  ((by simp : ((Finset.univ.filter P).card : ℝ) = ∑ _ω ∈ Finset.univ.filter P, (1 : ℝ)).trans_le
    (Finset.sum_le_sum fun ω hω => hge ω (Finset.mem_filter.mp hω).2)).trans
    (Finset.sum_le_univ_sum_of_nonneg hnn)
private lemma card_filter_exists_le_sum {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (P : ι → Ω → Prop) [DecidablePred fun ω => ∃ i, P i ω] [∀ i, DecidablePred (P i)] :
    ((Finset.univ.filter fun ω => ∃ i : ι, P i ω).card : ℝ) ≤
      ∑ i : ι, ((Finset.univ.filter fun ω => P i ω).card : ℝ) := by
  classical
  exact_mod_cast (Finset.card_le_card (t := Finset.univ.biUnion fun i : ι =>
      Finset.univ.filter fun ω => P i ω) fun ω hω => by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).trans
    Finset.card_biUnion_le
private lemma pow_seven_mul_eq (a b : ℝ) (g : ℕ) : a ^ g * b ^ (7 * g) = (a * b ^ 7) ^ g := by
  rw [pow_mul, ← mul_pow]
private abbrev ΩShifted (g : ℕ) :=
  (Fin (7 * g) → Fin (2 * g) → ZMod 2) × (Fin (7 * g) → zeroSumHyperplane (2 * g))
private lemma card_omega_shifted (g : ℕ) (hg : 1 ≤ g) [Fintype (zeroSumHyperplane (2 * g))] :
    (Fintype.card (ΩShifted g) : ℝ) = ((2 : ℝ) ^ (4 * g - 1)) ^ (7 * g) := by
  have hH : Fintype.card (zeroSumHyperplane (2 * g)) = 2 ^ (2 * g - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact card_zeroSumHyperplane (2 * g) (by omega)
  exact_mod_cast (show Fintype.card (ΩShifted g) = (2 ^ (4 * g - 1)) ^ (7 * g) by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, hH, ← mul_pow,
      ← pow_add]; congr 2; omega)
private lemma flipFactor_nonneg {n : ℕ} (W : SubF2 n) (hd : 2 ≤ finrank (ZMod 2) W) {a2 a0 : ℝ}
    (ha2 : 0 ≤ a2) (ha0 : 0 ≤ a0) : 0 ≤ flipFactor W a2 1 a0 := by
  set d := finrank (ZMod 2) W
  have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hd : 2 ^ 2 ≤ 2 ^ d)
  have h3 : (8 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 3 ≤ 2 ^ (d + 1))
  unfold flipFactor; split_ifs
  · exact div_nonneg (by nlinarith [sq_nonneg ((2 : ℝ) ^ (d - 1) - 1)]) (by positivity)
  · have hm : (0 : ℝ) ≤ ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ d - 2) :=
      mul_nonneg (by linarith) (by linarith)
    exact div_nonneg (by nlinarith) (by positivity)
private lemma flipFactor_general_le {n : ℕ} (W : SubF2 n) (hd : 2 ≤ finrank (ZMod 2) W) :
    let d := finrank (ZMod 2) W
    flipFactor W (((2 : ℝ) ^ (d - 1))⁻¹) 1 ((2 : ℝ) ^ (d - 1)) ≤ 7 / (2 : ℝ) ^ d := by
  set d := finrank (ZMod 2) W
  have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ, mul_comm]
  have h2dp1 : (2 : ℝ) ^ (d + 1) = 4 * (2 : ℝ) ^ (d - 1) := by
    rw [show d + 1 = (d - 1) + 2 by omega, pow_add]; ring
  have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
  unfold flipFactor; split_ifs
  · rw [div_le_div_iff₀ (by positivity) (by positivity),
      show (2 : ℝ) ^ (2 * d - 1) = (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ d by
        rw [← pow_add]; congr 1; omega, h2dp1]
    have : 2 * ((2 : ℝ) ^ (d - 1) - 1) ^ 2 * ((2 : ℝ) ^ (d - 1))⁻¹ ≤ 2 * (2 : ℝ) ^ (d - 1) :=
      (by gcongr; nlinarith : _ ≤ 2 * ((2 : ℝ) ^ (d - 1)) ^ 2 * ((2 : ℝ) ^ (d - 1))⁻¹).trans
        (by field_simp; rfl)
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity),
      show (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d by rw [← pow_add]; congr 1; omega]
    have : ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ d - 2) * ((2 : ℝ) ^ (d - 1))⁻¹ ≤ 2 * (2 : ℝ) ^ d :=
      (by gcongr <;> linarith : _ ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ d * ((2 : ℝ) ^ (d - 1))⁻¹).trans
        (by rw [h2d]; field_simp; rfl)
    nlinarith
private lemma sum_inv_two_pow_Icc_three_le (g : ℕ) :
    ∑ s ∈ Finset.Icc 3 g, (1 / 2 : ℝ) ^ s ≤ 1 / 4 := by
  have hstrong : ∀ k : ℕ, ∑ s ∈ Finset.Icc 3 (k + 3), (1 / 2 : ℝ) ^ s =
      1 / 4 - (1 / 2 : ℝ) ^ (k + 3) := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show Finset.Icc 3 (k + 1 + 3) = insert (k + 4) (Finset.Icc 3 (k + 3)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      linarith [show (1 / 2 : ℝ) ^ (k + 3) = 2 * (1 / 2 : ℝ) ^ (k + 4) by rw [pow_succ]; ring]
  by_cases hg : g < 3
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · rw [show g = (g - 3) + 3 by omega, hstrong (g - 3)]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (g - 3 + 3)]
private lemma bad_subspaces_moment_bound {g d : ℕ} (hg : 1 ≤ g) (hd2 : 2 ≤ d) (hdg : d ≤ 2 * g)
    (ξ : (Fin (7 * g) → Fin (2 * g) → ZMod 2) → Fin (7 * g) → Fin (2 * g) → ZMod 2)
    (PW : SubF2 (2 * g) → Prop) (Q : SubF2 (2 * g) → ΩShifted g → Prop)
    [DecidablePred fun ω => ∃ W : SubF2 (2 * g), finrank (ZMod 2) W = d ∧ PW W ∧ Q W ω]
    {c a2 a0 B : ℝ} (hc : 0 ≤ c) (ha2_nn : 0 ≤ a2) (ha2_le : a2 ≤ 1) (ha0_ge : 1 ≤ a0)
    (hB_nn : 0 ≤ B) (hff : ∀ W : SubF2 (2 * g), finrank (ZMod 2) W = d → PW W →
      flipFactor W a2 1 a0 ≤ B)
    (hQ : ∀ (W : SubF2 (2 * g)) ω, finrank (ZMod 2) W = d → PW W → Q W ω →
      1 ≤ c * (a2 ^ jumpCount W ω.1 (fun j => ξ ω.1 j + (ω.2 j).1) *
        a0 ^ zeroCount W ω.1 (fun j => ξ ω.1 j + (ω.2 j).1))) :
    let _ : Fintype (zeroSumHyperplane (2 * g)) := Fintype.ofFinite _
    ((Finset.univ.filter fun ω : ΩShifted g =>
        ∃ W : SubF2 (2 * g), finrank (ZMod 2) W = d ∧ PW W ∧ Q W ω).card : ℝ) ≤
      (4 / (2 : ℝ) ^ (d * d)) * ((2 : ℝ) ^ (2 * d)) ^ g * (c * B ^ (7 * g)) *
        (Fintype.card (ΩShifted g) : ℝ) := by
  intro instH; have : Finite (SubF2 (2 * g)) := finite_submodule_fin_zmod2 (2 * g)
  let _ : Fintype (SubF2 (2 * g)) := Fintype.ofFinite _
  let SubD := {W : SubF2 (2 * g) // finrank (ZMod 2) W = d}
  open scoped Classical in
  have hperW : ∀ W : SubD, ((Finset.univ.filter fun ω : ΩShifted g => PW W.1 ∧ Q W.1 ω).card : ℝ) ≤
      c * B ^ (7 * g) * (Fintype.card (ΩShifted g) : ℝ) := fun W => by
    by_cases hPW : PW W.1
    · have hW2 : 2 ≤ finrank (ZMod 2) W.1 := by
        rw [show finrank (ZMod 2) W.1 = d from W.2]; exact hd2
      have hff_nn := flipFactor_nonneg W.1 hW2 ha2_nn (a0 := a0) (by linarith)
      have hff_le := hff W.1 W.2 hPW
      calc ((Finset.univ.filter fun ω : ΩShifted g => PW W.1 ∧ Q W.1 ω).card : ℝ)
          ≤ ∑ ω : ΩShifted g, c * ∏ j : Fin (7 * g),
              stepWeight W.1 a2 1 a0 (ω.1 j) (ξ ω.1 j + (ω.2 j).1) :=
            card_filter_le_sum_of_one_le _ _ (fun ω => by rw [prod_stepWeight_eq]; positivity)
              (fun ω hω => by rw [prod_stepWeight_eq]; exact hQ W.1 ω W.2 hPW hω.2)
        _ ≤ c * ((2 : ℝ) ^ (2 * (2 * g) - 1) * flipFactor W.1 a2 1 a0) ^ (7 * g) := by
            rw [← Finset.mul_sum, Fintype.sum_prod_type]
            exact mul_le_mul_of_nonneg_left
              (shifted_hyperplane_product_moment_bound (by omega) W.1 hW2 ha2_nn ha2_le ha0_ge ξ) hc
        _ ≤ c * B ^ (7 * g) * (Fintype.card (ΩShifted g) : ℝ) := by
            rw [show 2 * (2 * g) - 1 = 4 * g - 1 by omega, card_omega_shifted g hg, mul_pow]
            calc c * (((2 : ℝ) ^ (4 * g - 1)) ^ (7 * g) * (flipFactor W.1 a2 1 a0) ^ (7 * g))
                ≤ c * (((2 : ℝ) ^ (4 * g - 1)) ^ (7 * g) * B ^ (7 * g)) := by gcongr
              _ = _ := by ring
    · rw [show (Finset.univ.filter fun ω : ΩShifted g => PW W.1 ∧ Q W.1 ω) = ∅ from
        Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hPW (Finset.mem_filter.mp h).2.1,
        Finset.card_empty, Nat.cast_zero]; positivity
  have hcard_W : (Fintype.card SubD : ℝ) ≤ (4 / (2 : ℝ) ^ (d * d)) * ((2 : ℝ) ^ (2 * d)) ^ g := by
    have hgr := card_submodules_finrank_eq_le (2 * g) d hdg
    rw [Nat.card_eq_fintype_card, show (4 : ℝ) * (2 : ℝ) ^ (d * (2 * g - d)) =
        (4 / (2 : ℝ) ^ (d * d)) * ((2 : ℝ) ^ (2 * d)) ^ g by
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← pow_mul, mul_assoc, ← pow_add,
        show d * (2 * g - d) + d * d = 2 * d * g by
          rw [← mul_add, Nat.sub_add_cancel hdg]; ring]] at hgr; exact hgr
  open scoped Classical in
  have hsub : ((Finset.univ.filter fun ω : ΩShifted g =>
      ∃ W : SubF2 (2 * g), finrank (ZMod 2) W = d ∧ PW W ∧ Q W ω).card : ℝ) ≤
      ((Finset.univ.filter fun ω : ΩShifted g => ∃ W : SubD, PW W.1 ∧ Q W.1 ω).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun ω hω => by
      obtain ⟨W, hWd, hPW, hQW⟩ := (Finset.mem_filter.mp hω).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨W, hWd⟩, hPW, hQW⟩
  open scoped Classical in
  exact (hsub.trans ((card_filter_exists_le_sum _).trans (Finset.sum_le_sum fun W _ => hperW W))
    ).trans <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard_W (by positivity)).trans_eq (by ring)
/-- **EXPONENTIAL-MOMENT UNION BOUND OVER ALL `2s`-SUBSPACES (ALL `g ≥ 1`, `C = 7`):**
At least `1 - (4 / 5) ^ (g + 1)` of `(v, b) ∈ (F_2^{2g})^{7g} × (H0 (2g))^{7g}` satisfy
`GoodFlipTuple g v (fun j => ξ v j + (b j).1)`. -/
private theorem card_goodFlipTuple_shifted_hyperplane {g : ℕ} (hg : 1 ≤ g)
    (ξ : (Fin (7 * g) → Fin (2 * g) → ZMod 2) → Fin (7 * g) → Fin (2 * g) → ZMod 2) :
    let _ : Fintype (zeroSumHyperplane (2 * g)) := Fintype.ofFinite _
    let Ω := (Fin (7 * g) → Fin (2 * g) → ZMod 2) × (Fin (7 * g) → zeroSumHyperplane (2 * g))
    open scoped Classical in
    (1 - (4 / 5 : ℝ) ^ (g + 1)) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter fun ω : Ω =>
        GoodFlipTuple g ω.1 (fun j => ξ ω.1 j + (ω.2 j).1)).card : ℝ) := by
  intro instH
  classical
  let Ω := ΩShifted g
  let uOf : Ω → Fin (7 * g) → Fin (2 * g) → ZMod 2 := fun ω j => ξ ω.1 j + (ω.2 j).1
  let P2 : SubF2 (2 * g) → Ω → Prop := fun W ω =>
    3 * jumpCount W ω.1 (uOf ω) < g + 3 * zeroCount W ω.1 (uOf ω)
  let Bad1 := Finset.univ.filter fun ω : Ω => ∃ W : SubF2 (2 * g),
    finrank (ZMod 2) W = 2 ∧ onesVec (2 * g) ∉ W ∧ 192 * jumpCount W ω.1 (uOf ω) < 7 * g
  have hBad1 : (Bad1.card : ℝ) ≤ (1 / 4 : ℝ) * (4 / 5 : ℝ) ^ g * (Fintype.card Ω : ℝ) := by
    let r : ℝ := 33 / 32; let θ : ℝ := (r⁻¹) ^ 192
    have hθ_le : θ ≤ 1 / 64 := by
      rw [show θ = (r ^ 192)⁻¹ from inv_pow r 192, one_div]
      exact inv_anti₀ (by norm_num) <| (show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num).trans_le <|
        (pow_le_pow_left₀ (by norm_num) (by norm_num [r] : (2 : ℝ) ≤ r ^ 32) 6).trans
          (by rw [← pow_mul])
    refine (bad_subspaces_moment_bound hg (d := 2) le_rfl (by omega) ξ
      (fun W => onesVec (2 * g) ∉ W) (fun W ω => 192 * jumpCount W ω.1 (uOf ω) < 7 * g)
      (c := r ^ (7 * g)) (a2 := θ) (a0 := 1) (B := 323 / 512) (by positivity) (by positivity)
      (hθ_le.trans (by norm_num)) le_rfl (by norm_num)
      (fun W hW2 h1W => by
        unfold flipFactor; rw [hW2]; simp only [h1W, ↓reduceIte]
        linarith [show (((2 : ℝ) ^ 2 - 1) * ((2 : ℝ) ^ 2 - 2) * θ + (3 * (2 : ℝ) ^ 2 - 3) * 1 + 1) /
            (2 : ℝ) ^ (2 * 2) = 5 / 8 + 3 / 8 * θ by ring])
      (fun W ω _ _ hω => by
        rw [one_pow, mul_one, show θ ^ jumpCount W ω.1 (uOf ω) =
          (r ^ (192 * jumpCount W ω.1 (uOf ω)))⁻¹ by simp only [θ, inv_pow, ← pow_mul],
          ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num [r]) (le_of_lt hω))).trans ?_
    calc _ = (1 / 4 : ℝ) * (16 * (r * (323 / 512 : ℝ)) ^ 7) ^ g * (Fintype.card Ω : ℝ) := by
          rw [← mul_pow, ← pow_seven_mul_eq, show (4 : ℝ) / (2 : ℝ) ^ (2 * 2) = 1 / 4 by norm_num,
            show (2 : ℝ) ^ (2 * 2) = 16 by norm_num]; ring
      _ ≤ _ := by gcongr; norm_num [r]
  let BadEj := Finset.univ.filter fun ω : Ω => 3 * ejectCount ω.1 (uOf ω) < g
  have hBadEj : (BadEj.card : ℝ) ≤ (2 / 5 : ℝ) ^ g * (Fintype.card Ω : ℝ) := by
    calc (BadEj.card : ℝ)
        ≤ ∑ ω : Ω, (2 : ℝ) ^ g * ∏ j : Fin (7 * g),
            (if IsEject (ω.1 j) (uOf ω j) then (1 / 8 : ℝ) else 1) :=
          card_filter_le_sum_of_one_le _ _ (fun ω => by rw [prod_ejectWeight_eq]; positivity)
            (fun ω hω => by
              rw [prod_ejectWeight_eq, show (1 / 8 : ℝ) ^ ejectCount ω.1 (uOf ω) =
                ((2 : ℝ) ^ (3 * ejectCount ω.1 (uOf ω)))⁻¹ by
                  rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, inv_pow, ← pow_mul],
                ← div_eq_mul_inv, one_le_div (by positivity)]
              exact pow_le_pow_right₀ (by norm_num) (le_of_lt hω))
      _ ≤ (2 : ℝ) ^ g * ((2 : ℝ) ^ (2 * (2 * g) - 1) * (25 / 32 : ℝ)) ^ (7 * g) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type,
            show (25 / 32 : ℝ) = 3 / 4 + 1 / 4 * (1 / 8) by norm_num]
          exact mul_le_mul_of_nonneg_left
            (ejection_product_moment_bound (by omega) (by norm_num) (by norm_num) ξ) (by positivity)
      _ ≤ (2 / 5 : ℝ) ^ g * (Fintype.card Ω : ℝ) := by
          rw [show 2 * (2 * g) - 1 = 4 * g - 1 by omega, card_omega_shifted g hg, mul_pow]
          calc _ = (2 * (25 / 32 : ℝ) ^ 7) ^ g * ((2 : ℝ) ^ (4 * g - 1)) ^ (7 * g) := by
                rw [← pow_seven_mul_eq]; ring
            _ ≤ _ := by gcongr; norm_num
  let Bad2 := Finset.univ.filter fun ω : Ω =>
    ∃ W : SubF2 (2 * g), finrank (ZMod 2) W = 4 ∧ True ∧ P2 W ω
  have hBad2 : (Bad2.card : ℝ) ≤ (1 / 16384 : ℝ) * (4 / 5 : ℝ) ^ g * (Fintype.card Ω : ℝ) := by
    by_cases hg2 : g < 2
    · rw [show Bad2 = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun ω hω => by
        obtain ⟨W, hW, _, _⟩ := (Finset.mem_filter.mp hω).2
        have : finrank (ZMod 2) W ≤ 2 * g := by
          simpa only [finrank_fin_zmod2] using Submodule.finrank_le W
        omega, Finset.card_empty, Nat.cast_zero]; positivity
    · refine (bad_subspaces_moment_bound hg (d := 4) (by norm_num) (by omega) ξ (fun _ => True) P2
        (c := (2 : ℝ) ^ g) (a2 := 1 / 8) (a0 := 8) (B := 197 / 512) (by positivity) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (fun W hW4 _ => by unfold flipFactor; rw [hW4]; split_ifs <;> norm_num)
        (fun W ω _ _ hω => by
          rw [show (2 : ℝ) ^ g * ((1 / 8 : ℝ) ^ jumpCount W ω.1 (uOf ω) *
              (8 : ℝ) ^ zeroCount W ω.1 (uOf ω)) = (2 : ℝ) ^ (g + 3 * zeroCount W ω.1 (uOf ω)) /
                (2 : ℝ) ^ (3 * jumpCount W ω.1 (uOf ω)) by
            rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num,
              show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, inv_pow, ← pow_mul, ← pow_mul, pow_add,
              div_eq_mul_inv]; ring, one_le_div (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) (le_of_lt hω))).trans ?_
      calc _ = (1 / 16384 : ℝ) * (256 * (2 * (197 / 512 : ℝ) ^ 7)) ^ g * (Fintype.card Ω : ℝ) := by
            rw [pow_seven_mul_eq, show (4 : ℝ) / (2 : ℝ) ^ (4 * 4) = 1 / 16384 by norm_num,
              show (2 : ℝ) ^ (2 * 4) = 256 by norm_num, mul_pow 256]; ring
        _ ≤ _ := by gcongr; norm_num
  let BadHi := Finset.univ.filter fun ω : Ω =>
    ∃ s : {s : ℕ // s ∈ Finset.Icc 3 g}, ∃ W : SubF2 (2 * g),
      finrank (ZMod 2) W = 2 * s.1 ∧ True ∧ P2 W ω
  have hBadHi : (BadHi.card : ℝ) ≤ (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ g * (Fintype.card Ω : ℝ) := by
    have hper_s : ∀ s : {s : ℕ // s ∈ Finset.Icc 3 g},
        ((Finset.univ.filter fun ω : Ω => ∃ W : SubF2 (2 * g),
            finrank (ZMod 2) W = 2 * s.1 ∧ True ∧ P2 W ω).card : ℝ) ≤
          (1 / 2 : ℝ) ^ s.1 * (1 / 16 : ℝ) ^ g * (Fintype.card Ω : ℝ) := fun s => by
      have hs3 := (Finset.mem_Icc.mp s.2).1; have hsg := (Finset.mem_Icc.mp s.2).2
      set d := 2 * s.1; let t : ℝ := (2 : ℝ) ^ (d - 1)
      have ht1 : (1 : ℝ) ≤ t := one_le_pow₀ (by norm_num)
      have hbase_le : (2 : ℝ) ^ (2 * d) * (t * (7 / (2 : ℝ) ^ d) ^ 7) ≤ 1 / 16 :=
        (show (2 : ℝ) ^ (2 * d) * (t * (7 / (2 : ℝ) ^ d) ^ 7) =
            (7 : ℝ) ^ 7 / (2 : ℝ) ^ (4 * d + 1) by
          simp only [t, div_pow, ← pow_mul]; field_simp
          rw [show (2 : ℝ) ^ (d * 7) = (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (d - 1) *
              (2 : ℝ) ^ (4 * d + 1) by rw [← pow_add, ← pow_add]; congr 1; omega]).trans_le <|
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega : 25 ≤ 4 * d + 1))).trans (by norm_num)
      have hpref_le : (4 : ℝ) / (2 : ℝ) ^ (d * d) ≤ (1 / 2 : ℝ) ^ s.1 := by
        rw [show (1 / 2 : ℝ) ^ s.1 = 1 / (2 : ℝ) ^ s.1 by simp [one_div],
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact (show (4 : ℝ) * (2 : ℝ) ^ s.1 = (2 : ℝ) ^ (s.1 + 2) by rw [pow_add]; ring).trans_le
          (pow_le_pow_right₀ (by norm_num) (by have : d = 2 * s.1 := rfl; nlinarith))
      refine (bad_subspaces_moment_bound hg (d := d) (by omega) (by omega) ξ (fun _ => True) P2
        (c := t ^ g) (a2 := t⁻¹) (a0 := t) (B := 7 / (2 : ℝ) ^ d) (by positivity) (by positivity)
        (inv_le_one_of_one_le₀ ht1) ht1 (by positivity)
        (fun W hWd _ => by
          have h := flipFactor_general_le W (by rw [hWd]; omega); dsimp only at h; rwa [hWd] at h)
        (fun W ω _ _ hω => by
          rw [show t ^ g * ((t⁻¹) ^ jumpCount W ω.1 (uOf ω) * t ^ zeroCount W ω.1 (uOf ω)) =
              t ^ (g + zeroCount W ω.1 (uOf ω)) / t ^ jumpCount W ω.1 (uOf ω) by
            rw [inv_pow, pow_add, div_eq_mul_inv]; ring, one_le_div (by positivity)]
          exact pow_le_pow_right₀ ht1 (by omega))).trans ?_
      calc _ = (4 / (2 : ℝ) ^ (d * d)) * ((2 : ℝ) ^ (2 * d) * (t * (7 / (2 : ℝ) ^ d) ^ 7)) ^ g *
            (Fintype.card Ω : ℝ) := by rw [pow_seven_mul_eq, mul_pow ((2 : ℝ) ^ (2 * d))]; ring
        _ ≤ _ := by gcongr
    calc (BadHi.card : ℝ)
        ≤ ∑ s : {s : ℕ // s ∈ Finset.Icc 3 g},
            (1 / 2 : ℝ) ^ s.1 * (1 / 16 : ℝ) ^ g * (Fintype.card Ω : ℝ) :=
          (by convert card_filter_exists_le_sum _ : (BadHi.card : ℝ) ≤ _).trans
            (Finset.sum_le_sum fun s _ => hper_s s)
      _ = (∑ s ∈ Finset.Icc 3 g, (1 / 2 : ℝ) ^ s) * ((1 / 16 : ℝ) ^ g * (Fintype.card Ω : ℝ)) := by
          simp only [mul_assoc, ← Finset.sum_mul, Finset.sum_coe_sort]
      _ ≤ (1 / 4 : ℝ) * ((1 / 16 : ℝ) ^ g * (Fintype.card Ω : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_inv_two_pow_Icc_three_le g) (by positivity)
      _ = _ := by ring
  let Bad := Finset.univ.filter fun ω : Ω => ¬ GoodFlipTuple g ω.1 (uOf ω)
  have hBad_card : (Bad.card : ℝ) ≤ (Bad1.card : ℝ) + (BadEj.card : ℝ) +
      (Bad2.card : ℝ) + (BadHi.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (t := Bad1 ∪ (BadEj ∪ (Bad2 ∪ BadHi))) fun ω hω => by
      have hnot := (Finset.mem_filter.mp hω).2
      simp only [GoodFlipTuple, not_and_or, not_forall, not_le] at hnot
      simp only [Bad1, BadEj, Bad2, BadHi, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases hnot with ⟨W, hW2, h1W, hlt⟩ | hEj | ⟨s, hs, W, hWs, hlt⟩
      · exact Or.inl ⟨W, hW2, h1W, hlt⟩
      · exact Or.inr (Or.inl hEj)
      · have := Finset.mem_Icc.mp hs
        by_cases hs2 : s = 2
        · subst hs2; exact Or.inr (Or.inr (Or.inl ⟨W, hWs, hlt⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨s, Finset.mem_Icc.mpr ⟨by omega, this.2⟩⟩, W, hWs, hlt⟩))
    ).trans ((Finset.card_union_le _ _).trans <| by
      have := Finset.card_union_le BadEj (Bad2 ∪ BadHi)
      have := Finset.card_union_le Bad2 BadHi; omega)
  have hpow_le : ∀ a : ℝ, 0 ≤ a → a ≤ 4 / 5 → a ^ g ≤ (5 / 4 * a) * (4 / 5 : ℝ) ^ g :=
    fun a ha0 ha1 => by
      rw [show g = (g - 1) + 1 by omega, pow_succ, pow_succ]
      nlinarith [pow_le_pow_left₀ ha0 ha1 (g - 1),
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (g - 1)]
  have hBad_tot : (Bad.card : ℝ) ≤ (4 / 5 : ℝ) ^ (g + 1) * (Fintype.card Ω : ℝ) := by
    have : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
    refine (by nlinarith [hBad_card, hBad1, hBadEj, hBad2, hBadHi,
        hpow_le (2 / 5) (by norm_num) (by norm_num),
        hpow_le (1 / 16) (by norm_num) (by norm_num)] :
      (Bad.card : ℝ) ≤ ((1 / 4 + 1 / 2 + 1 / 16384 + 1 / 32 : ℝ) * (4 / 5 : ℝ) ^ g) *
        (Fintype.card Ω : ℝ)).trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (Nat.cast_nonneg _)
  linarith [show ((Finset.univ.filter fun ω : Ω => GoodFlipTuple g ω.1 (uOf ω)).card : ℝ) +
      (Bad.card : ℝ) = (Fintype.card Ω : ℝ) by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) _]

/-! ### Section 6: Weighted Telescoping Flow and Constant Survival Across All `C0 ∈ Alt_{2g}` -/
/-- Paper B Lemma 4.5 (weighted telescoping flow on the hypercube): if
`A s * δ s ≤ w s * E s - w (s + 1) * E (s + 1)` on `[s0, g]`, `w (g + 1) = 0`, and
`E s0 ≤ m * A (s0 - 1)`, then `∑ s ∈ Icc s0 g, A s * δ s ≤ w s0 * m * A (s0 - 1)`. -/
theorem weighted_telescoping_flow_bound (g s0 : ℕ) (hs0 : s0 ≤ g) (m : ℝ)
    (A E w δ : ℕ → ℝ) (hw_nn : ∀ s, 0 ≤ w s) (hw_top : w (g + 1) = 0)
    (hstep : ∀ s ∈ Finset.Icc s0 g, A s * δ s ≤ w s * E s - w (s + 1) * E (s + 1))
    (hE_base : E s0 ≤ m * A (s0 - 1)) :
    (∑ s ∈ Finset.Icc s0 g, A s * δ s) ≤ w s0 * m * A (s0 - 1) := by
  have htel : (∑ s ∈ Finset.Icc s0 g, (w s * E s - w (s + 1) * E (s + 1))) =
      w s0 * E s0 - w (g + 1) * E (g + 1) := by
    rw [show Finset.Icc s0 g = Finset.Ico s0 (g + 1) from rfl, Finset.sum_Ico_eq_sum_range]
    have hsum_sub : ∀ (N : ℕ) (f : ℕ → ℝ), (∑ k ∈ Finset.range N, (f k - f (k + 1))) = f 0 - f N :=
      fun N f => by induction N with
        | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    simpa only [add_zero, Nat.add_assoc, Nat.add_sub_of_le (by omega : s0 ≤ g + 1)] using
      hsum_sub (g + 1 - s0) (fun k => w (s0 + k) * E (s0 + k))
  have := Finset.sum_le_sum hstep; have := mul_le_mul_of_nonneg_left hE_base (hw_nn s0)
  rw [hw_top, zero_mul, sub_zero] at htel; linarith
private lemma flipSum_add_single {n m : ℕ} (C0 : Matrix (Fin n) (Fin n) (ZMod 2))
    (v u : Fin m → Fin n → ZMod 2) (τ : Fin m → ZMod 2) (j : Fin m) :
    flipSum C0 v u (τ + Pi.single j 1) = flipSum C0 v u τ + altOuterMat (v j) (u j) := by
  unfold flipSum; rw [add_assoc]; congr 1
  simp_rw [show ∀ i : Fin m, (τ + (Pi.single j 1 : Fin m → ZMod 2)) i • altOuterMat (v i) (u i) =
    τ i • altOuterMat (v i) (u i) +
      (Pi.single j 1 : Fin m → ZMod 2) i • altOuterMat (v i) (u i) from
    fun i => by rw [Pi.add_apply, add_smul], Finset.sum_add_distrib]
  congr 1; rw [Finset.sum_eq_single j (fun i _ hne => by simp [Pi.single_eq_of_ne hne])
    (fun h => (h (Finset.mem_univ j)).elim), Pi.single_eq_same, one_smul]
private lemma hypercube_edge_involution_card {m : ℕ} (S T : Finset (Fin m → ZMod 2)) :
    (Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m =>
        p.1 ∈ S ∧ p.1 + Pi.single p.2 1 ∈ T).card =
      (Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m =>
        p.1 ∈ T ∧ p.1 + Pi.single p.2 1 ∈ S).card ∧
    (Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m =>
        p.1 ∈ S ∧ p.1 + Pi.single p.2 1 ∈ T).card ≤ m * T.card := by
  have hinv : ∀ (τ : Fin m → ZMod 2) (j : Fin m), (τ + Pi.single j 1) + Pi.single j 1 = τ :=
    fun τ j => by rw [add_assoc, zmod2_mod_add_self, add_zero]
  let e : ((Fin m → ZMod 2) × Fin m) ≃ ((Fin m → ZMod 2) × Fin m) :=
    { toFun := fun p => (p.1 + Pi.single p.2 1, p.2)
      invFun := fun p => (p.1 + Pi.single p.2 1, p.2)
      left_inv := fun p => Prod.ext (hinv p.1 p.2) rfl
      right_inv := fun p => Prod.ext (hinv p.1 p.2) rfl }
  have heq : (Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m =>
      p.1 ∈ S ∧ p.1 + Pi.single p.2 1 ∈ T).card =
      (Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m =>
        p.1 ∈ T ∧ p.1 + Pi.single p.2 1 ∈ S).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun p _ => by simp only [e, Equiv.coe_fn_mk, hinv, and_comm]
  refine ⟨heq, heq ▸ (Finset.card_le_card (t := T ×ˢ (Finset.univ : Finset (Fin m))) fun p hp =>
    Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).2.1, Finset.mem_univ _⟩).trans ?_⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
private lemma sum_card_filter_eq_card_pairs {α β : Type*} [Fintype α] [Fintype β]
    (S : Finset α) (P : α → β → Prop)
    [DecidablePred fun p : α × β => p.1 ∈ S ∧ P p.1 p.2] [∀ a, DecidablePred (P a)] :
    ∑ a ∈ S, (Finset.univ.filter (P a)).card =
      (Finset.univ.filter fun p : α × β => p.1 ∈ S ∧ P p.1 p.2).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  trans ∑ a : α, if a ∈ S then (Finset.univ.filter (P a)).card else 0
  · rw [Finset.sum_ite_mem, Finset.univ_inter]
  · exact Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S <;>
      simp only [ha, true_and, false_and, ↓reduceIte, Finset.card_filter, Finset.sum_const_zero]
/-- Deterministic survival theorem: every `GoodFlipTuple` gives `≥ (1 / 93391) * 2 ^ (7 * g)`
invertible flip vectors `τ` for EVERY adversarial `C0 ∈ Alt_{2g}(ZMod 2)`. -/
private theorem goodFlipTuple_implies_survival {g : ℕ} (hg : 1 ≤ g)
    {v u : Fin (7 * g) → Fin (2 * g) → ZMod 2} (hgood : GoodFlipTuple g v u)
    (C0 : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod 2)) (hC0 : IsAlt C0) :
    (1 / 93391 : ℝ) * (2 : ℝ) ^ (7 * g) ≤
      ((Finset.univ.filter fun τ : Fin (7 * g) → ZMod 2 =>
        (flipSum C0 v u τ).det = 1).card : ℝ) := by
  classical
  let m := 7 * g; have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  let A : ℕ → Finset (Fin m → ZMod 2) := fun s => Finset.univ.filter fun τ =>
    finrank (ZMod 2) (LinearMap.ker (flipSum C0 v u τ).mulVecLin) = 2 * s
  let E : ℕ → ℕ := fun s => (Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m =>
    p.1 ∈ A s ∧ p.1 + Pi.single p.2 1 ∈ A (s - 1)).card
  have hpart_tot : ∑ s ∈ Finset.range (g + 1), (A s).card = 2 ^ m := by
    rw [← Finset.card_biUnion (fun s1 _ s2 _ hne => Finset.disjoint_left.mpr fun τ h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega),
      show (Finset.range (g + 1)).biUnion A = Finset.univ by
        ext τ; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, A]
        obtain ⟨s, hs⟩ := isAlt_even_corank (flipSum C0 v u τ) (isAlt_flipSum hC0 v u τ)
        have := Submodule.finrank_le (LinearMap.ker (flipSum C0 v u τ).mulVecLin)
        have := finrank_fin_zmod2 (2 * g); exact ⟨s, by omega, by omega⟩,
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hE_lo : ∀ s : ℕ, 1 ≤ s →
      ∑ τ ∈ A s, jumpCount (LinearMap.ker (flipSum C0 v u τ).mulVecLin) v u ≤ E s := fun s hs => by
    rw [show ∑ τ ∈ A s, jumpCount (LinearMap.ker (flipSum C0 v u τ).mulVecLin) v u =
        (Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m => p.1 ∈ A s ∧
          IsRankJump (LinearMap.ker (flipSum C0 v u p.1).mulVecLin) (v p.2) (u p.2)).card
      from sum_card_filter_eq_card_pairs (A s) _]
    refine Finset.card_le_card fun p hp => ?_; obtain ⟨hτ, hJump⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hτ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have := (Finset.mem_filter.mp hτ).2
    have := (finrank_ker_altOuter_jump_iff (flipSum C0 v u p.1) (isAlt_flipSum hC0 v u p.1)
      (v p.2) (u p.2)).mpr hJump
    rw [flipSum_add_single]; omega
  have hE_hi : ∀ s : ℕ, E (s + 1) ≤
      ∑ τ ∈ A s, zeroCount (LinearMap.ker (flipSum C0 v u τ).mulVecLin) v u := fun s => by
    rw [show E (s + 1) = (Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m =>
        p.1 ∈ A s ∧ p.1 + Pi.single p.2 1 ∈ A (s + 1)).card by
      simpa only [E, Nat.add_sub_cancel] using (hypercube_edge_involution_card (A (s + 1)) (A s)).1,
      show ∑ τ ∈ A s, zeroCount (LinearMap.ker (flipSum C0 v u τ).mulVecLin) v u =
        (Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m =>
          p.1 ∈ A s ∧ IsZeroRes (LinearMap.ker (flipSum C0 v u p.1).mulVecLin) (v p.2) (u p.2)).card
        from sum_card_filter_eq_card_pairs (A s) _]
    refine Finset.card_le_card fun p hp => ?_; obtain ⟨hτ, hnext⟩ := (Finset.mem_filter.mp hp).2
    have hdim1 := (Finset.mem_filter.mp hτ).2; have hdim2 := (Finset.mem_filter.mp hnext).2
    rw [flipSum_add_single] at hdim2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, altOuter_rankDrop_implies_isZeroRes
      (flipSum C0 v u p.1) (isAlt_flipSum hC0 v u p.1) (v p.2) (u p.2) (by omega)⟩
  have hflow : ∑ s ∈ Finset.Icc 2 g, ((A s).card : ℝ) ≤ 21 * ((A 1).card : ℝ) := by
    by_cases hg2 : g < 2
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · have htf := weighted_telescoping_flow_bound g 2 (by omega) (7 * g : ℝ)
        (fun s => ((A s).card : ℝ)) (fun s => (E s : ℝ))
        (fun s => if s ≤ g then (1 : ℝ) else 0) (fun _ => (g : ℝ) / 3)
        (fun s => by split_ifs <;> norm_num) (by simp)
        (fun s hs => by
          have hs2 := (Finset.mem_Icc.mp hs).1; have hsg := (Finset.mem_Icc.mp hs).2
          have hreal : (g : ℝ) * ((A s).card : ℝ) + 3 * (E (s + 1) : ℝ) ≤ 3 * (E s : ℝ) := by
            exact_mod_cast (show g * (A s).card + 3 * E (s + 1) ≤ 3 * E s by
              have hle := Finset.sum_le_sum fun τ (hτ : τ ∈ A s) =>
                hgood.2.2 s hs _ (Finset.mem_filter.mp hτ).2
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm (A s).card g,
                ← Finset.mul_sum, ← Finset.mul_sum] at hle
              have := hE_lo s (by omega); have := hE_hi s; omega)
          simp only [hsg, ↓reduceIte, one_mul]
          split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (E (s + 1))])
        (by exact_mod_cast (hypercube_edge_involution_card (A 2) (A 1)).2)
      simp only [show 2 ≤ g by omega, ↓reduceIte, one_mul, show 2 - 1 = 1 by norm_num,
        ← Finset.sum_mul] at htf; nlinarith
  let A1_in := (A 1).filter fun τ => onesVec (2 * g) ∈ LinearMap.ker (flipSum C0 v u τ).mulVecLin
  let A1_out := (A 1).filter fun τ => onesVec (2 * g) ∉ LinearMap.ker (flipSum C0 v u τ).mulVecLin
  have hA1_out : (A1_out.card : ℝ) ≤ 192 * ((A 0).card : ℝ) := by
    have hreal : (7 * (g : ℝ)) * (A1_out.card : ℝ) ≤ 192 * ((7 * (g : ℝ)) * ((A 0).card : ℝ)) := by
      exact_mod_cast ((show (7 * g) * A1_out.card ≤
          192 * ∑ τ ∈ A1_out, jumpCount (LinearMap.ker (flipSum C0 v u τ).mulVecLin) v u by
        rw [Finset.mul_sum, show (7 * g) * A1_out.card = ∑ _τ ∈ A1_out, (7 * g) by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]]
        exact Finset.sum_le_sum fun τ hτ => hgood.1 _
          (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2 (Finset.mem_filter.mp hτ).2).trans
        (Nat.mul_le_mul_left 192
          (((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (hE_lo 1 le_rfl)).trans
            (hypercube_edge_involution_card (A 1) (A 0)).2)))
    nlinarith
  have hA1_in : (A1_in.card : ℝ) ≤ 21 * (((A 0).card : ℝ) + (A1_out.card : ℝ)) := by
    let Ej := Finset.univ.filter fun j : Fin m => IsEject (v j) (u j)
    have hsub : A1_in ×ˢ Ej ⊆ Finset.univ.filter fun p : (Fin m → ZMod 2) × Fin m =>
        p.1 ∈ A1_in ∧ p.1 + Pi.single p.2 1 ∈ A 0 ∪ A1_out := by
      rintro ⟨τ, j⟩ hp; obtain ⟨hτ, hj⟩ := Finset.mem_product.mp hp
      have hdim1 : finrank (ZMod 2) (LinearMap.ker (flipSum C0 v u τ).mulVecLin) = 2 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
      have hej := (Finset.mem_filter.mp hj).2
      have ⟨hne1, hle⟩ := altOuter_ones_ejection (flipSum C0 v u τ) (isAlt_flipSum hC0 v u τ)
        (v j) (u j) (Finset.mem_filter.mp hτ).2 hej.1 hej.2.1 hej.2.2
      rw [← flipSum_add_single] at hne1 hle
      obtain ⟨s, hs⟩ := isAlt_even_corank (flipSum C0 v u (τ + Pi.single j 1))
        (isAlt_flipSum hC0 v u _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, Finset.mem_union.mpr ?_⟩
      by_cases hs0 : s = 0
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · right; exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, hne1⟩
    have hreal : (g : ℝ) * (A1_in.card : ℝ) ≤
        3 * ((7 * (g : ℝ)) * (((A 0).card : ℝ) + (A1_out.card : ℝ))) := by
      exact_mod_cast (Nat.mul_le_mul_right _ hgood.2.1).trans <|
        (by ring : (3 * ejectCount v u) * A1_in.card = 3 * (A1_in.card * ejectCount v u)) ▸
          Nat.mul_le_mul_left 3 (((Finset.card_product A1_in Ej ▸ Finset.card_le_card hsub).trans
            (hypercube_edge_involution_card A1_in (A 0 ∪ A1_out)).2).trans
            (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)))
    nlinarith
  have htot_split : (2 : ℝ) ^ (7 * g) =
      ((A 0).card : ℝ) + ((A 1).card : ℝ) + ∑ s ∈ Finset.Icc 2 g, ((A s).card : ℝ) := by
    exact_mod_cast (show 2 ^ m = (A 0).card + (A 1).card + ∑ s ∈ Finset.Icc 2 g, (A s).card by
      rw [← hpart_tot, show Finset.range (g + 1) = insert 0 (insert 1 (Finset.Icc 2 g)) by
        ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_assoc])
  rw [← show A 0 = Finset.univ.filter fun τ : Fin (7 * g) → ZMod 2 => (flipSum C0 v u τ).det = 1 by
    ext τ; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, mul_zero,
      det_eq_one_iff_finrank_ker_eq_zero]]
  linarith [show ((A 1).card : ℝ) = (A1_in.card : ℝ) + (A1_out.card : ℝ) by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := A 1) _).symm]

/-! ### Section 7: Headline End-to-End Theorems (Conjecture OPW(1) / Paper B Theorem 4O-A) -/
/-- **HEADLINE THEOREM 1 (PAPER B THEOREM 4O-A VERBATIM: SHIFTED-HYPERPLANE OPW(1)):**
For every `g ≥ 1` and shift map `ξ`, at least `1 - (4 / 5) ^ (g + 1)` of `(v, b)` yields
`#{τ | det(C0 + ∑ τ_j (v_j ∧ (ξ v j + b j))) = 1} ≥ (1 / 93391) * 2 ^ (7 * g)` for all
adversarial `C0 ∈ Alt_{2g}(ZMod 2)`. -/
theorem opw1_shifted_hyperplane_theorem {g : ℕ} (hg : 1 ≤ g)
    (ξ : (Fin (7 * g) → Fin (2 * g) → ZMod 2) → Fin (7 * g) → Fin (2 * g) → ZMod 2) :
    let _ : Fintype (zeroSumHyperplane (2 * g)) := Fintype.ofFinite _
    let Ω := (Fin (7 * g) → Fin (2 * g) → ZMod 2) × (Fin (7 * g) → zeroSumHyperplane (2 * g))
    open scoped Classical in
    (1 - (4 / 5 : ℝ) ^ (g + 1)) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter fun ω : Ω =>
        ∀ C0 : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod 2), IsAlt C0 →
          (1 / 93391 : ℝ) * (2 : ℝ) ^ (7 * g) ≤
            ((Finset.univ.filter fun τ : Fin (7 * g) → ZMod 2 =>
              (flipSum C0 ω.1 (fun j => ξ ω.1 j + (ω.2 j).1) τ).det = 1).card : ℝ)).card : ℝ) := by
  classical
  let _ : Fintype (zeroSumHyperplane (2 * g)) := Fintype.ofFinite _
  exact (card_goodFlipTuple_shifted_hyperplane hg ξ).trans <| by
    exact_mod_cast Finset.card_le_card fun ω hω =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C0 hC0 =>
        goodFlipTuple_implies_survival hg (Finset.mem_filter.mp hω).2 C0 hC0⟩
/-- **HEADLINE THEOREM 2 (UNIFORM `(v, u)` PAIRS OPW(1)):**
For every `g ≥ 1`, at least `1 - (4 / 5) ^ (g + 1)` of all `(v, u) ∈ ((F_2^{2g})^{7g})^2` yields
`#{τ | det(C0 + ∑ τ_j (v_j ∧ u_j)) = 1} ≥ (1 / 93391) * 2 ^ (7 * g)` for all `C0 ∈ Alt_{2g}`. -/
theorem opw1_uniform_pairs_theorem {g : ℕ} (hg : 1 ≤ g) :
    let Ωu := (Fin (7 * g) → Fin (2 * g) → ZMod 2) × (Fin (7 * g) → Fin (2 * g) → ZMod 2)
    open scoped Classical in
    (1 - (4 / 5 : ℝ) ^ (g + 1)) * (Fintype.card Ωu : ℝ) ≤
      ((Finset.univ.filter fun ω : Ωu =>
        ∀ C0 : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod 2), IsAlt C0 →
          (1 / 93391 : ℝ) * (2 : ℝ) ^ (7 * g) ≤
            ((Finset.univ.filter fun τ : Fin (7 * g) → ZMod 2 =>
              (flipSum C0 ω.1 ω.2 τ).det = 1).card : ℝ)).card : ℝ) := by
  classical
  let _ : Fintype (zeroSumHyperplane (2 * g)) := Fintype.ofFinite _
  let V := Fin (2 * g) → ZMod 2; let Ωu := (Fin (7 * g) → V) × (Fin (7 * g) → V)
  let e0 : V := Pi.single ⟨0, by omega⟩ (1 : ZMod 2)
  have he0 : dotProduct (onesVec (2 * g)) e0 = 1 := by
    simp only [e0, dotProduct_single, onesVec, mul_one]
  let splitU : Ωu ≃ (Fin (7 * g) → ZMod 2) × ΩShifted g :=
    { toFun := fun ⟨v, u⟩ => (fun j => dotProduct (onesVec (2 * g)) (u j),
        (v, fun j => ⟨u j + (dotProduct (onesVec (2 * g)) (u j)) • e0, by
          change dotProduct (onesVec (2 * g)) _ = 0
          rw [dotProduct_add, dotProduct_smul, he0, smul_eq_mul, mul_one, zmod2_add_self]⟩))
      invFun := fun ⟨s, ⟨v, b⟩⟩ => (v, fun j => (s j) • e0 + (b j).1)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl <| funext fun _ => by
        simp only [add_left_comm, zmod2_mod_add_self, add_zero]
      right_inv := fun ⟨s, ⟨_, b⟩⟩ => by
        have hdot : ∀ j, dotProduct (onesVec (2 * g)) ((s j) • e0 + (b j).1) = s j := fun j => by
          have hb0 : dotProduct (onesVec (2 * g)) (b j).1 = 0 := (b j).2
          rw [dotProduct_add, dotProduct_smul, he0, smul_eq_mul, mul_one, hb0, add_zero]
        exact Prod.ext (funext hdot) (Prod.ext rfl <| funext fun j => Subtype.ext <| by
          dsimp only; rw [hdot, add_comm ((s j) • e0), add_assoc, zmod2_mod_add_self, add_zero]) }
  let P : Ωu → Prop := fun ω =>
    ∀ C0 : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod 2), IsAlt C0 →
      (1 / 93391 : ℝ) * (2 : ℝ) ^ (7 * g) ≤ ((Finset.univ.filter fun τ : Fin (7 * g) → ZMod 2 =>
        (flipSum C0 ω.1 ω.2 τ).det = 1).card : ℝ)
  change (1 - (4 / 5 : ℝ) ^ (g + 1)) * (Fintype.card Ωu : ℝ) ≤ ((Finset.univ.filter P).card : ℝ)
  rw [show ((Finset.univ.filter P).card : ℝ) = ∑ s : Fin (7 * g) → ZMod 2,
        ((Finset.univ.filter fun ω : ΩShifted g => P (splitU.symm (s, ω))).card : ℝ) by
      exact_mod_cast (show (Finset.univ.filter P).card = ∑ s : Fin (7 * g) → ZMod 2,
          (Finset.univ.filter fun ω : ΩShifted g => P (splitU.symm (s, ω))).card by
        rw [Finset.card_filter, ← Equiv.sum_comp splitU.symm, Fintype.sum_prod_type]
        simp_rw [← Finset.card_filter]; rfl),
    show (Fintype.card Ωu : ℝ) =
        (Fintype.card (Fin (7 * g) → ZMod 2) : ℝ) * (Fintype.card (ΩShifted g) : ℝ) by
      exact_mod_cast (Fintype.card_congr splitU).trans (Fintype.card_prod _ _)]
  exact (show _ = ∑ _s : Fin (7 * g) → ZMod 2, (1 - (4 / 5 : ℝ) ^ (g + 1)) *
      (Fintype.card (ΩShifted g) : ℝ) by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring).trans_le
    (Finset.sum_le_sum fun s _ => opw1_shifted_hyperplane_theorem hg (fun _ j => (s j) • e0))
/-- **HEADLINE THEOREM 3 (PURE EXISTENTIAL CONJECTURE OPW(1) OVER `ZMod 2`):**
For every `g ≥ 1`, there exist `m = 7 * g` outer-product flips `(v j, u j)` such that for EVERY
adversarial `C0 ∈ Alt_{2g}(ZMod 2)`, `#{τ | (flipSum C0 v u τ).det = 1} ≥ (1 / 93391) * 2^(7*g)`. -/
theorem opw1_linear_flip_exists {g : ℕ} (hg : 1 ≤ g) :
    ∃ v u : Fin (7 * g) → Fin (2 * g) → ZMod 2,
      ∀ C0 : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod 2), IsAlt C0 →
        (1 / 93391 : ℝ) * (2 : ℝ) ^ (7 * g) ≤
          ((Finset.univ.filter fun τ : Fin (7 * g) → ZMod 2 =>
            (flipSum C0 v u τ).det = 1).card : ℝ) := by
  classical
  let _ : Fintype (zeroSumHyperplane (2 * g)) := Fintype.ofFinite _
  have hbd := card_goodFlipTuple_shifted_hyperplane hg (fun _ _ => 0); dsimp only at hbd
  have hlt1 : (4 / 5 : ℝ) ^ (g + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (Fintype.card (ΩShifted g) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      ⟨((0, fun _ => ⟨0, by simp [zeroSumHyperplane]⟩) : ΩShifted g)⟩
  have hcard : 0 < (Finset.univ.filter fun ω : ΩShifted g =>
      GoodFlipTuple g ω.1 (fun j => 0 + (ω.2 j).1)).card := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hbd; nlinarith
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp hcard
  exact ⟨ω.1, fun j => 0 + (ω.2 j).1, fun C0 hC0 =>
    goodFlipTuple_implies_survival hg (Finset.mem_filter.mp hω).2 C0 hC0⟩
end Papers.opw1_finite_field
end
