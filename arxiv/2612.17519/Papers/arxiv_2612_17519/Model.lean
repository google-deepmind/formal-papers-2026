/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "An answer regarding the
   sum of inverses of subgroup orders in finite groups", arXiv:2612.17519 (v1),
   https://arxiv.org/abs/2612.17519.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_17519.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.Group

/-!
# A concrete model of `ZM(m, n, r)`

For `u : ZMod m` with `u ^ n = 1` we build the semidirect product
`Model m n u hu = ℤ/m ⋊ ℤ/n` (written multiplicatively), where the generator of `ℤ/n` acts on
`ℤ/m` by multiplication by `u`. We show `ZM m n r ≃* Model m n u hu` whenever `(r : ZMod m) = u`
(`zmMulEquiv`). In particular `|ZM(m, n, r)| = mn`, which the paper uses implicitly.
-/

public section

namespace Papers.arxiv_2612_17519

open Multiplicative SemidirectProduct

section powHom

variable {M : Type*} [Monoid M] (k : ℕ) [NeZero k]

/-- `q ↦ x ^ q.val`, a monoid hom `ℤ/k → M` when `x ^ k = 1`. -/
@[expose] def powHom (x : M) (hx : x ^ k = 1) : Multiplicative (ZMod k) →* M where
  toFun q := x ^ ZMod.val (toAdd q)
  map_one' := by rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' p q := by rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

theorem powHom_apply (x : M) (hx : x ^ k = 1) (q : Multiplicative (ZMod k)) :
    powHom k x hx q = x ^ ZMod.val (toAdd q) := rfl

theorem powHom_natCast (x : M) (hx : x ^ k = 1) (j : ℕ) :
    powHom k x hx (ofAdd (j : ZMod k)) = x ^ j := by
  rw [powHom_apply, toAdd_ofAdd, ZMod.val_natCast, ← pow_eq_pow_mod _ hx]

theorem powHom_ofAdd_one (x : M) (hx : x ^ k = 1) : powHom k x hx (ofAdd 1) = x := by
  have h := powHom_natCast k x hx 1
  rwa [Nat.cast_one, pow_one] at h

/-- Monoid homs out of `ℤ/k` agree once they agree on the generator `1`. -/
theorem hom_ext_zmod {φ ψ : Multiplicative (ZMod k) →* M} (h : φ (ofAdd 1) = ψ (ofAdd 1)) :
    φ = ψ := by
  refine MonoidHom.ext fun q ↦ ?_
  have hq : ofAdd (1 : ZMod k) ^ ZMod.val (toAdd q) = q := by
    apply toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val]
  rw [← hq, map_pow, map_pow, h]

end powHom

section action

variable (m : ℕ)

/-- Multiplication by a unit `U` of `ZMod m`, as an automorphism of `ℤ/m`. -/
@[expose] def unitAut (U : (ZMod m)ˣ) : MulAut (Multiplicative (ZMod m)) where
  toFun y := ofAdd ((U : ZMod m) * toAdd y)
  invFun y := ofAdd ((↑U⁻¹ : ZMod m) * toAdd y)
  left_inv y := by simp only [toAdd_ofAdd, ← mul_assoc, Units.inv_mul, one_mul, ofAdd_toAdd]
  right_inv y := by simp only [toAdd_ofAdd, ← mul_assoc, Units.mul_inv, one_mul, ofAdd_toAdd]
  map_mul' x y := by rw [toAdd_mul, mul_add, ofAdd_add]

theorem unitAut_apply (U : (ZMod m)ˣ) (y : Multiplicative (ZMod m)) :
    unitAut m U y = ofAdd ((U : ZMod m) * toAdd y) := rfl

/-- `U ↦ (y ↦ U y)`, as a group hom `(ZMod m)ˣ →* Aut(ℤ/m)`. -/
@[expose] def unitAutHom : (ZMod m)ˣ →* MulAut (Multiplicative (ZMod m)) where
  toFun := unitAut m
  map_one' := by
    refine MulEquiv.ext fun y ↦ ?_
    rw [unitAut_apply, Units.val_one, one_mul, ofAdd_toAdd, MulAut.one_apply]
  map_mul' U V := by
    refine MulEquiv.ext fun y ↦ ?_
    rw [MulAut.mul_apply, unitAut_apply, unitAut_apply, unitAut_apply, toAdd_ofAdd,
      Units.val_mul, mul_assoc]

theorem unitAutHom_apply (U : (ZMod m)ˣ) : unitAutHom m U = unitAut m U := rfl

variable (n : ℕ) [NeZero n] (u : ZMod m) (hu : u ^ n = 1)

/-- The action of `ℤ/n` on `ℤ/m` in which `q` acts by multiplication by `u ^ q`. -/
@[expose] def zmAct : Multiplicative (ZMod n) →* MulAut (Multiplicative (ZMod m)) :=
  (unitAutHom m).comp
    (powHom n (Units.ofPowEqOne u n hu (NeZero.ne n)) (Units.pow_ofPowEqOne hu (NeZero.ne n)))

theorem zmAct_apply (q : Multiplicative (ZMod n)) (y : Multiplicative (ZMod m)) :
    zmAct m n u hu q y = ofAdd (u ^ ZMod.val (toAdd q) * toAdd y) := by
  rw [zmAct, MonoidHom.comp_apply, unitAutHom_apply, unitAut_apply, powHom_apply,
    Units.val_pow_eq_pow_val, Units.val_ofPowEqOne]

/-- The model `ℤ/m ⋊ ℤ/n` of `ZM(m, n, r)` (with `u = r mod m`). -/
abbrev Model : Type := Multiplicative (ZMod m) ⋊[zmAct m n u hu] Multiplicative (ZMod n)

end action

theorem pow_val_one {m n : ℕ} {u : ZMod m} (hu : u ^ n = 1) : u ^ (1 : ZMod n).val = u := by
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hu, pow_one]

section gens

variable {m n r : ℕ}

/-- The generator `a` of `ZM(m, n, r)`. -/
abbrev genA (m n r : ℕ) : ZM m n r := PresentedGroup.of .a

/-- The generator `b` of `ZM(m, n, r)`. -/
abbrev genB (m n r : ℕ) : ZM m n r := PresentedGroup.of .b

theorem genA_pow : genA m n r ^ m = 1 := by
  have h : PresentedGroup.mk (zmRels m n r) (FreeGroup.of .a ^ m) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert _ _)
  rw [map_pow] at h
  exact h

theorem genB_pow : genB m n r ^ n = 1 := by
  have h : PresentedGroup.mk (zmRels m n r) (FreeGroup.of .b ^ n) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [map_pow] at h
  exact h

theorem genB_inv_pow : (genB m n r)⁻¹ ^ n = 1 := by
  rw [inv_pow, genB_pow, inv_one]

theorem genB_conj : (genB m n r)⁻¹ * genA m n r * genB m n r = genA m n r ^ r := by
  have h : PresentedGroup.mk (zmRels m n r)
      ((FreeGroup.of .b)⁻¹ * FreeGroup.of .a * FreeGroup.of .b * (FreeGroup.of .a ^ r)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, mul_inv_eq_one] at h
  exact h

theorem genB_inv_pow_conj (j : ℕ) :
    (genB m n r)⁻¹ ^ j * genA m n r * ((genB m n r)⁻¹ ^ j)⁻¹ = genA m n r ^ (r ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, one_mul, inv_one, mul_one, pow_one]
  | succ j ih =>
    have e : (genB m n r)⁻¹ ^ (j + 1) * genA m n r * ((genB m n r)⁻¹ ^ (j + 1))⁻¹ =
        (genB m n r)⁻¹ ^ j * ((genB m n r)⁻¹ * genA m n r * genB m n r) *
          ((genB m n r)⁻¹ ^ j)⁻¹ := by
      group
    rw [e, genB_conj, ← conj_pow, ih, ← pow_mul, ← pow_succ]

end gens

section iso

variable {m n r : ℕ} [NeZero n] {u : ZMod m} (hu : u ^ n = 1)

/-- Images of the generators: `a ↦ (1, 0)`, `b ↦ (0, -1)`. -/
@[expose] def genImg : ZMGen → Model m n u hu
  | .a => inl (ofAdd 1)
  | .b => inr (ofAdd (-1))

theorem genImg_a : genImg hu .a = inl (ofAdd 1) := rfl

theorem genImg_b : genImg hu .b = inr (ofAdd (-1)) := rfl

theorem genImg_conj : (genImg hu .b)⁻¹ * genImg hu .a * genImg hu .b =
    inl (zmAct m n u hu (ofAdd 1) (ofAdd 1)) := by
  rw [genImg_a, genImg_b, inl_aut, ← map_inv, ← ofAdd_neg, ← ofAdd_neg, neg_neg]

theorem genImg_rels (hr : (r : ZMod m) = u) :
    ∀ x ∈ zmRels m n r, FreeGroup.lift (genImg hu) x = 1 := by
  intro x hx
  rcases hx with rfl | rfl | rfl
  · rw [map_pow, FreeGroup.lift_apply_of, genImg_a, ← map_pow, ← ofAdd_nsmul, nsmul_one,
      ZMod.natCast_self, ofAdd_zero, map_one]
  · rw [map_pow, FreeGroup.lift_apply_of, genImg_b, ← map_pow, ← ofAdd_nsmul, smul_neg,
      nsmul_one, ZMod.natCast_self, neg_zero, ofAdd_zero, map_one]
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, genImg_conj, mul_inv_eq_one, genImg_a, ← map_pow, inl_inj,
      ← ofAdd_nsmul, nsmul_one, hr, zmAct_apply, toAdd_ofAdd, toAdd_ofAdd, mul_one,
      pow_val_one hu]

/-- The hom `ZM(m, n, r) → Model`, `a ↦ (1, 0)`, `b ↦ (0, -1)`. -/
@[expose] noncomputable def toModel (hr : (r : ZMod m) = u) : ZM m n r →* Model m n u hu :=
  PresentedGroup.toGroup (genImg_rels hu hr)

/-- The hom `Model → ZM(m, n, r)`, `(1, 0) ↦ a`, `(0, 1) ↦ b⁻¹`. -/
@[expose] noncomputable def fromModel [NeZero m] (hr : (r : ZMod m) = u) :
    Model m n u hu →* ZM m n r :=
  SemidirectProduct.lift (powHom m (genA m n r) genA_pow) (powHom n (genB m n r)⁻¹ genB_inv_pow)
    (fun q ↦ hom_ext_zmod m (by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.coe_toMonoidHom, zmAct_apply, MulAut.conj_apply, toAdd_ofAdd, mul_one,
        powHom_ofAdd_one, ← hr, ← Nat.cast_pow, powHom_natCast, powHom_apply,
        genB_inv_pow_conj]))

theorem fromModel_comp_toModel [NeZero m] (hr : (r : ZMod m) = u) :
    (fromModel hu hr).comp (toModel hu hr) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro x
  cases x with
  | a =>
    rw [MonoidHom.comp_apply, toModel, PresentedGroup.toGroup.of, genImg_a, fromModel, lift_inl,
      powHom_ofAdd_one, MonoidHom.id_apply]
  | b =>
    rw [MonoidHom.comp_apply, toModel, PresentedGroup.toGroup.of, genImg_b, fromModel, lift_inr,
      ofAdd_neg, map_inv, powHom_ofAdd_one, inv_inv, MonoidHom.id_apply]

theorem toModel_comp_fromModel [NeZero m] (hr : (r : ZMod m) = u) :
    (toModel hu hr).comp (fromModel hu hr) = MonoidHom.id _ := by
  apply SemidirectProduct.hom_ext
  · apply hom_ext_zmod m
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, fromModel, lift_inl, powHom_ofAdd_one,
      toModel, PresentedGroup.toGroup.of, genImg_a, MonoidHom.comp_apply, MonoidHom.id_apply]
  · apply hom_ext_zmod n
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, fromModel, lift_inr, powHom_ofAdd_one,
      toModel, map_inv, PresentedGroup.toGroup.of, genImg_b, ← map_inv, ← ofAdd_neg, neg_neg,
      MonoidHom.comp_apply, MonoidHom.id_apply]

/-- `ZM(m, n, r) ≃* ℤ/m ⋊ ℤ/n` whenever `r ≡ u (mod m)`. -/
@[expose] noncomputable def zmMulEquiv [NeZero m] (hr : (r : ZMod m) = u) :
    ZM m n r ≃* Model m n u hu :=
  MonoidHom.toMulEquiv (toModel hu hr) (fromModel hu hr) (fromModel_comp_toModel hu hr)
    (toModel_comp_fromModel hu hr)

end iso

theorem natCast_pow_eq_one {m n r : ℕ} (h : r ^ n ≡ 1 [MOD m]) : (r : ZMod m) ^ n = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact h

instance instFiniteModel (m n : ℕ) [NeZero m] [NeZero n] (u : ZMod m) (hu : u ^ n = 1) :
    Finite (Model m n u hu) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem card_model (m n : ℕ) [NeZero n] (u : ZMod m) (hu : u ^ n = 1) :
    Nat.card (Model m n u hu) = m * n := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]

end Papers.arxiv_2612_17519
