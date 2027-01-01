/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Asgharzadeh, Elham Mahdavi,
   "Eggert's formula", arXiv:2612.28571 (v1), https://arxiv.org/abs/2612.28571. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Partial derivatives on the rational function field `k(t_1, …, t_m)`

The paper uses the derivations `∂/∂tᵢ` of `K = k(t_1, …, t_n)`. Mathlib has `MvPolynomial.pderiv`
on polynomials; here we extend the coordinate derivations to any fraction field `L` of
`k[t_1, …, t_m]`. The extension is obtained by lifting the ring homomorphism
`a ↦ a + ∂a·ε` into the dual numbers `L[ε]` along the localization `k[t] → L`.

* `exists_derivation_of_ringHom`: a ring homomorphism `φ₀ : A → L[ε]` with first component the
  structure map induces a derivation of `L` extending its second component.
* `exists_derivation_X`: for each `i` there is a `k`-derivation `∂ᵢ` of `L` with
  `∂ᵢ tⱼ = δᵢⱼ`.
-/

public section

namespace Papers.arxiv_2612_28571

open TrivSqZeroExt

section Lift

variable {k A L : Type*} [CommRing k] [CommRing A] [Field L] [Algebra k A] [Algebra A L]
variable [Algebra k L] [IsScalarTower k A L] [IsFractionRing A L] [Nontrivial A]

/-- A ring homomorphism `φ₀ : A → L[ε]` whose first component is the structure map, and which
vanishes on the second component of constants, induces a derivation of `L`. -/
theorem exists_derivation_of_ringHom (φ₀ : A →+* TrivSqZeroExt L L)
    (hfst : ∀ a, (φ₀ a).fst = algebraMap A L a) (hk : ∀ c : k, (φ₀ (algebraMap k A c)).snd = 0) :
    ∃ D : Derivation k L L, ∀ a, D (algebraMap A L a) = (φ₀ a).snd := by
  have hunit : ∀ y : nonZeroDivisors A, IsUnit (φ₀ y) := fun y => by
    rw [isUnit_iff_isUnit_fst, hfst]
    exact isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.property)
  set φ : L →+* TrivSqZeroExt L L := IsLocalization.lift hunit
  have hφ : ∀ a, φ (algebraMap A L a) = φ₀ a := IsLocalization.lift_eq hunit
  have hfstφ : ∀ x, (φ x).fst = x := fun x => by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    have h1 := IsLocalization.mk'_spec L a s
    have h2 := congrArg (fun y => (φ y).fst) h1
    simp only [map_mul, fst_mul, hφ, hfst] at h2
    exact mul_right_cancel₀
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property) (h2.trans h1.symm)
  have hc : ∀ c : k, (φ (algebraMap k L c)).snd = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply k A L, hφ, hk]
  refine ⟨Derivation.mk'
    { toFun := fun x => (φ x).snd
      map_add' := fun x y => by rw [map_add, snd_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, snd_mul, hc, hfstφ, smul_zero,
          add_zero, smul_eq_mul, ← Algebra.smul_def] } fun a b => ?_, fun a => ?_⟩
  · rw [LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hfstφ, hfstφ, op_smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_comm (φ a).snd]
  · rw [Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hφ]

end Lift

section Coordinates

variable {k σ L : Type*} [Field k] [Field L] [Algebra (MvPolynomial σ k) L] [Algebra k L]
variable [IsScalarTower k (MvPolynomial σ k) L] [IsFractionRing (MvPolynomial σ k) L]

/-- The ring homomorphism `a ↦ a + (∂a/∂tᵢ) ε` from `k[t]` to the dual numbers over `L`. -/
noncomputable def dualHom [DecidableEq σ] (i : σ) : MvPolynomial σ k →+* TrivSqZeroExt L L :=
  MvPolynomial.eval₂Hom ((inlHom L L).comp (algebraMap k L)) fun j =>
    inl (algebraMap (MvPolynomial σ k) L (MvPolynomial.X j)) + inr (if j = i then 1 else 0)

omit [IsFractionRing (MvPolynomial σ k) L] in
theorem fst_dualHom [DecidableEq σ] (i : σ) (a : MvPolynomial σ k) :
    (dualHom (L := L) i a).fst = algebraMap (MvPolynomial σ k) L a := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [dualHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
    exact fst_inl L _
  | add a b ha hb => rw [map_add, fst_add, ha, hb, map_add]
  | mul_X a j ha =>
    rw [map_mul, fst_mul, ha, map_mul, dualHom, MvPolynomial.eval₂Hom_X', fst_add, fst_inl,
      fst_inr, add_zero]

/-- **Partial derivatives on `k(t)`**: for every `i` there is a `k`-derivation `∂ᵢ` of the
fraction field `L` of `k[t]` with `∂ᵢ tⱼ = δᵢⱼ`. -/
theorem exists_derivation_X [DecidableEq σ] (i : σ) :
    ∃ D : Derivation k L L, ∀ j,
      D (algebraMap (MvPolynomial σ k) L (MvPolynomial.X j)) = if j = i then 1 else 0 := by
  obtain ⟨D, hD⟩ := exists_derivation_of_ringHom (k := k) (dualHom (L := L) i)
    (fst_dualHom i) fun c => by
      rw [MvPolynomial.algebraMap_eq, dualHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      exact snd_inl L _
  refine ⟨D, fun j => ?_⟩
  rw [hD, dualHom, MvPolynomial.eval₂Hom_X', snd_add, snd_inl, snd_inr, zero_add]

end Coordinates

end Papers.arxiv_2612_28571
