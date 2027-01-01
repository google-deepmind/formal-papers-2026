module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.SylvesterShaveCore

import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Lemma 4.3: Valuation-Ring Epsilon-Perturbed Multi-Branch Resultant

Proves the elementary valuation-ring epsilon-perturbed multi-branch resultant theorem
(`lemma6_eps_multibranch`) splitting finite and infinite roots without algebraic geometry.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 4: Lemma 4.3 (Valuation-Ring Epsilon-Perturbed Multi-Branch Resultant) -/

section Lemma6

variable {K : Type*} [Field K]

/-- Truncation of `C_0 : Poly3 K` to `y_1`-degree at most `d_0`. -/
private noncomputable def truncY1 (C₀ : Poly3 K) (d₀ : ℕ) : Poly3 K :=
  ∑ j ∈ Finset.range (d₀ + 1), Polynomial.C (C₀.coeff j) * Polynomial.X ^ j

private lemma truncY1_coeff (C₀ : Poly3 K) (d₀ j : ℕ) :
    (truncY1 C₀ d₀).coeff j = if j ≤ d₀ then C₀.coeff j else 0 := by
  unfold truncY1
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ d₀
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < d₀ + 1 := Finset.mem_range.mp hb
    have hne : j ≠ b := by omega
    simp [hne]

private lemma truncY1_degZ3_le (C₀ : Poly3 K) (d₀ : ℕ) :
    degZ3 (truncY1 C₀ d₀) ≤ degZ3 C₀ := by
  rw [degZ3_le_iff]
  intro j i₀
  rw [truncY1_coeff]
  split_ifs
  · exact degZ3_le_iff.mp le_rfl j i₀
  · simp

private lemma truncY1_degTot3_le (C₀ : Poly3 K) (d₀ : ℕ) :
    degTot3 (truncY1 C₀ d₀) ≤ degTot3 C₀ := by
  rw [degTot3_le_iff]
  intro j i₀ hne
  rw [truncY1_coeff] at hne
  split_ifs at hne with hj
  · exact degTot3_le_iff.mp le_rfl j i₀ hne
  · simp at hne

private lemma truncY1_natDegree_le (C₀ : Poly3 K) (d₀ : ℕ) :
    (truncY1 C₀ d₀).natDegree ≤ d₀ := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [truncY1_coeff, ite_eq_right (by omega)]

/-- Helper: in any commutative ring `A`, `((X + C 0) ...)` vs `X^k` divides a product of
linear factors `∏_{a ∈ M} (X + C (v a))` whenever at least `k` elements of `M` have `v a = 0`. -/
private lemma X_pow_dvd_multiset_prod_X_add_C {A : Type*} [CommRing A]
    {α : Type*} (M : Multiset α) (v : α → A)
    (S : Multiset α) (hSM : S ≤ M) (hzero : ∀ a ∈ S, v a = 0) :
    (Polynomial.X : A[X]) ^ S.card ∣ (M.map (fun a => Polynomial.X + Polynomial.C (v a))).prod := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp hSM
  rw [Multiset.map_add, Multiset.prod_add]
  have hS : (S.map (fun a => (Polynomial.X : A[X]) + Polynomial.C (v a))).prod =
      (Polynomial.X : A[X]) ^ S.card := by
    have hmap : S.map (fun a => (Polynomial.X : A[X]) + Polynomial.C (v a)) =
        Multiset.replicate S.card (Polynomial.X : A[X]) := by
      rw [← Multiset.map_const']
      exact Multiset.map_congr rfl fun a ha => by simp [hzero a ha]
    rw [hmap, Multiset.prod_replicate]
  rw [hS]
  exact dvd_mul_right _ _

/-- Helper: if `X ^ (m + 1) ∣ q`, then `q.coeff m = 0`. -/
private lemma coeff_eq_zero_of_X_pow_succ_dvd {A : Type*} [CommRing A]
    {q : A[X]} {m : ℕ} (hd : (Polynomial.X : A[X]) ^ (m + 1) ∣ q) : q.coeff m = 0 := by
  obtain ⟨r, rfl⟩ := hd
  rw [Polynomial.coeff_X_pow_mul']
  rw [ite_eq_right (by omega)]

/-- Helper: in a field `L`, the `m`-th coefficient of `C c * ∏_{η ∈ M} (X + C (v η))` where
`m = (M.filter (v · = 0)).card` equals `c * ∏_{η ∈ M.filter (v · ≠ 0)} v η`. -/
private lemma coeff_filter_zero_card_prod_X_add_C {L : Type*} [Field L]
    [DecidableEq L] (c : L) (M : Multiset L) (v : L → L) :
    (Polynomial.C c * (M.map (fun η => Polynomial.X + Polynomial.C (v η))).prod).coeff
        (M.filter (fun η => v η = 0)).card =
      c * ((M.filter (fun η => v η ≠ 0)).map v).prod := by
  set Z := M.filter (fun η => v η = 0)
  set NZ := M.filter (fun η => v η ≠ 0)
  have hsplit : M = Z + NZ := (Multiset.filter_add_not (fun η => v η = 0) M).symm
  have hZ : (Z.map (fun η => (Polynomial.X : L[X]) + Polynomial.C (v η))).prod =
      (Polynomial.X : L[X]) ^ Z.card := by
    have hmap : Z.map (fun η => (Polynomial.X : L[X]) + Polynomial.C (v η)) =
        Multiset.replicate Z.card (Polynomial.X : L[X]) := by
      rw [← Multiset.map_const']
      refine Multiset.map_congr rfl fun η hη => ?_
      have hv : v η = 0 := (Multiset.mem_filter.mp hη).2
      simp [hv]
    rw [hmap, Multiset.prod_replicate]
  have hprod : Polynomial.C c * (M.map (fun η => Polynomial.X + Polynomial.C (v η))).prod =
      (Polynomial.X : L[X]) ^ Z.card *
        (Polynomial.C c * (NZ.map (fun η => Polynomial.X + Polynomial.C (v η))).prod) := by
    conv_lhs => rw [hsplit]
    rw [Multiset.map_add, Multiset.prod_add, hZ]
    ring
  rw [hprod]
  have hcx := Polynomial.coeff_X_pow_mul
    (Polynomial.C c * (NZ.map (fun η => Polynomial.X + Polynomial.C (v η))).prod) Z.card 0
  rw [zero_add] at hcx
  rw [hcx, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun η _ => by simp

/-- Helper: for a valuation subring `V` of a field `L`, if `η ∉ V` then `η ≠ 0`, `η⁻¹ ∈ V`,
and `⟨η⁻¹, _⟩ ∈ IsLocalRing.maximalIdeal V`. -/
private lemma inv_mem_maximalIdeal_of_not_mem {L : Type*} [Field L]
    (V : ValuationSubring L) {η : L} (hnot : η ∉ V) :
    η ≠ 0 ∧ ∃ hinv : η⁻¹ ∈ V, (⟨η⁻¹, hinv⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
  have hne : η ≠ 0 := by
    intro h0; subst h0; exact hnot V.zero_mem
  have hinv : η⁻¹ ∈ V := (V.mem_or_inv_mem η).resolve_left hnot
  refine ⟨hne, hinv, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
  have hval : η⁻¹ * (u : L) = 1 := congrArg Subtype.val hu_eq
  have hu_eq_η : (u : L) = η := by
    have := congrArg (fun x => η * x) hval
    simpa [← mul_assoc, mul_inv_cancel₀ hne] using this
  exact hnot (hu_eq_η ▸ u.2)

/-- Helper: if `f : L[X]` splits over a field `L` and `V : ValuationSubring L`, then
`f = C c_fin * (∏_{η ∈ R_inf} (1 - C η⁻¹ * X)) * (∏_{η ∈ R_fin} (X - C η))`
where `c_fin = f.leadingCoeff * ∏_{η ∈ R_inf} (-η)`. -/
private lemma splits_factor_fin_inf {L : Type*} [Field L]
    (V : ValuationSubring L) [DecidablePred (· ∈ V)]
    {f : L[X]} (hf : f.Splits) :
    let R_fin := f.roots.filter (fun η => η ∈ V)
    let R_inf := f.roots.filter (fun η => η ∉ V)
    let c_fin : L := f.leadingCoeff * (R_inf.map (fun η => -η)).prod
    f = Polynomial.C c_fin *
      (R_inf.map (fun η => (1 : L[X]) - Polynomial.C η⁻¹ * Polynomial.X)).prod *
      (R_fin.map (fun η => Polynomial.X - Polynomial.C η)).prod := by
  intro R_fin R_inf c_fin
  have hsplit : f.roots = R_fin + R_inf :=
    (Multiset.filter_add_not (fun η => η ∈ V) f.roots).symm
  have hinf_eq :
      (R_inf.map (fun η => Polynomial.X - Polynomial.C η)).prod =
      Polynomial.C (R_inf.map (fun η => -η)).prod *
        (R_inf.map (fun η => (1 : L[X]) - Polynomial.C η⁻¹ * Polynomial.X)).prod := by
    rw [map_multiset_prod, Multiset.map_map, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun η hη => ?_
    have hne : η ≠ 0 := (inv_mem_maximalIdeal_of_not_mem V (Multiset.mem_filter.mp hη).2).1
    simp only [Function.comp_apply, map_neg, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      neg_mul, mul_inv_cancel₀ hne, map_one, sub_neg_eq_add]
    ring
  conv_lhs => rw [hf.eq_prod_roots, hsplit, Multiset.map_add, Multiset.prod_add, hinf_eq]
  simp only [c_fin, map_mul]
  ring

/-- Helper: in a field `L`, `(η⁻¹)^BP * (P.eval η) = ∑_{j ∈ range (BP + 1)} P.coeff j * (η⁻¹)^(BP -
j)`
whenever `P.natDegree <= BP` and `η != 0`. -/
private lemma inv_pow_mul_eval_eq_sum {L : Type*} [Field L]
    (P : L[X]) {BP : ℕ} (hP : P.natDegree ≤ BP) {η : L} (hη : η ≠ 0) :
    (η⁻¹) ^ BP * P.eval η =
      ∑ j ∈ Finset.range (BP + 1), P.coeff j * (η⁻¹) ^ (BP - j) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ BP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (η⁻¹) ^ BP * η ^ j = (η⁻¹) ^ (BP - j) := by
    have hsplit : BP = (BP - j) + j := (Nat.sub_add_cancel hjle).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hη, one_pow, mul_one]
  calc (η⁻¹) ^ BP * (P.coeff j * η ^ j)
      = P.coeff j * ((η⁻¹) ^ BP * η ^ j) := by ring
    _ = P.coeff j * (η⁻¹) ^ (BP - j) := by rw [hpow]

/-- Helper: lift `Q(X) = ∏_{η ∈ M} (1 - C (g η) * X)` to `V[X]` and reduce mod `π` where `π (g η) =
0`. -/
private lemma map_prod_one_sub_C_mul_X_eq_one {V κ : Type*} [CommRing V] [CommRing κ]
    (π : V →+* κ) {α : Type*} (M : Multiset α) (g : α → V)
    (hg : ∀ a ∈ M, π (g a) = 0) :
    ((M.map (fun a => (1 : V[X]) - Polynomial.C (g a) * Polynomial.X)).prod).map π = 1 := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  have hmap : M.map ((Polynomial.map π) ∘ fun a => (1 : V[X]) - Polynomial.C (g a) * Polynomial.X) =
      Multiset.replicate M.card (1 : κ[X]) := by
    rw [← Multiset.map_const']
    refine Multiset.map_congr rfl fun a ha => ?_
    simp [Function.comp_apply, hg a ha]
  rw [hmap, Multiset.prod_replicate, one_pow]

private noncomputable def domainToAlgClosure (R : Type*) [CommRing R] [IsDomain R] :
    R →+* AlgebraicClosure (FractionRing R) :=
  (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
    (algebraMap R (FractionRing R))

private lemma domainToAlgClosure_injective (R : Type*) [CommRing R] [IsDomain R] :
    Function.Injective (domainToAlgClosure R) :=
  (RingHom.injective (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))).comp
    (IsFractionRing.injective R (FractionRing R))

private lemma epsResultant_map_eq_prod_eval {L : Type*} [Field L]
    (ψ : Poly2 K →+* L) (Ctilde P : Poly3 K) {d₀ BP : ℕ}
    (hdegC : (Ctilde.map ψ).natDegree = d₀)
    (hspC : (Ctilde.map ψ).Splits) (hPy1 : P.natDegree ≤ BP) :
    (epsResultant Ctilde P d₀ BP).map ψ =
      Polynomial.C ((Ctilde.map ψ).leadingCoeff ^ BP) *
        ((Ctilde.map ψ).roots.map
          (fun η => Polynomial.X + Polynomial.C ((P.map ψ).eval η))).prod := by
  let φ_eps : (Poly2 K)[X] →+* L[X] := Polynomial.mapRingHom ψ
  have hmap_res : (epsResultant Ctilde P d₀ BP).map ψ =
      Polynomial.resultant
        ((Ctilde.map (Polynomial.C : Poly2 K →+* (Poly2 K)[X])).map φ_eps)
        ((P.map (Polynomial.C : Poly2 K →+* (Poly2 K)[X]) +
          Polynomial.C (Polynomial.X : (Poly2 K)[X])).map φ_eps) d₀ BP := by
    change φ_eps (epsResultant Ctilde P d₀ BP) = _
    unfold epsResultant
    exact (@Polynomial.resultant_map_map (Poly2 K)[X] L[X] _ _
      (Ctilde.map (Polynomial.C : Poly2 K →+* (Poly2 K)[X]))
      (P.map (Polynomial.C : Poly2 K →+* (Poly2 K)[X]) +
        Polynomial.C (Polynomial.X : (Poly2 K)[X])) d₀ BP φ_eps).symm
  have hcompC : φ_eps.comp (Polynomial.C : Poly2 K →+* (Poly2 K)[X]) =
      (Polynomial.C : L →+* L[X]).comp ψ :=
    RingHom.ext fun p => by simp [φ_eps]
  have hC_lift : (Ctilde.map (Polynomial.C : Poly2 K →+* (Poly2 K)[X])).map φ_eps =
      (Ctilde.map ψ).map (Polynomial.C : L →+* L[X]) := by
    rw [Polynomial.map_map, hcompC, ← Polynomial.map_map]
  have hP_lift : (P.map (Polynomial.C : Poly2 K →+* (Poly2 K)[X]) +
        Polynomial.C (Polynomial.X : (Poly2 K)[X])).map φ_eps =
      (P.map ψ).map (Polynomial.C : L →+* L[X]) + Polynomial.C (Polynomial.X : L[X]) := by
    rw [Polynomial.map_add, Polynomial.map_map, hcompC, ← Polynomial.map_map, Polynomial.map_C]
    simp [φ_eps]
  rw [hmap_res, hC_lift, hP_lift]
  have hdegC' : ((Ctilde.map ψ).map (Polynomial.C : L →+* L[X])).natDegree = d₀ := by
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hdegC]
  have hdegP : ((P.map ψ).map (Polynomial.C : L →+* L[X]) +
      Polynomial.C (Polynomial.X : L[X])).natDegree ≤ BP := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_map_le (le_trans Polynomial.natDegree_map_le hPy1)
    · simp
  have hspC' : ((Ctilde.map ψ).map (Polynomial.C : L →+* L[X])).Splits :=
    hspC.map (Polynomial.C : L →+* L[X])
  have hres := Polynomial.resultant_eq_prod_eval
    ((Ctilde.map ψ).map (Polynomial.C : L →+* L[X]))
    ((P.map ψ).map (Polynomial.C : L →+* L[X]) + Polynomial.C (Polynomial.X : L[X]))
    BP hdegP hspC'
  rw [hdegC'] at hres
  rw [hres, Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective, ← map_pow]
  congr 1
  have hrootsC : ((Ctilde.map ψ).map (Polynomial.C : L →+* L[X])).roots =
      (Ctilde.map ψ).roots.map (Polynomial.C : L →+* L[X]) :=
    (Polynomial.roots_map_of_injective_of_card_eq_natDegree Polynomial.C_injective
      hspC.natDegree_eq_card_roots.symm).symm
  rw [hrootsC, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun η _ => ?_
  simp only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_map]
  have hevC : (P.map ψ).eval₂ (Polynomial.C : L →+* L[X]) (Polynomial.C η) =
      Polynomial.C ((P.map ψ).eval η) := by
    have := Polynomial.hom_eval₂ (P.map ψ) (RingHom.id L) (Polynomial.C : L →+* L[X]) η
    simpa only [RingHom.comp_id, Polynomial.eval₂_id] using this.symm
  rw [hevC, add_comm, Polynomial.eval_map]

private lemma exists_valuationSubring_spec {Lbar : Type*} [Field Lbar]
    (H : Poly2 K) (ψ : Poly2 K →+* Lbar)
    (hψ_zero_iff : ∀ p : Poly2 K, ψ p = 0 ↔ H ∣ p)
    {z₀ y₀ : K} (hH0 : eval2 z₀ y₀ H = 0) :
    ∃ (V : ValuationSubring Lbar) (ψ_V : Poly2 K →+* V),
      (∀ p, ((ψ_V p : V) : Lbar) = ψ p) ∧
      (∀ p, IsLocalRing.residue V (ψ_V p) =
        ((IsLocalRing.residue V).comp ψ_V).comp
          ((Polynomial.C : Poly1 K →+* Poly2 K).comp Polynomial.C) (eval2 z₀ y₀ p)) := by
  classical
  let A_sub : Subring Lbar := ψ.range
  have hev_wd : ∀ p₁ p₂ : Poly2 K, ψ p₁ = ψ p₂ → eval2 z₀ y₀ p₁ = eval2 z₀ y₀ p₂ := by
    intro p₁ p₂ h
    have h0 : ψ (p₁ - p₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨q, hq⟩ := (hψ_zero_iff (p₁ - p₂)).mp h0
    have hev0 : eval2Hom z₀ y₀ (p₁ - p₂) = 0 := by
      rw [hq, map_mul, eval2Hom_apply, hH0, zero_mul]
    rw [map_sub, eval2Hom_apply, eval2Hom_apply] at hev0
    exact sub_eq_zero.mp hev0
  let ev_A : A_sub →+* K :=
    { toFun := fun a => eval2 z₀ y₀ (Classical.choose a.2)
      map_one' := by
        have h1 : ψ (Classical.choose (1 : A_sub).2) = ψ 1 := by
          rw [Classical.choose_spec (1 : A_sub).2, map_one]; rfl
        rw [hev_wd _ _ h1, ← eval2Hom_apply, map_one]
      map_mul' := fun a b => by
        have hm : ψ (Classical.choose (a * b).2) =
            ψ (Classical.choose a.2 * Classical.choose b.2) := by
          rw [Classical.choose_spec (a * b).2, map_mul,
            Classical.choose_spec a.2, Classical.choose_spec b.2]; rfl
        rw [hev_wd _ _ hm, ← eval2Hom_apply, map_mul, eval2Hom_apply, eval2Hom_apply]
      map_zero' := by
        have h0 : ψ (Classical.choose (0 : A_sub).2) = ψ 0 := by
          rw [Classical.choose_spec (0 : A_sub).2, map_zero]; rfl
        rw [hev_wd _ _ h0, ← eval2Hom_apply, map_zero]
      map_add' := fun a b => by
        have ha : ψ (Classical.choose (a + b).2) =
            ψ (Classical.choose a.2 + Classical.choose b.2) := by
          rw [Classical.choose_spec (a + b).2, map_add,
            Classical.choose_spec a.2, Classical.choose_spec b.2]; rfl
        rw [hev_wd _ _ ha, ← eval2Hom_apply, map_add, eval2Hom_apply, eval2Hom_apply] }
  have hev_A_apply : ∀ p : Poly2 K, ev_A ⟨ψ p, ⟨p, rfl⟩⟩ = eval2 z₀ y₀ p := fun p =>
    hev_wd _ _ (Classical.choose_spec (⟨ψ p, ⟨p, rfl⟩⟩ : A_sub).2)
  let I_ev : Ideal A_sub := RingHom.ker ev_A
  have hI_ne_top : I_ev ≠ ⊤ := by
    intro htop
    have h1 : (1 : A_sub) ∈ I_ev := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I_ev hI_ne_top
  let ψ_V : Poly2 K →+* V := ψ.codRestrict V.toSubring fun p => hAV ⟨p, rfl⟩
  refine ⟨V, ψ_V, fun _ => rfl, fun p => ?_⟩
  set c := eval2 z₀ y₀ p
  set q : Poly2 K := p - Polynomial.C (Polynomial.C c)
  have hq0 : eval2 z₀ y₀ q = 0 := by simp [q, c, eval2]
  have hq_ker : (⟨ψ q, ⟨q, rfl⟩⟩ : A_sub) ∈ I_ev := by
    rw [RingHom.mem_ker, hev_A_apply]; exact hq0
  have hq_nonunit : ψ q ∈ (V.nonunits : Set Lbar) := hIV ⟨⟨ψ q, ⟨q, rfl⟩⟩, hq_ker, rfl⟩
  rw [← V.image_maximalIdeal] at hq_nonunit
  obtain ⟨v, hv_max, hv_val⟩ := hq_nonunit
  have hv_eq : ψ_V q = v := Subtype.ext hv_val.symm
  have hπq : IsLocalRing.residue V (ψ_V q) = 0 :=
    (IsLocalRing.residue_eq_zero_iff (ψ_V q)).mpr (hv_eq ▸ hv_max)
  have hsub : IsLocalRing.residue V (ψ_V p) -
      ((IsLocalRing.residue V).comp ψ_V).comp
        ((Polynomial.C : Poly1 K →+* Poly2 K).comp Polynomial.C) c = 0 := by
    simpa [q] using hπq
  exact sub_eq_zero.mp hsub

/-- **Lemma 4.3 (`lemma6_eps_multibranch`):**
Given an irreducible bivariate polynomial `H : Poly2 K` and `C_0 : Poly3 K` with
`not (C H ∣ C_0)` and degree bounds `(A, L_0, B_1)`:
there exist `d_0 <= B_1`, a branch zero-vanishing predicate `isZero : Fin d_0 -> Poly3 K -> Prop`,
and an eliminated polynomial map `W : Poly3 K -> Nat -> Poly2 K` such that:
1. For every `P : Poly3 K` with `degZ3 P <= dPz`, `degTot3 P <= T_P`, `degY1P3 P <= B_P` (`B_P <=
T_P`),
   `not (H ∣ W P B_P)` and `W P B_P` obeys the exact Lemma 4.1 bounds:
   `degZ2 (W P B_P) <= A * B_P + d_0 * dPz` and
   `degY0_2 (W P B_P) + d_0 * B_P <= L_0 * B_P + d_0 * T_P`.
2. At every regular point `(z_0, y_0, y_1)` with `H(z_0, y_0) = 0`, `C_0(z_0, y_0, y_1) = 0`,
   and `(dC_0/dy_1)(z_0, y_0, y_1) != 0`, there is a branch index `alpha : Fin d_0` such that
   simultaneously for ALL `P : Poly3 K` (`degY1P3 P <= B_P`):
   - if `isZero alpha P`, then `P(z_0, y_0, y_1) = 0`;
   - if `not isZero alpha P` and `P(z_0, y_0, y_1) = 0`, then `(W P B_P)(z_0, y_0) = 0`. -/
theorem lemma6_eps_multibranch
    (H : Poly2 K) (hH : Irreducible H)
    (C₀ : Poly3 K) (hndvd : ¬ (Polynomial.C H ∣ C₀))
    {A L₀ B₁ : ℕ}
    (hCz : degZ3 C₀ ≤ A) (hCtot : degTot3 C₀ ≤ L₀) (hCy1 : degY1P3 C₀ ≤ B₁)
    (hBL : B₁ ≤ L₀) :
    ∃ (d₀ : ℕ) (_ : d₀ ≤ B₁)
      (isZero : Fin d₀ → Poly3 K → Prop)
      (W : Poly3 K → ℕ → Poly2 K),
      (∀ (P : Poly3 K) {dPz TP BP : ℕ},
        degZ3 P ≤ dPz → degTot3 P ≤ TP → degY1P3 P ≤ BP → BP ≤ TP →
        ¬ (H ∣ W P BP) ∧
        degZ2 (W P BP) ≤ A * BP + d₀ * dPz ∧
        degY0_2 (W P BP) + d₀ * BP ≤ L₀ * BP + d₀ * TP) ∧
      (∀ (z₀ y₀ y₁ : K),
        eval2 z₀ y₀ H = 0 →
        eval3 z₀ y₀ y₁ C₀ = 0 →
        eval3 z₀ y₀ y₁ C₀.derivative ≠ 0 →
        ∃ α : Fin d₀,
          ∀ (P : Poly3 K) {BP : ℕ}, degY1P3 P ≤ BP →
            (isZero α P → eval3 z₀ y₀ y₁ P = 0) ∧
            (¬ isZero α P → eval3 z₀ y₀ y₁ P = 0 → eval2 z₀ y₀ (W P BP) = 0)) := by
  classical
  -- Step 1: Function field and algebraic closure of the irreducible curve `H = 0`.
  have hH_prime : Prime H := UniqueFactorizationMonoid.irreducible_iff_prime.mp hH
  let IH : Ideal (Poly2 K) := Ideal.span {H}
  have : IH.IsPrime := (Ideal.span_singleton_prime hH.ne_zero).mpr hH_prime
  have : IsDomain (Poly2 K ⧸ IH) := Ideal.Quotient.isDomain IH
  let qmk : Poly2 K →+* (Poly2 K ⧸ IH) := Ideal.Quotient.mk IH
  let ι_RH := domainToAlgClosure (Poly2 K ⧸ IH)
  let Lbar := AlgebraicClosure (FractionRing (Poly2 K ⧸ IH))
  have hι_RH_inj : Function.Injective ι_RH := domainToAlgClosure_injective (Poly2 K ⧸ IH)
  let ψ : Poly2 K →+* Lbar := ι_RH.comp qmk
  have hψ_zero_iff : ∀ p : Poly2 K, ψ p = 0 ↔ H ∣ p := by
    intro p
    change ι_RH (qmk p) = 0 ↔ H ∣ p
    rw [map_eq_zero_iff ι_RH hι_RH_inj]
    change Ideal.Quotient.mk (Ideal.span {H}) p = 0 ↔ H ∣ p
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  -- Step 2: Map `C_0` to `Lbar[Y_1]` and truncate `C_0` to `Ctilde` of degree `d_0`.
  let C₀_bar : Lbar[X] := C₀.map ψ
  have hC₀_bar_ne : C₀_bar ≠ 0 := by
    intro h0
    apply hndvd
    have hcoeff : ∀ j, H ∣ C₀.coeff j := by
      intro j
      rw [← hψ_zero_iff]
      have := congrArg (fun p : Lbar[X] => p.coeff j) h0
      simpa [C₀_bar] using this
    choose q hq using hcoeff
    refine ⟨∑ j ∈ C₀.support, Polynomial.C (q j) * Polynomial.X ^ j, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [C₀.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← Polynomial.C_mul, ← hq j]
  let d₀ : ℕ := C₀_bar.natDegree
  have hd₀_le : d₀ ≤ B₁ := le_trans Polynomial.natDegree_map_le hCy1
  let Ctilde : Poly3 K := truncY1 C₀ d₀
  have hCtilde_z : degZ3 Ctilde ≤ A := le_trans (truncY1_degZ3_le C₀ d₀) hCz
  have hCtilde_tot : degTot3 Ctilde ≤ L₀ := le_trans (truncY1_degTot3_le C₀ d₀) hCtot
  have hCtilde_map_ψ : Ctilde.map ψ = C₀_bar := by
    ext j
    rw [coeff_map, truncY1_coeff]
    split_ifs with hj
    · rw [coeff_map]
    · rw [map_zero]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hH_dvd_hi : ∀ j, d₀ < j → H ∣ C₀.coeff j := by
    intro j hj
    rw [← hψ_zero_iff, ← coeff_map]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hj
  -- Step 3: Enumerate the `d_0` roots of `C_0_bar` in `Lbar` as `rootsVec : Fin d_0 -> Lbar`.
  have hC₀_splits : C₀_bar.Splits := IsAlgClosed.splits C₀_bar
  have hroots_card : C₀_bar.roots.card = d₀ := hC₀_splits.natDegree_eq_card_roots.symm
  let rootsList : List Lbar := C₀_bar.roots.toList
  have hrootsList_len : rootsList.length = d₀ := by
    rw [Multiset.length_toList, hroots_card]
  have hrootsList_coe : (rootsList : Multiset Lbar) = C₀_bar.roots :=
    Multiset.coe_toList C₀_bar.roots
  let rootsVec : Fin d₀ → Lbar := fun α => rootsList.get (α.cast hrootsList_len.symm)
  have hrootsVec_mem : ∀ α : Fin d₀, rootsVec α ∈ C₀_bar.roots := by
    intro α
    rw [← hrootsList_coe, Multiset.mem_coe]
    exact List.get_mem _ _
  have hmem_rootsVec : ∀ η ∈ C₀_bar.roots, ∃ α : Fin d₀, rootsVec α = η := by
    intro η hη
    rw [← hrootsList_coe, Multiset.mem_coe] at hη
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hη
    exact ⟨i.cast hrootsList_len, by simpa [rootsVec] using hi⟩
  -- Define `isZero` and `W`.
  let isZero : Fin d₀ → Poly3 K → Prop := fun α P => (P.map ψ).eval (rootsVec α) = 0
  let mOf : Poly3 K → ℕ := fun P =>
    (C₀_bar.roots.filter (fun η => (P.map ψ).eval η = 0)).card
  let W : Poly3 K → ℕ → Poly2 K := fun P BP => (epsResultant Ctilde P d₀ BP).coeff (mOf P)
  refine ⟨d₀, hd₀_le, isZero, W, ?_, ?_⟩
  · -- Part (1): For every `P` with degree bounds, `¬ (H ∣ W P BP)` and Lemma 4.1 bounds hold.
    intro P dPz TP BP hPz hPtot hPy1 hBT
    have hdeg := sylvester_shaveR1_eps Ctilde P hCtilde_z hCtilde_tot hPz hPtot
      (le_trans hd₀_le hBL) hBT (mOf P)
    refine ⟨?_, hdeg.1, hdeg.2⟩
    -- Show `¬ (H ∣ W P BP)` by showing `ψ (W P BP) ≠ 0` using `epsResultant_map_eq_prod_eval`.
    rw [← hψ_zero_iff]
    have hW_bar : ψ (W P BP) = ((epsResultant Ctilde P d₀ BP).map ψ).coeff (mOf P) := by
      simp [W]
    rw [hW_bar]
    have hR_bar_eq := epsResultant_map_eq_prod_eval ψ Ctilde P
      (by rw [hCtilde_map_ψ]) (by rw [hCtilde_map_ψ]; exact hC₀_splits) hPy1
    rw [hCtilde_map_ψ] at hR_bar_eq
    rw [hR_bar_eq]
    have hcoeff := coeff_filter_zero_card_prod_X_add_C
      (C₀_bar.leadingCoeff ^ BP) C₀_bar.roots (fun η => (P.map ψ).eval η)
    change (Polynomial.C (C₀_bar.leadingCoeff ^ BP) *
      (C₀_bar.roots.map (fun η => Polynomial.X + Polynomial.C ((P.map ψ).eval η))).prod).coeff
        (C₀_bar.roots.filter (fun η => (P.map ψ).eval η = 0)).card ≠ 0
    rw [hcoeff]
    refine mul_ne_zero (pow_ne_zero BP (Polynomial.leadingCoeff_ne_zero.mpr hC₀_bar_ne)) ?_
    intro h0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨η, hη, heq⟩ := h0
    exact (Multiset.mem_filter.mp hη).2 heq
  · -- Part (2): Valuation-ring specialization at any regular point `(z_0, y_0, y_1)`.
    intro z₀ y₀ y₁ hH0 hC0 hCd0
    obtain ⟨V, ψ_V, hψ_V_val, hspec⟩ := exists_valuationSubring_spec H ψ hψ_zero_iff hH0
    let κ := IsLocalRing.ResidueField V
    let π : V →+* κ := IsLocalRing.residue V
    let σ : K →+* κ := (π.comp ψ_V).comp ((Polynomial.C : Poly1 K →+* Poly2 K).comp Polynomial.C)
    have hσ_inj : Function.Injective σ := RingHom.injective σ
    -- Show `Ctilde` agrees with `C_0` at `(z_0, y_0)`.
    have hCtilde_eval_map : Ctilde.map (eval2Hom z₀ y₀) = C₀.map (eval2Hom z₀ y₀) := by
      ext j
      rw [coeff_map, coeff_map, truncY1_coeff]
      split_ifs with hj
      · rfl
      · rw [map_zero]
        symm
        obtain ⟨q, hq⟩ := hH_dvd_hi j (by omega)
        rw [hq, map_mul, eval2Hom_apply, hH0, zero_mul]
    -- Split `C_0_bar.roots` into finite (`R_fin`) and infinite (`R_inf`) roots wrt `V`.
    let R_fin : Multiset Lbar := C₀_bar.roots.filter (fun η => η ∈ V)
    let R_inf : Multiset Lbar := C₀_bar.roots.filter (fun η => η ∉ V)
    let c_fin : Lbar := C₀_bar.leadingCoeff * (R_inf.map (fun η => -η)).prod
    have hsplit_roots : C₀_bar.roots = R_fin + R_inf :=
      (Multiset.filter_add_not (fun η => η ∈ V) C₀_bar.roots).symm
    let liftFin : Lbar → V := fun η => if h : η ∈ V then ⟨η, h⟩ else 0
    let liftInv : Lbar → V := fun η => if h : η⁻¹ ∈ V then ⟨η⁻¹, h⟩ else 0
    have hliftFin_val : ∀ η ∈ R_fin, ((liftFin η : V) : Lbar) = η := by
      intro η hη
      have hm : η ∈ V := (Multiset.mem_filter.mp hη).2
      simp [liftFin, dite_eq_left hm]
    have hliftInv_val : ∀ η ∈ R_inf, ((liftInv η : V) : Lbar) = η⁻¹ := by
      intro η hη
      have hnot : η ∉ V := (Multiset.mem_filter.mp hη).2
      have hinv := (inv_mem_maximalIdeal_of_not_mem V hnot).2.1
      simp [liftInv, dite_eq_left hinv]
    have hliftInv_π : ∀ η ∈ R_inf, π (liftInv η) = 0 := by
      intro η hη
      have hnot : η ∉ V := (Multiset.mem_filter.mp hη).2
      obtain ⟨_, hinv, hmax⟩ := inv_mem_maximalIdeal_of_not_mem V hnot
      rw [IsLocalRing.residue_eq_zero_iff]
      simpa [liftInv, dite_eq_left hinv] using hmax
    -- Build `Q_V ∈ V[Y_1]` lifting `(∏_{R_inf}(1 - η⁻¹ Y_1)) * (∏_{R_fin}(Y_1 - η))`.
    let Q_inf_V : V[X] :=
      (R_inf.map (fun η => (1 : V[X]) - Polynomial.C (liftInv η) * Polynomial.X)).prod
    let Q_fin_V : V[X] :=
      (R_fin.map (fun η => Polynomial.X - Polynomial.C (liftFin η))).prod
    let Q_V : V[X] := Q_inf_V * Q_fin_V
    have hQ_V_sub : Q_V.map V.subtype =
        (R_inf.map (fun η => (1 : Lbar[X]) - Polynomial.C η⁻¹ * Polynomial.X)).prod *
        (R_fin.map (fun η => Polynomial.X - Polynomial.C η)).prod := by
      rw [Polynomial.map_mul, Polynomial.map_multiset_prod, Polynomial.map_multiset_prod,
        Multiset.map_map, Multiset.map_map]
      congr 1
      · congr 1
        refine Multiset.map_congr rfl fun η hη => ?_
        simp [Function.comp_apply, hliftInv_val η hη]
      · congr 1
        refine Multiset.map_congr rfl fun η hη => ?_
        simp [Function.comp_apply, hliftFin_val η hη]
    have hC₀_fac : C₀_bar = Polynomial.C c_fin * Q_V.map V.subtype := by
      rw [hQ_V_sub, ← mul_assoc]
      exact splits_factor_fin_inf V hC₀_splits
    have hQ_V_π : Q_V.map π =
        (R_fin.map (fun η => Polynomial.X - Polynomial.C (π (liftFin η)))).prod := by
      rw [Polynomial.map_mul, map_prod_one_sub_C_mul_X_eq_one π R_inf liftInv hliftInv_π, one_mul,
        Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun η _ => by simp [Function.comp_apply]
    -- Show `Q_V.coeff R_fin.card` is a unit in `V`, hence `c_fin ∈ V`.
    have hQ_π_monic : (Q_V.map π).Monic := by
      rw [hQ_V_π]
      exact Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hQ_π_deg : (Q_V.map π).natDegree = R_fin.card := by
      rw [hQ_V_π]
      have hcard := Polynomial.natDegree_multiset_prod_of_monic
        (R_fin.map (fun η => (Polynomial.X : κ[X]) - Polynomial.C (π (liftFin η))))
        (fun p hp => by
          rw [Multiset.mem_map] at hp
          obtain ⟨η, _, rfl⟩ := hp
          exact Polynomial.monic_X_sub_C _)
      rw [hcard, Multiset.map_map]
      have h1 : R_fin.map (Polynomial.natDegree ∘ fun η =>
          (Polynomial.X : κ[X]) - Polynomial.C (π (liftFin η))) =
          Multiset.replicate R_fin.card 1 := by
        rw [← Multiset.map_const']
        exact Multiset.map_congr rfl fun η _ => by simp [Function.comp_apply]
      rw [h1, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hQ_coeff_π : π (Q_V.coeff R_fin.card) = 1 := by
      rw [← Polynomial.coeff_map, ← hQ_π_deg, Polynomial.coeff_natDegree, hQ_π_monic.leadingCoeff]
    have hQ_coeff_unit : IsUnit (Q_V.coeff R_fin.card) := by
      by_contra hnu
      have hmax : Q_V.coeff R_fin.card ∈ IsLocalRing.maximalIdeal V := by
        rw [IsLocalRing.mem_maximalIdeal]; exact hnu
      have h0 : π (Q_V.coeff R_fin.card) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmax
      rw [hQ_coeff_π] at h0
      exact one_ne_zero h0
    have hc_fin_mem : c_fin ∈ V := by
      have hcoeff_eq : C₀_bar.coeff R_fin.card = c_fin * ((Q_V.coeff R_fin.card : V) : Lbar) := by
        have := congrArg (fun p : Lbar[X] => p.coeff R_fin.card) hC₀_fac
        simpa [Polynomial.coeff_C_mul, Polynomial.coeff_map] using this
      have hmem_lhs : C₀_bar.coeff R_fin.card ∈ V := by
        have : C₀_bar.coeff R_fin.card = ((ψ_V (C₀.coeff R_fin.card) : V) : Lbar) := by
          rw [coeff_map, hψ_V_val]
        rw [this]; exact (ψ_V (C₀.coeff R_fin.card)).2
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hQ_coeff_unit
      have hprod_mem : C₀_bar.coeff R_fin.card * (u : Lbar) ∈ V := V.mul_mem _ _ hmem_lhs u.2
      have hu_val : ((Q_V.coeff R_fin.card : V) : Lbar) * (u : Lbar) = 1 :=
        congrArg Subtype.val hu
      have heq : C₀_bar.coeff R_fin.card * (u : Lbar) = c_fin := by
        rw [hcoeff_eq, mul_assoc, hu_val, mul_one]
      exact heq ▸ hprod_mem
    let c_fin_V : V := ⟨c_fin, hc_fin_mem⟩
    have hCtilde_V : Ctilde.map ψ_V = Polynomial.C c_fin_V * Q_V := by
      apply Polynomial.map_injective V.subtype V.subtype_injective
      rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C]
      have hcomp : V.subtype.comp ψ_V = ψ := RingHom.ext fun p => hψ_V_val p
      rw [hcomp, hCtilde_map_ψ, hC₀_fac]
      rfl
    -- Reduce `Ctilde.map ψ_V` mod `π` and match it with `(C_0.map (eval2Hom z_0 y_0)).map σ`.
    have hC₀_π_eq : (C₀.map (eval2Hom z₀ y₀)).map σ =
        Polynomial.C (π c_fin_V) *
          (R_fin.map (fun η => Polynomial.X - Polynomial.C (π (liftFin η)))).prod := by
      have h1 : (Ctilde.map ψ_V).map π = (C₀.map (eval2Hom z₀ y₀)).map σ := by
        rw [Polynomial.map_map, ← hCtilde_eval_map, Polynomial.map_map]
        congr 1
        exact RingHom.ext fun p => hspec p
      rw [← h1, hCtilde_V, Polynomial.map_mul, Polynomial.map_C, hQ_V_π]
    -- Evaluate at `σ y_1` to find a matching finite root `η* ∈ R_fin`.
    have heval_C₀_π : ((C₀.map (eval2Hom z₀ y₀)).map σ).eval (σ y₁) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
      change σ (eval3 z₀ y₀ y₁ C₀) = 0
      rw [hC0, map_zero]
    have hderiv_C₀_π : ((C₀.map (eval2Hom z₀ y₀)).map σ).derivative.eval (σ y₁) ≠ 0 := by
      rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map,
        Polynomial.eval₂_hom]
      change σ (eval3 z₀ y₀ y₁ C₀.derivative) ≠ 0
      intro h0
      exact hCd0 (hσ_inj (by rw [h0, map_zero]))
    have hc_fin_π_ne : π c_fin_V ≠ 0 := by
      intro h0
      rw [hC₀_π_eq, h0, map_zero, zero_mul, Polynomial.derivative_zero,
        Polynomial.eval_zero] at hderiv_C₀_π
      exact hderiv_C₀_π rfl
    rw [hC₀_π_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, mul_eq_zero] at heval_C₀_π
    have hprod0 := heval_C₀_π.resolve_left hc_fin_π_ne
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
    obtain ⟨η_star, hη_star_fin, hη_star_eq⟩ := hprod0
    have hη_star_π : π (liftFin η_star) = σ y₁ := by
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hη_star_eq
      exact hη_star_eq.symm
    have hη_star_mem : η_star ∈ C₀_bar.roots := (Multiset.mem_filter.mp hη_star_fin).1
    obtain ⟨α_star, hα_star⟩ := hmem_rootsVec η_star hη_star_mem
    -- Now prove both claims simultaneously for EVERY `P : Poly3 K` (`degY1P3 P ≤ BP`).
    refine ⟨α_star, fun P BP hPy1 => ?_⟩
    have hP_π_eval : ((P.map ψ_V).map π).eval (σ y₁) = σ (eval3 z₀ y₀ y₁ P) := by
      have hmap : (P.map ψ_V).map π = (P.map (eval2Hom z₀ y₀)).map σ := by
        rw [Polynomial.map_map, Polynomial.map_map]
        congr 1; exact RingHom.ext fun p => hspec p
      rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom]
      rfl
    have hP_eval_fin : ∀ η ∈ R_fin,
        V.subtype ((P.map ψ_V).eval (liftFin η)) = (P.map ψ).eval η := by
      intro η hη
      have hhom := Polynomial.hom_eval₂ (P.map ψ_V) (RingHom.id V) V.subtype (liftFin η)
      simp only [RingHom.comp_id, ← Polynomial.eval_map, Polynomial.map_map] at hhom
      have hcomp : V.subtype.comp ψ_V = ψ := RingHom.ext fun p => hψ_V_val p
      rw [hcomp, V.coe_subtype, hliftFin_val η hη] at hhom
      exact hhom
    constructor
    · -- (a) Zero branch: `isZero α_star P -> eval3 z_0 y_0 y_1 P = 0`.
      intro hisZ
      have hzero_bar : (P.map ψ).eval η_star = 0 := by
        simpa [isZero, hα_star] using hisZ
      have hzero_V : (P.map ψ_V).eval (liftFin η_star) = 0 :=
        V.subtype_injective (by rw [map_zero, hP_eval_fin η_star hη_star_fin, hzero_bar])
      apply hσ_inj
      rw [map_zero, ← hP_π_eval, ← hη_star_π]
      have hhom := Polynomial.hom_eval₂ (P.map ψ_V) (RingHom.id V) π (liftFin η_star)
      simp only [RingHom.comp_id, ← Polynomial.eval_map, Polynomial.map_id, hzero_V,
        map_zero] at hhom
      exact hhom.symm
    · -- (b) Active branch: `¬ isZero α_star P -> eval3 z_0 y_0 y_1 P = 0` implies
      -- `eval2 z_0 y_0 (W P BP) = 0`.
      intro hnotZ hP0
      have hne_bar : (P.map ψ).eval η_star ≠ 0 := by
        simpa [isZero, hα_star] using hnotZ
      -- Reduce to showing `R_κ.coeff (mOf P) = 0`, where `R_κ = ((epsResultant Ctilde P d_0 BP).map
      -- ψ_V).map π`.
      let R_V : V[X] := (epsResultant Ctilde P d₀ BP).map ψ_V
      let R_κ : κ[X] := R_V.map π
      suffices hRκ : R_κ.coeff (mOf P) = 0 by
        apply hσ_inj
        rw [map_zero, ← hspec (W P BP)]
        simpa [R_κ, R_V, W] using hRκ
      -- Handle `BP = 0` directly (here `d_0 >= 1` because `η_star ∈ C_0_bar.roots`).
      by_cases hBP0 : BP = 0
      · subst hBP0
        have hd₀_pos : 0 < d₀ := by
          rw [← hroots_card]
          exact Multiset.card_pos_iff_exists_mem.mpr ⟨η_star, hη_star_mem⟩
        have hP_const : P = Polynomial.C (P.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hPy1)
        have hm0 : mOf P = 0 := by
          rw [show mOf P = (C₀_bar.roots.filter (fun η => (P.map ψ).eval η = 0)).card from rfl,
            Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro η _ hev
          rw [hP_const, Polynomial.map_C, Polynomial.eval_C] at hev hne_bar
          exact hne_bar hev
        have hR0 : epsResultant Ctilde P d₀ 0 =
            (Polynomial.C (P.coeff 0) + Polynomial.X) ^ d₀ := by
          unfold epsResultant
          rw [Polynomial.resultant_zero_right_deg]
          simp
        rw [hm0]
        change ((((epsResultant Ctilde P d₀ 0).map ψ_V).map π).coeff 0) = 0
        rw [hR0, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add,
          Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, Polynomial.map_X,
          Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, add_zero, hspec (P.coeff 0)]
        have hP0_c : eval2 z₀ y₀ (P.coeff 0) = 0 := by
          rw [hP_const] at hP0
          simpa [eval3, eval2Hom_apply] using hP0
        rw [hP0_c, map_zero, zero_pow (Nat.ne_of_gt hd₀_pos)]
      · -- Case `BP >= 1`: factor `R_V` cleanly in `V[ε]` using `c_fin_V`, `F_inf`, `F_fin`.
        have hBP_pos : 1 ≤ BP := Nat.pos_of_ne_zero hBP0
        let u_inf : Lbar → V := fun η => (-1 : V) ^ BP * (liftInv η) ^ BP
        let v_inf : Lbar → V := fun η =>
          (-1 : V) ^ BP * ∑ j ∈ Finset.range (BP + 1), ψ_V (P.coeff j) * (liftInv η) ^ (BP - j)
        let F_inf : Lbar → V[X] := fun η =>
          Polynomial.C (u_inf η) * Polynomial.X + Polynomial.C (v_inf η)
        let v_fin : Lbar → V := fun η => (P.map ψ_V).eval (liftFin η)
        let F_fin : Lbar → V[X] := fun η => Polynomial.X + Polynomial.C (v_fin η)
        -- First establish the product formula for `R_V` in `V[ε]` via injective `V.subtype`.
        have hR_V_eq : R_V = Polynomial.C (c_fin_V ^ BP) *
            (R_inf.map F_inf).prod * (R_fin.map F_fin).prod := by
          apply Polynomial.map_injective V.subtype V.subtype_injective
          -- LHS = `(epsResultant Ctilde P d_0 BP).map ψ`
          have hLHS : R_V.map V.subtype =
              Polynomial.C (C₀_bar.leadingCoeff ^ BP) *
                (C₀_bar.roots.map (fun η => Polynomial.X +
                  Polynomial.C ((P.map ψ).eval η))).prod := by
            have hcomp : V.subtype.comp ψ_V = ψ := RingHom.ext fun p => hψ_V_val p
            have h1 : R_V.map V.subtype = (epsResultant Ctilde P d₀ BP).map ψ := by
              rw [Polynomial.map_map, hcomp]
            rw [h1]
            have hR := epsResultant_map_eq_prod_eval ψ Ctilde P
              (by rw [hCtilde_map_ψ]) (by rw [hCtilde_map_ψ]; exact hC₀_splits) hPy1
            rwa [hCtilde_map_ψ] at hR
          rw [hLHS, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_multiset_prod, Polynomial.map_multiset_prod,
            Multiset.map_map, Multiset.map_map, hsplit_roots, Multiset.map_add, Multiset.prod_add]
          -- Show `(R_fin.map F_fin).prod.map V.subtype = (R_fin.map (X + C (P(η)))).prod`.
          have hfin_eq :
              (R_fin.map (Polynomial.map V.subtype ∘ F_fin)).prod =
              (R_fin.map (fun η => Polynomial.X + Polynomial.C ((P.map ψ).eval η))).prod := by
            congr 1
            refine Multiset.map_congr rfl fun η hη => ?_
            simp only [Function.comp_apply, F_fin, Polynomial.map_add, Polynomial.map_X,
              Polynomial.map_C, v_fin, hP_eval_fin η hη]
          -- Show `C (c_fin^BP) * (R_inf.map F_inf).prod.map V.subtype = C (lc^BP) * (R_inf.map (X +
          -- C (P(η)))).prod`.
          have hinf_eq :
              Polynomial.C (V.subtype (c_fin_V ^ BP)) *
                (R_inf.map (Polynomial.map V.subtype ∘ F_inf)).prod =
              Polynomial.C (C₀_bar.leadingCoeff ^ BP) *
                (R_inf.map (fun η => Polynomial.X + Polynomial.C ((P.map ψ).eval η))).prod := by
            have hcfin_pow : V.subtype (c_fin_V ^ BP) =
                C₀_bar.leadingCoeff ^ BP * (R_inf.map (fun η => (-η) ^ BP)).prod := by
              simp only [map_pow, V.coe_subtype, c_fin_V, c_fin, mul_pow,
                Multiset.prod_map_pow]
            rw [hcfin_pow, map_mul, mul_assoc]
            congr 1
            rw [map_multiset_prod, Multiset.map_map, ← Multiset.prod_map_mul]
            congr 1
            refine Multiset.map_congr rfl fun η hη => ?_
            have hη_ne : η ≠ 0 :=
              (inv_mem_maximalIdeal_of_not_mem V (Multiset.mem_filter.mp hη).2).1
            have hv_inf_val : V.subtype (v_inf η) =
                (-1 : Lbar) ^ BP * ((η⁻¹) ^ BP * (P.map ψ).eval η) := by
              have hPdeg_bar : (P.map ψ).natDegree ≤ BP := le_trans Polynomial.natDegree_map_le hPy1
              rw [inv_pow_mul_eval_eq_sum (P.map ψ) hPdeg_bar hη_ne]
              simp only [v_inf, map_mul, map_sum, map_pow, map_neg, map_one,
                V.coe_subtype, hψ_V_val, hliftInv_val η hη, coeff_map]
            have hu_inf_val : V.subtype (u_inf η) = (-1 : Lbar) ^ BP * (η⁻¹) ^ BP := by
              simp only [u_inf, map_mul, map_pow, map_neg, map_one,
                V.coe_subtype, hliftInv_val η hη]
            have hcancel_η : (-η) ^ BP * ((-1 : Lbar) ^ BP * (η⁻¹) ^ BP) = 1 := by
              rw [neg_eq_neg_one_mul η, mul_pow]
              have h1 : ((-1 : Lbar) ^ BP) * ((-1 : Lbar) ^ BP) = 1 := by
                rw [← mul_pow]; norm_num
              have h2 : η ^ BP * (η⁻¹) ^ BP = 1 := by
                rw [← mul_pow, mul_inv_cancel₀ hη_ne, one_pow]
              calc (-1 : Lbar) ^ BP * η ^ BP * ((-1 : Lbar) ^ BP * (η⁻¹) ^ BP)
                  = ((-1 : Lbar) ^ BP * (-1 : Lbar) ^ BP) * (η ^ BP * (η⁻¹) ^ BP) := by ring
                _ = 1 * 1 := by rw [h1, h2]
                _ = 1 := one_mul 1
            simp only [Function.comp_apply, F_inf, Polynomial.map_add, Polynomial.map_mul,
              Polynomial.map_C, Polynomial.map_X, hu_inf_val, hv_inf_val]
            rw [mul_add, ← mul_assoc, ← map_mul, hcancel_η, map_one, one_mul, ← map_mul]
            congr 2
            calc (-η) ^ BP * ((-1 : Lbar) ^ BP * ((η⁻¹) ^ BP * (P.map ψ).eval η))
                = ((-η) ^ BP * ((-1 : Lbar) ^ BP * (η⁻¹) ^ BP)) * (P.map ψ).eval η := by ring
              _ = 1 * (P.map ψ).eval η := by rw [hcancel_η]
              _ = (P.map ψ).eval η := one_mul _
          rw [hfin_eq, hinf_eq]; ring
        -- Map `R_V` through `π : V ->+* κ`.
        have hR_κ_eq : R_κ = Polynomial.C (π c_fin_V ^ BP) *
            (R_inf.map (fun η => Polynomial.C (π (v_inf η)))).prod *
            (R_fin.map (fun η => Polynomial.X + Polynomial.C (π (v_fin η)))).prod := by
          change R_V.map π = _
          rw [hR_V_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow,
            Polynomial.map_multiset_prod, Polynomial.map_multiset_prod,
            Multiset.map_map, Multiset.map_map]
          congr 1
          · congr 1; congr 1
            refine Multiset.map_congr rfl fun η hη => ?_
            have hu0 : π (u_inf η) = 0 := by
              simp only [u_inf, map_mul, map_pow, hliftInv_π η hη,
                zero_pow (Nat.ne_of_gt hBP_pos), mul_zero]
            simp [Function.comp_apply, F_inf, hu0]
          · congr 1
            refine Multiset.map_congr rfl fun η _ => by
              simp [Function.comp_apply, F_fin]
        -- Subcase 1a: Some infinite root `η_0 ∈ R_inf` has `(P.map ψ).eval η_0 = 0`.
        by_cases hinf_zero : ∃ η₀ ∈ R_inf, (P.map ψ).eval η₀ = 0
        · obtain ⟨η₀, hη₀_inf, hη₀_zero⟩ := hinf_zero
          have hη₀_ne : η₀ ≠ 0 :=
            (inv_mem_maximalIdeal_of_not_mem V (Multiset.mem_filter.mp hη₀_inf).2).1
          have hv0_V : v_inf η₀ = 0 := by
            apply V.subtype_injective
            rw [map_zero]
            have hPdeg_bar : (P.map ψ).natDegree ≤ BP := le_trans Polynomial.natDegree_map_le hPy1
            have hv_val : V.subtype (v_inf η₀) =
                (-1 : Lbar) ^ BP * ((η₀⁻¹) ^ BP * (P.map ψ).eval η₀) := by
              rw [inv_pow_mul_eval_eq_sum (P.map ψ) hPdeg_bar hη₀_ne]
              simp only [v_inf, map_mul, map_sum, map_pow, map_neg, map_one,
                V.coe_subtype, hψ_V_val, hliftInv_val η₀ hη₀_inf, coeff_map]
            rw [hv_val, hη₀_zero, mul_zero, mul_zero]
          have hprod_inf0 : (R_inf.map (fun η => Polynomial.C (π (v_inf η)))).prod = 0 := by
            apply Multiset.prod_eq_zero
            rw [Multiset.mem_map]
            exact ⟨η₀, hη₀_inf, by rw [hv0_V, map_zero, map_zero]⟩
          rw [hR_κ_eq, hprod_inf0, mul_zero, zero_mul, Polynomial.coeff_zero]
        · -- Subcase 1b: No infinite root vanishes on `P`, so all `mOf P` zero-roots lie in `R_fin`,
          -- disjoint from `η_star`, giving `X ^ (mOf P + 1) ∣ R_κ`.
          push Not at hinf_zero
          let Z_P : Multiset Lbar := C₀_bar.roots.filter (fun η => (P.map ψ).eval η = 0)
          have hZ_eq_fin : Z_P = R_fin.filter (fun η => (P.map ψ).eval η = 0) := by
            change C₀_bar.roots.filter (fun η => (P.map ψ).eval η = 0) = _
            conv_lhs => rw [hsplit_roots]
            rw [Multiset.filter_add]
            have hinf_nil : R_inf.filter (fun η => (P.map ψ).eval η = 0) = 0 := by
              rw [Multiset.filter_eq_nil]
              exact fun η hη => hinf_zero η hη
            rw [hinf_nil, add_zero]
          have hZ_le_fin : Z_P ≤ R_fin := by
            rw [hZ_eq_fin]; exact Multiset.filter_le _ _
          have hη_not_Z : η_star ∉ Z_P := by
            intro hmem
            exact hne_bar (Multiset.mem_filter.mp hmem).2
          have hZ_cons_le : η_star ::ₘ Z_P ≤ R_fin := by
            rw [Multiset.le_iff_count]
            intro x
            by_cases hx : x = η_star
            · rw [hx]
              have hcz : Multiset.count η_star Z_P = 0 := Multiset.count_eq_zero.mpr hη_not_Z
              have hcf : 1 ≤ Multiset.count η_star R_fin :=
                Multiset.count_pos.mpr hη_star_fin
              simpa [hcz] using hcf
            · rw [Multiset.count_cons_of_ne hx]
              exact Multiset.le_iff_count.mp hZ_le_fin x
          have hzero_on_S : ∀ η ∈ (η_star ::ₘ Z_P), π (v_fin η) = 0 := by
            intro η hη
            rcases Multiset.mem_cons.mp hη with hηeq | hηZ
            · -- At `η_star`: `π (v_fin η_star) = σ (eval3 z_0 y_0 y_1 P) = 0`.
              rw [hηeq]
              have hhom := Polynomial.hom_eval₂ (P.map ψ_V) (RingHom.id V) π (liftFin η_star)
              simp only [RingHom.comp_id, ← Polynomial.eval_map, Polynomial.map_id] at hhom
              change π ((P.map ψ_V).eval (liftFin η_star)) = 0
              rw [hhom, hη_star_π, hP_π_eval, hP0, map_zero]
            · -- At `η ∈ Z_P`: `(P.map ψ).eval η = 0`, so `v_fin η = 0`.
              have hη_fin : η ∈ R_fin := Multiset.mem_of_le hZ_le_fin hηZ
              have hv0 : v_fin η = 0 := V.subtype_injective (by
                rw [map_zero, hP_eval_fin η hη_fin]
                exact (Multiset.mem_filter.mp hηZ).2)
              rw [hv0, map_zero]
          have hdvd_fin := X_pow_dvd_multiset_prod_X_add_C R_fin (fun η => π (v_fin η))
            (η_star ::ₘ Z_P) hZ_cons_le hzero_on_S
          rw [Multiset.card_cons] at hdvd_fin
          have hdvd_R : (Polynomial.X : κ[X]) ^ (mOf P + 1) ∣ R_κ := by
            rw [hR_κ_eq]
            exact dvd_mul_of_dvd_right hdvd_fin _
          exact coeff_eq_zero_of_X_pow_succ_dvd hdvd_R

end Lemma6

end Papers.grand_capacity_rs
