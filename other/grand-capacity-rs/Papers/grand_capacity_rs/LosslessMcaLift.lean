module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.LosslessMcaSubspace

import Mathlib.Tactic

/-!
# Theorems 2.1 and 4.8: Characteristic-Free Lossless Multi-Row Lift and Master Theorem

Proves Theorem 2.1 (`mcaLift_pair_to_multiRow`) lifting uniform scalar list and affine-pair
bounds `(L, P)` to sharp `P / q` linear and affine `m`-row correlated-agreement bounds under
`P < q`, `L * P <= q`, and `L * (L + 1) / 2 < q`, together with Theorem 4.8
(`grandCapacity_full_mRow_mca_verR`) and its entry-point alias
`grandCapacityRS_versionR_master`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 4: Direct Far-Word, Parallel-Line, and Affine-Coset Lift (Steps A-D) -/

section FarWordLift

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- **Step A (Projective Pair Bound `≤ P` from Affine Pair Bound `≤ P` when `P < q`):**
For any non-CA 2D plane `Pl ≤ (D → F)` on `D' ⊆ D.attach` (`T ≤ D'.card`), changing basis to put a
far word `b' =
  a + z_far • b` at infinity shows that `Pl` has at most `P` good 1D lines (no `+1`). -/
theorem goodLines_card_le_of_dim2_aff {D : Finset F} {K T P : ℕ}
    (hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P)
    (hPq : P < Fintype.card F)
    (D' : Finset D) (hD'T : T ≤ D'.card)
    (Pl : Submodule F (D → F)) (hPl2 : Module.finrank F Pl = 2)
    (hnoCA : ¬ HasSubspaceCA D' K T Pl) :
    ((projLines F Pl).filter fun ℓ =>
      HasSubspaceCA D' K T (ℓ.map Pl.subtype)).card ≤ P := by
  classical
  let b : Module.Basis (Fin 2) F Pl := Module.finBasisOfFinrankEq F Pl hPl2
  let u₀ : F → F := fun x => if hx : x ∈ D then (b 0).1 ⟨x, hx⟩ else 0
  let u₁ : F → F := fun x => if hx : x ∈ D then (b 1).1 ⟨x, hx⟩ else 0
  let D_F : Finset F := D'.image Subtype.val
  have hDF_sub : D_F ⊆ D := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨x', hx'⟩, _, rfl⟩; exact hx'
  have hDF_card : D_F.card = D'.card := Finset.card_image_of_injective D' Subtype.val_injective
  have hnoPair : ¬ HasPairCA D_F K T u₀ u₁ := by
    rintro ⟨S_F, hSF_sub, hSF_T, f₀, f₁, hf₀, hf₁, hag⟩
    apply hnoCA
    let S : Finset D := D'.filter fun x => x.1 ∈ S_F
    have hS_card : S.card = S_F.card := by
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
      rcases Finset.mem_image.mp (hSF_sub hx) with ⟨x', hx'D', rfl⟩
      exact ⟨x', Finset.mem_filter.mpr ⟨hx'D', hx⟩, rfl⟩
    let φ : Pl →ₗ[F] F[X] := b.constr F ![f₀, f₁]
    refine ⟨S, Finset.filter_subset _ _, by omega, φ, ?_, ?_⟩
    · intro w
      have hdecomp : w = (b.repr w 0) • b 0 + (b.repr w 1) • b 1 := by
        have h := b.sum_repr w
        rw [Fin.sum_univ_two] at h; exact h.symm
      rw [hdecomp, map_add, map_smul, map_smul]
      have h0 : φ (b 0) = f₀ := by simp [φ]
      have h1 : φ (b 1) = f₁ := by simp [φ]
      rw [h0, h1, ← Polynomial.C_mul', ← Polynomial.C_mul']
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hf₀
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hf₁
    · intro w x hx
      have hxSF : x.1 ∈ S_F := (Finset.mem_filter.mp hx).2
      have hdecomp : w = (b.repr w 0) • b 0 + (b.repr w 1) • b 1 := by
        have h := b.sum_repr w
        rw [Fin.sum_univ_two] at h; exact h.symm
      have hval : w.1 x = b.repr w 0 * u₀ x.1 + b.repr w 1 * u₁ x.1 := by
        have hv := congrArg (fun z : Pl => z.1 x) hdecomp
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hv
        simp only [u₀, u₁, dite_eq_left x.2]
        exact hv
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul]
      have h0 : φ (b 0) = f₀ := by simp [φ]
      have h1 : φ (b 1) = f₁ := by simp [φ]
      rw [h0, h1, ← Polynomial.C_mul', ← Polynomial.C_mul', Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        (hag x.1 hxSF).1, (hag x.1 hxSF).2, hval]
  -- Pick a far affine shift `z_far : F` (exists since `|badAffineShifts| ≤ P < q`).
  have hbad_lt : (badAffineShifts D_F K T u₀ u₁).card < Fintype.card F :=
    lt_of_le_of_lt (hP_aff D_F hDF_sub (hDF_card ▸ hD'T) u₀ u₁ hnoPair) hPq
  obtain ⟨z_far, hz_far⟩ : ∃ z : F, z ∉ badAffineShifts D_F K T u₀ u₁ := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card
      (fun z _ => hall z : Finset.univ ⊆ badAffineShifts D_F K T u₀ u₁)
    rw [Finset.card_univ] at hle; omega
  -- Change basis to `(u₀', u₁') := (u₁, u₀ + z_far • u₁)`: `u₁'` is far and has no pair CA with
  -- `u₀'`.
  let u₀' : F → F := u₁
  let u₁' : F → F := fun x => u₀ x + z_far * u₁ x
  have hu₁'_far : ¬ ∃ f : F[X], f.natDegree < K ∧ T ≤ (agreeSet D_F u₁' f).card := by
    intro hgood
    apply hz_far
    unfold badAffineShifts
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩
  have hnoPair' : ¬ HasPairCA D_F K T u₀' u₁' := by
    rintro ⟨S_F, hSF_sub, hSF_T, g₀, g₁, hg₀, hg₁, hag⟩
    apply hnoPair
    refine ⟨S_F, hSF_sub, hSF_T, g₁ - Polynomial.C z_far * g₀, g₀, ?_, hg₀, ?_⟩
    · refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
        (max_lt hg₁ (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hg₀))
    · intro x hx
      have h0 := (hag x hx).1
      have h1 := (hag x hx).2
      refine ⟨?_, h0⟩
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, h1, h0]
      dsimp only [u₀', u₁']
      ring
  -- Map each good 1D line `ℓ` injectively into `badAffineShifts D_F K T u₀' u₁'`.
  let GoodL := (projLines F Pl).filter fun ℓ => HasSubspaceCA D' K T (ℓ.map Pl.subtype)
  have hex_gen : ∀ ℓ ∈ GoodL, ∃ w : Pl, w ∈ ℓ ∧ w ≠ 0 ∧ IsGoodWordD D' K T w.1 := by
    intro ℓ hℓ
    have hℓ1 : Module.finrank F ℓ = 1 := (mem_projLines ℓ).mp (Finset.mem_filter.mp hℓ).1
    have hmap1 : Module.finrank F (ℓ.map Pl.subtype) = 1 := by
      rw [← hℓ1]
      exact (Submodule.equivMapOfInjective Pl.subtype Subtype.val_injective ℓ).finrank_eq.symm
    obtain ⟨v, hv_map, hv0, hgood⟩ :=
      (hasSubspaceCA_iff_isGoodLine hmap1).mp (Finset.mem_filter.mp hℓ).2
    rcases Submodule.mem_map.mp hv_map with ⟨w, hwℓ, rfl⟩
    exact ⟨w, hwℓ, fun h0 => hv0 (congrArg Subtype.val h0), hgood⟩
  choose gen hgen using hex_gen
  let e₀' : Pl := b 1
  let e₁' : Pl := b 0 + z_far • b 1
  let c0 : Pl → F := fun w => b.repr w 1 - b.repr w 0 * z_far
  let c1 : Pl → F := fun w => b.repr w 0
  have hdecomp' : ∀ w : Pl, c0 w • e₀' + c1 w • e₁' = w := by
    intro w
    have h := b.sum_repr w
    rw [Fin.sum_univ_two] at h
    calc c0 w • e₀' + c1 w • e₁'
        = b.repr w 0 • b 0 + b.repr w 1 • b 1 := by
          dsimp only [c0, c1, e₀', e₁']
          module
      _ = w := h
  have hc0_ne : ∀ ℓ : {ℓ // ℓ ∈ GoodL}, c0 (gen ℓ.1 ℓ.2) ≠ 0 := by
    intro ℓ hc0
    set w := gen ℓ.1 ℓ.2
    have hw_ne : w ≠ 0 := (hgen ℓ.1 ℓ.2).2.1
    have hw_eq : c1 w • e₁' = w := by
      have hd := hdecomp' w; rw [hc0, zero_smul, zero_add] at hd; exact hd
    have hc1_ne : c1 w ≠ 0 := by
      intro hc1; apply hw_ne; rw [← hw_eq, hc1, zero_smul]
    have he₁'_good : IsGoodWordD D' K T e₁'.1 := by
      have hg : IsGoodWordD D' K T (c1 w • e₁'.1) := by
        have hval : c1 w • e₁'.1 = w.1 := congrArg Subtype.val hw_eq
        rw [hval]; exact (hgen ℓ.1 ℓ.2).2.2
      exact (isGoodWordD_smul D' hc1_ne).mp hg
    obtain ⟨f, hf_deg, hf_ag⟩ := he₁'_good
    apply hu₁'_far
    refine ⟨f, hf_deg, ?_⟩
    have hsub : ((D'.filter fun x => f.eval x.1 =
      e₁'.1 x).image Subtype.val) ⊆ agreeSet D_F u₁' f := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x', (Finset.mem_filter.mp hx').1, rfl⟩,
        ?_⟩
      have hfx := (Finset.mem_filter.mp hx').2
      rw [hfx]
      simp only [e₁', u₁', u₀, u₁, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, dite_eq_left x'.2]
    have himg_card : ((D'.filter fun x => f.eval x.1 = e₁'.1 x).image Subtype.val).card =
        (D'.filter fun x => f.eval x.1 = e₁'.1 x).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    unfold agreeCountD at hf_ag
    exact le_trans hf_ag (by rw [← himg_card]; exact Finset.card_le_card hsub)
  let slope : {ℓ // ℓ ∈ GoodL} → F := fun ℓ => c1 (gen ℓ.1 ℓ.2) * (c0 (gen ℓ.1 ℓ.2))⁻¹
  have hslope_mem : ∀ ℓ : {ℓ // ℓ ∈ GoodL}, slope ℓ ∈ badAffineShifts D_F K T u₀' u₁' := by
    intro ℓ
    set w := gen ℓ.1 ℓ.2
    have h0ne : c0 w ≠ 0 := hc0_ne ℓ
    have hscaled : (c0 w)⁻¹ • w = e₀' + slope ℓ • e₁' := by
      conv_lhs => arg 2; rw [← hdecomp' w]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h0ne, one_smul, mul_comm]
    have hgood_sc : IsGoodWordD D' K T (e₀' + slope ℓ • e₁').1 := by
      have h1 : IsGoodWordD D' K T ((c0 w)⁻¹ • w.1) :=
        (isGoodWordD_smul D' (inv_ne_zero h0ne)).mpr (hgen ℓ.1 ℓ.2).2.2
      have hval : ((c0 w)⁻¹ • w).1 = (e₀' + slope ℓ • e₁').1 := congrArg Subtype.val hscaled
      rwa [← hval]
    obtain ⟨f, hf_deg, hf_ag⟩ := hgood_sc
    unfold badAffineShifts
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_deg, ?_⟩
    have hsub : ((D'.filter fun x => f.eval x.1 = (e₀' + slope ℓ • e₁').1 x).image Subtype.val) ⊆
        agreeSet D_F (fun x => u₀' x + slope ℓ * u₁' x) f := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x', (Finset.mem_filter.mp hx').1, rfl⟩,
        ?_⟩
      have hfx := (Finset.mem_filter.mp hx').2
      rw [hfx]
      simp only [e₀', e₁', u₀', u₁', u₀, u₁, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, dite_eq_left x'.2]
    have himg_card : ((D'.filter fun x => f.eval x.1 =
      (e₀' + slope ℓ • e₁').1 x).image Subtype.val).card =
        (D'.filter fun x => f.eval x.1 = (e₀' + slope ℓ • e₁').1 x).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    unfold agreeCountD at hf_ag
    exact le_trans hf_ag (by rw [← himg_card]; exact Finset.card_le_card hsub)
  have hslope_inj : Function.Injective slope := by
    intro ℓ₁ ℓ₂ heq
    apply Subtype.ext
    set w₁ := gen ℓ₁.1 ℓ₁.2
    set w₂ := gen ℓ₂.1 ℓ₂.2
    have h1ne : c0 w₁ ≠ 0 := hc0_ne ℓ₁
    have h2ne : c0 w₂ ≠ 0 := hc0_ne ℓ₂
    have hsc1 : (c0 w₁)⁻¹ • w₁ = e₀' + slope ℓ₁ • e₁' := by
      conv_lhs => arg 2; rw [← hdecomp' w₁]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1ne, one_smul, mul_comm]
    have hsc2 : (c0 w₂)⁻¹ • w₂ = e₀' + slope ℓ₂ • e₁' := by
      conv_lhs => arg 2; rw [← hdecomp' w₂]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h2ne, one_smul, mul_comm]
    have hlin : w₂ = (c0 w₂ * (c0 w₁)⁻¹) • w₁ := by
      rw [mul_smul, hsc1, heq, ← hsc2, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
    have hw₂_in1 : w₂ ∈ ℓ₁.1 := by rw [hlin]; exact ℓ₁.1.smul_mem _ (hgen ℓ₁.1 ℓ₁.2).1
    have hsp2 : Submodule.span F {w₂} = ℓ₂.1 :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hgen ℓ₂.1 ℓ₂.2).1))
        (by rw [finrank_span_singleton (hgen ℓ₂.1 ℓ₂.2).2.1,
          (mem_projLines ℓ₂.1).mp (Finset.mem_filter.mp ℓ₂.2).1])
    rw [← hsp2]
    exact (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₂_in1))
      (by rw [finrank_span_singleton (hgen ℓ₂.1 ℓ₂.2).2.1,
        (mem_projLines ℓ₁.1).mp (Finset.mem_filter.mp ℓ₁.2).1])).symm
  calc GoodL.card
      = (GoodL.attach.image slope).card := by
          rw [Finset.card_image_of_injective _ hslope_inj, Finset.card_attach]
    _ ≤ (badAffineShifts D_F K T u₀' u₁').card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun ℓ _ => hslope_mem ℓ)
    _ ≤ P := hP_aff D_F hDF_sub (hDF_card ▸ hD'T) u₀' u₁' hnoPair'

open Classical in
/-- **Pencil bound:** In any non-CA subspace `V` (`dim V = d ≥ 3`), every `(d - 2)`-space `W ≤ V`
lies in at most `L * P` CA hyperplanes of `V`. -/
theorem pencil_ca_hyperplanes_le {D : Finset F} {K T L P : ℕ}
    (hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L)
    (hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P)
    (hPq : P < Fintype.card F)
    (hL2 : L * (L + 1) / 2 < Fintype.card F)
    (V : Submodule F (D → F)) (hnoCA : ¬ HasSubspaceCA D.attach K T V)
    (W : Submodule F V) (hW : Module.finrank F W + 2 = Module.finrank F V) :
    ((projHyperplanes F V).filter fun H => W ≤ H ∧
      HasSubspaceCA D.attach K T (H.map V.subtype)).card ≤
      L * P := by
  classical
  let H_ca := (projHyperplanes F V).filter fun H => W ≤ H ∧
    HasSubspaceCA D.attach K T (H.map V.subtype)
  let W_D : Submodule F (D → F) := W.map V.subtype
  have hex_wit : ∀ H ∈ H_ca, ∃ (S : Finset D) (φ : ↥(H.map V.subtype) →ₗ[F] F[X]),
      T ≤ S.card ∧ (∀ w, (φ w).natDegree < K) ∧ ∀ w, ∀ x ∈ S, (φ w).eval x.1 = w.1 x := by
    intro H hH
    obtain ⟨S, _, hST, φ, hdeg, hag⟩ := (Finset.mem_filter.mp hH).2.2
    exact ⟨S, φ, hST, hdeg, hag⟩
  choose S_wit h_exφ using hex_wit
  choose φ_wit h_wit_spec using h_exφ
  let resW : {H // H ∈ H_ca} → (W_D →ₗ[F] F[X]) := fun H =>
    (φ_wit H.1 H.2).comp (Submodule.inclusion (Submodule.map_mono (Finset.mem_filter.mp H.2).2.1))
  let Φ_W : Finset (W_D →ₗ[F] F[X]) := H_ca.attach.image resW
  have hΦ_card : Φ_W.card ≤ L := by
    refine subspace_ca_repr_card_le hL_bound hL2 W_D Φ_W fun φ hφ => ?_
    rcases Finset.mem_image.mp hφ with ⟨⟨H, hH⟩, _, rfl⟩
    have hsp := h_wit_spec H hH
    refine ⟨fun w => hsp.2.1 ⟨w.1, Submodule.map_mono (Finset.mem_filter.mp hH).2.1 w.2⟩, ?_⟩
    refine le_trans hsp.1 (Finset.card_le_card fun x hx => ?_)
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun w => ?_⟩
    exact hsp.2.2 ⟨w.1, Submodule.map_mono (Finset.mem_filter.mp hH).2.1 w.2⟩ x hx
  obtain ⟨Pl, hcompl⟩ := Submodule.exists_isCompl W
  have hPl_dim : Module.finrank F Pl = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W Pl
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot] at h; omega
  let Pl_D : Submodule F (D → F) := Pl.map V.subtype
  have hPlD_dim : Module.finrank F Pl_D = 2 := by
    rw [← hPl_dim]
    exact (Submodule.equivMapOfInjective V.subtype Subtype.val_injective Pl).finrank_eq.symm
  have hfiber : ∀ φ ∈ Φ_W, (H_ca.attach.filter fun H => resW H = φ).card ≤ P := by
    intro φ hφ
    let D' : Finset D := D.attach.filter fun x => ∀ w : W_D, (φ w).eval x.1 = w.1 x
    rcases Finset.mem_image.mp hφ with ⟨⟨H₀, hH₀⟩, _, rfl⟩
    have hD'_T : T ≤ D'.card := by
      have hsp := h_wit_spec H₀ hH₀
      refine le_trans hsp.1 (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun w =>
          hsp.2.2 ⟨w.1, Submodule.map_mono (Finset.mem_filter.mp hH₀).2.1 w.2⟩ x hx⟩)
    have hPl_noCA : ¬ HasSubspaceCA D' K T Pl_D := by
      rintro ⟨S', hS'D', hS'T, ψ, hψ_deg, hψ_ag⟩
      apply hnoCA
      let e_sum : (W × Pl) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl W Pl hcompl
      let eW : W ≃ₗ[F] W_D := Submodule.equivMapOfInjective V.subtype Subtype.val_injective W
      let ePl : Pl ≃ₗ[F] Pl_D := Submodule.equivMapOfInjective V.subtype Subtype.val_injective Pl
      let Ψ_sum : (W × Pl) →ₗ[F] F[X] :=
        ((resW ⟨H₀, hH₀⟩).comp eW.toLinearMap).coprod (ψ.comp ePl.toLinearMap)
      let Ψ_V : V →ₗ[F] F[X] := Ψ_sum.comp e_sum.symm.toLinearMap
      have hH₀_sp := h_wit_spec H₀ hH₀
      refine ⟨S', fun x _ => Finset.mem_attach _ x, hS'T, Ψ_V, ?_, ?_⟩
      · intro v
        set wp := e_sum.symm v
        change (resW ⟨H₀, hH₀⟩ (eW wp.1) + ψ (ePl wp.2)).natDegree < K
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (hψ_deg _))
        exact hH₀_sp.2.1 ⟨(eW wp.1).1,
          Submodule.map_mono (Finset.mem_filter.mp hH₀).2.1 (eW wp.1).2⟩
      · intro v x hx
        set wp := e_sum.symm v
        have hv_eq : (wp.1 : V).1 + (wp.2 : V).1 = v.1 :=
          congrArg Subtype.val (e_sum.apply_symm_apply v)
        have hxD' : x ∈ D' := hS'D' hx
        have hW_ag : (resW ⟨H₀, hH₀⟩ (eW wp.1)).eval x.1 = (eW wp.1).1 x :=
          (Finset.mem_filter.mp hxD').2 (eW wp.1)
        have hPl_ag : (ψ (ePl wp.2)).eval x.1 = (ePl wp.2).1 x := hψ_ag (ePl wp.2) x hx
        change (resW ⟨H₀, hH₀⟩ (eW wp.1) + ψ (ePl wp.2)).eval x.1 = v.1 x
        rw [Polynomial.eval_add, hW_ag, hPl_ag, ← hv_eq]
        rfl
    let mapLine : {H // H ∈ H_ca} → Submodule F Pl_D := fun H =>
      ((H.1 ⊓ Pl).map V.subtype).comap Pl_D.subtype
    have hmap_good : ∀ H ∈ H_ca.attach.filter (fun H => resW H = resW ⟨H₀, hH₀⟩),
        mapLine H ∈ (projLines F Pl_D).filter fun ℓ => HasSubspaceCA D' K T (ℓ.map Pl_D.subtype)
          := by
      intro H hH_flt
      have hH_mem := H.2
      have hH_dim : Module.finrank F H.1 + 1 = Module.finrank F V :=
        (mem_projHyperplanes H.1).mp (Finset.mem_filter.mp hH_mem).1
      have hWH : W ≤ H.1 := (Finset.mem_filter.mp hH_mem).2.1
      have hHsup : H.1 ⊔ Pl = ⊤ := by
        rw [eq_top_iff, ← hcompl.sup_eq_top]; exact sup_le_sup_right hWH Pl
      have hinf1 : Module.finrank F ↥(H.1 ⊓ Pl) = 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq H.1 Pl
        rw [hHsup, finrank_top, hPl_dim] at h; omega
      have hmap_sub : (mapLine H).map Pl_D.subtype = (H.1 ⊓ Pl).map V.subtype := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right]
        exact Submodule.map_mono inf_le_right
      refine Finset.mem_filter.mpr ⟨(mem_projLines _).mpr ?_, ?_⟩
      · have h1 : Module.finrank F ↥((mapLine H).map Pl_D.subtype) = Module.finrank F (mapLine H) :=
          (Submodule.equivMapOfInjective
            Pl_D.subtype Subtype.val_injective (mapLine H)).finrank_eq.symm
        have h2 : Module.finrank F ↥((H.1 ⊓ Pl).map V.subtype) = Module.finrank F ↥(H.1 ⊓ Pl) :=
          (Submodule.equivMapOfInjective V.subtype Subtype.val_injective (H.1 ⊓ Pl)).finrank_eq.symm
        rw [← h1, hmap_sub, h2, hinf1]
      · rw [hmap_sub]
        have hsp := h_wit_spec H.1 hH_mem
        have hS_sub : S_wit H.1 hH_mem ⊆ D' := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun w => ?_⟩
          have hreq : resW H = resW ⟨H₀, hH₀⟩ := (Finset.mem_filter.mp hH_flt).2
          rw [← hreq]
          exact hsp.2.2 ⟨w.1, Submodule.map_mono hWH w.2⟩ x hx
        refine ⟨S_wit H.1 hH_mem, hS_sub, hsp.1,
          (φ_wit H.1 hH_mem).comp (Submodule.inclusion (Submodule.map_mono inf_le_left)),
          fun w => hsp.2.1 ⟨w.1, Submodule.map_mono inf_le_left w.2⟩,
          fun w x hx => hsp.2.2 ⟨w.1, Submodule.map_mono inf_le_left w.2⟩ x hx⟩
    have hmap_inj : Set.InjOn mapLine ((H_ca.attach.filter fun H => resW H =
      resW ⟨H₀, hH₀⟩) : Set _) := by
      intro H₁ _ H₂ _ heq
      apply Subtype.ext
      have h1 : (H₁.1 ⊓ Pl).map V.subtype = (H₂.1 ⊓ Pl).map V.subtype := by
        have hm := congrArg (fun ℓ => ℓ.map Pl_D.subtype) heq
        have hs : ∀ H : {H // H ∈ H_ca}, (mapLine H).map Pl_D.subtype =
          (H.1 ⊓ Pl).map V.subtype := by
          intro H; rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right]
          exact Submodule.map_mono inf_le_right
        rwa [hs H₁, hs H₂] at hm
      have hinf_eq : H₁.1 ⊓ Pl = H₂.1 ⊓ Pl :=
        Submodule.map_injective_of_injective Subtype.val_injective h1
      have hH_eq : ∀ H : {H // H ∈ H_ca}, W ⊔ (H.1 ⊓ Pl) = H.1 := by
        intro H
        have hWH : W ≤ H.1 := (Finset.mem_filter.mp H.2).2.1
        have hH_dim : Module.finrank F H.1 + 1 = Module.finrank F V :=
          (mem_projHyperplanes H.1).mp (Finset.mem_filter.mp H.2).1
        have hHsup : H.1 ⊔ Pl = ⊤ := by
          rw [eq_top_iff, ← hcompl.sup_eq_top]; exact sup_le_sup_right hWH Pl
        have hinf1 : Module.finrank F ↥(H.1 ⊓ Pl) = 1 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq H.1 Pl
          rw [hHsup, finrank_top, hPl_dim] at h; omega
        have hdisj : W ⊓ (H.1 ⊓ Pl) = ⊥ := by
          rw [← inf_assoc, inf_eq_left.mpr hWH, hcompl.inf_eq_bot]
        apply Submodule.eq_of_le_of_finrank_eq (sup_le hWH inf_le_left)
        have h := Submodule.finrank_sup_add_finrank_inf_eq W (H.1 ⊓ Pl)
        rw [hdisj, finrank_bot, add_zero, hinf1] at h; omega
      rw [← hH_eq H₁, hinf_eq, hH_eq H₂]
    calc (H_ca.attach.filter fun H => resW H = resW ⟨H₀, hH₀⟩).card
        = ((H_ca.attach.filter fun H => resW H = resW ⟨H₀, hH₀⟩).image mapLine).card :=
          (Finset.card_image_of_injOn hmap_inj).symm
      _ ≤ ((projLines F Pl_D).filter fun ℓ => HasSubspaceCA D' K T (ℓ.map Pl_D.subtype)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmap_good)
      _ ≤ P := goodLines_card_le_of_dim2_aff hP_aff hPq D' hD'_T Pl_D hPlD_dim hPl_noCA
  have hsum := Finset.card_eq_sum_card_fiberwise (f := resW) (s := H_ca.attach) (t := Φ_W)
    (fun H _ => Finset.mem_image.mpr ⟨H, Finset.mem_attach _ H, rfl⟩)
  rw [Finset.card_attach] at hsum
  calc H_ca.card
      = ∑ φ ∈ Φ_W, (H_ca.attach.filter fun H => resW H = φ).card := hsum
    _ ≤ ∑ _φ ∈ Φ_W, P := Finset.sum_le_sum hfiber
    _ = Φ_W.card * P := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L * P := Nat.mul_le_mul_right P hΦ_card

open Classical in
/-- Existence of a non-CA hyperplane in any non-CA subspace `V` of dimension `≥ 3`. -/
lemma exists_nonCA_hyperplane {D : Finset F} {K T L P : ℕ}
    (hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L)
    (hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P)
    (hPq : P < Fintype.card F)
    (hL2 : L * (L + 1) / 2 < Fintype.card F)
    (hLP : L * P ≤ Fintype.card F)
    (V : Submodule F (D → F)) (hd3 : 3 ≤ Module.finrank F V)
    (hnoCA : ¬ HasSubspaceCA D.attach K T V) :
    ∃ H ∈ projHyperplanes F V, ¬ HasSubspaceCA D.attach K T (H.map V.subtype) := by
  classical
  set d := Module.finrank F V
  let b : Module.Basis (Fin d) F V := Module.finBasis F V
  let W : Submodule F V := Submodule.span F (Set.range fun i : Fin (d - 2) => b ⟨i.1, by omega⟩)
  have hW_dim : Module.finrank F W + 2 = d := by
    have hinj : Function.Injective (fun i : Fin (d - 2) => (⟨i.1, by omega⟩ : Fin d)) :=
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)
    have hli : LinearIndependent F (fun i : Fin (d - 2) => b ⟨i.1, by omega⟩) :=
      b.linearIndependent.comp _ hinj
    rw [finrank_span_eq_card hli, Fintype.card_fin]; omega
  have htot := card_projHyperplanes_containing_codim2 W hW_dim
  have hca := pencil_ca_hyperplanes_le hL_bound hP_aff hPq hL2 V hnoCA W hW_dim
  let AllH := (projHyperplanes F V).filter fun H => W ≤ H
  let CAH := (projHyperplanes F V).filter fun H => W ≤ H ∧
    HasSubspaceCA D.attach K T (H.map V.subtype)
  have htot' : AllH.card = Fintype.card F + 1 := htot
  have hca' : CAH.card ≤ L * P := hca
  have hlt : CAH.card < AllH.card := by omega
  obtain ⟨H, hH_mem⟩ : (AllH \ CAH).Nonempty := by
    have hsub : CAH ⊆ AllH := fun H hH =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH).1, (Finset.mem_filter.mp hH).2.1⟩
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard0 : (AllH \ CAH).card = 0 := by rw [hemp]; simp
    rw [Finset.card_sdiff_of_subset hsub] at hcard0
    omega
  have hH_all := (Finset.mem_sdiff.mp hH_mem).1
  have hH_not := (Finset.mem_sdiff.mp hH_mem).2
  refine ⟨H, (Finset.mem_filter.mp hH_all).1, fun hca_H =>
    hH_not (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH_all).1,
      (Finset.mem_filter.mp hH_all).2, hca_H⟩)⟩

/-- **Step B (Existence of a Far Word in Any Non-CA Subspace `V`):**
Whenever `P < q`, `L * P ≤ q`, and `L * (L + 1) / 2 < q`, every non-CA subspace `V ≤ (D → F)`
contains a far word `v ∈ V` (`¬ IsGoodWordD D.attach K T v`). -/
theorem exists_far_word {D : Finset F} {K T L P : ℕ}
    (hK : 1 ≤ K) (hTD : T ≤ D.card)
    (hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L)
    (hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P)
    (hPq : P < Fintype.card F)
    (hL2 : L * (L + 1) / 2 < Fintype.card F)
    (hLP : L * P ≤ Fintype.card F) :
    ∀ d : ℕ, ∀ (V : Submodule F (D → F)), Module.finrank F V = d →
      ¬ HasSubspaceCA D.attach K T V →
      ∃ v ∈ V, ¬ IsGoodWordD D.attach K T v := by
  classical
  intro d
  induction d with
  | zero =>
    intro V hVd hnoCA
    exfalso
    apply hnoCA
    refine ⟨D.attach, Finset.Subset.rfl, by simpa using hTD, 0, ?_, ?_⟩
    · intro w; simp only [LinearMap.zero_apply, Polynomial.natDegree_zero]; exact hK
    · intro w x _
      have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hVd
      have hw0 : w.1 = 0 := hbot ▸ w.2
      simp [hw0]
  | succ d' ih =>
    intro V hVd hnoCA
    by_cases hd1 : d' = 0
    · have hV1 : Module.finrank F V = 1 := by omega
      obtain ⟨w, hw0⟩ :=
        Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank F V)
      refine ⟨w.1, w.2, fun hgood => hnoCA ?_⟩
      exact (hasSubspaceCA_iff_isGoodLine hV1).mpr ⟨w.1, w.2, fun h0 => hw0 (Subtype.ext h0), hgood⟩
    · by_cases hd2 : d' = 1
      · have hV2 : Module.finrank F V = 2 := by omega
        let GoodL := (projLines F V).filter fun ℓ => HasSubspaceCA D.attach K T (ℓ.map V.subtype)
        have hGoodL_le : GoodL.card ≤ P :=
          goodLines_card_le_of_dim2_aff hP_aff hPq D.attach (by simpa using hTD) V hV2 hnoCA
        have hAll_card : (projLines F V).card = Fintype.card F + 1 := by
          rw [card_projLines_eq, hV2, projCount_two]
        have hlt : GoodL.card < (projLines F V).card := by omega
        obtain ⟨ℓ, hℓ_mem⟩ : ((projLines F V) \ GoodL).Nonempty := by
          have hsub : GoodL ⊆ projLines F V := Finset.filter_subset _ _
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have h0 : ((projLines F V) \ GoodL).card = 0 := by rw [hemp]; simp
          rw [Finset.card_sdiff_of_subset hsub] at h0
          omega
        have hℓ_line : ℓ ∈ projLines F V := (Finset.mem_sdiff.mp hℓ_mem).1
        have hℓ_noCA : ¬ HasSubspaceCA D.attach K T (ℓ.map V.subtype) := fun hca =>
          (Finset.mem_sdiff.mp hℓ_mem).2 (Finset.mem_filter.mpr ⟨hℓ_line, hca⟩)
        have hℓ1 : Module.finrank F ℓ = 1 := (mem_projLines ℓ).mp hℓ_line
        have hmap1 : Module.finrank F (ℓ.map V.subtype) = 1 := by
          rw [← hℓ1]
          exact (Submodule.equivMapOfInjective V.subtype Subtype.val_injective ℓ).finrank_eq.symm
        obtain ⟨w, hw0⟩ :=
          Module.finrank_pos_iff_exists_ne_zero.mp
            (by omega : 0 < Module.finrank F (ℓ.map V.subtype))
        have hwV : w.1 ∈ V := by
          rcases Submodule.mem_map.mp w.2 with ⟨x, _, hx⟩
          rw [← hx]; exact x.2
        refine ⟨w.1, hwV, fun hgood => hℓ_noCA ?_⟩
        exact (hasSubspaceCA_iff_isGoodLine hmap1).mpr
          ⟨w.1, w.2, fun h0 => hw0 (Subtype.ext h0), hgood⟩
      · have hd3 : 3 ≤ Module.finrank F V := by omega
        obtain ⟨H, hH_mem, hH_noCA⟩ :=
          exists_nonCA_hyperplane hL_bound hP_aff hPq hL2 hLP V hd3 hnoCA
        have hH_dim : Module.finrank F H = d' := by
          have := (mem_projHyperplanes H).mp hH_mem; omega
        have hHD_dim : Module.finrank F (H.map V.subtype) = d' := by
          rw [← hH_dim]
          exact (Submodule.equivMapOfInjective V.subtype Subtype.val_injective H).finrank_eq.symm
        obtain ⟨v, hvH, hv_far⟩ := ih (H.map V.subtype) hHD_dim hH_noCA
        rcases Submodule.mem_map.mp hvH with ⟨w, _, rfl⟩
        exact ⟨w.1, w.2, hv_far⟩

open Classical in
/-- **Parallel-Line Coset Bound (`goodInCoset_card_mul_q_le_of_far`):**
If a subspace `W ≤ (D → F)` contains a far word `v ∈ W`, then for ANY shift `u₀ : D → F`, the
affine coset `u₀ + W` satisfies `|close(u₀ + W)| * q ≤ P * |W|`. -/
lemma goodInCoset_card_mul_q_le_of_far {D : Finset F} {K T P : ℕ}
    (hK : 1 ≤ K) (hTD : T ≤ D.card)
    (hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P)
    (W : Submodule F (D → F)) (u₀ : D → F)
    (v : D → F) (hvW : v ∈ W) (hv_far : ¬ IsGoodWordD D.attach K T v) :
    ((Finset.univ : Finset W).filter fun w => IsGoodWordD D.attach K T (u₀ + w.1)).card *
        Fintype.card F ≤
      P * Fintype.card W := by
  classical
  set q := Fintype.card F
  have hv_ne : v ≠ 0 := by
    intro h0; subst h0
    exact hv_far (isGoodWordD_zero D.attach hK (by simpa using hTD))
  let vW : W := ⟨v, hvW⟩
  have hvW_ne : vW ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val h0)
  let Lv : Submodule F W := Submodule.span F {vW}
  have hLv1 : Module.finrank F Lv = 1 := finrank_span_singleton hvW_ne
  have hcard_quot : Fintype.card (W ⧸ Lv) * q = Fintype.card W := by
    have hdim := Submodule.finrank_quotient_add_finrank Lv
    rw [Module.card_eq_pow_finrank (K := F) (V := W ⧸ Lv),
      Module.card_eq_pow_finrank (K := F) (V := W), ← pow_succ, ← hLv1, hdim]
  let GoodW : Finset W := Finset.univ.filter fun w => IsGoodWordD D.attach K T (u₀ + w.1)
  let extD : (D → F) → (F → F) := fun g x => if hx : x ∈ D then g ⟨x, hx⟩ else 0
  have hfiber : ∀ y : W ⧸ Lv, (GoodW.filter fun w => Lv.mkQ w = y).card ≤ P := by
    intro y
    obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective Lv y
    let a_fn : F → F := extD (u₀ + w₀.1)
    let b_fn : F → F := extD v
    have hnoPair : ¬ HasPairCA D K T a_fn b_fn := by
      rintro ⟨S, hSD, hST, _, f₁, _, hf₁_deg, hag⟩
      apply hv_far
      refine ⟨f₁, hf₁_deg, ?_⟩
      have hcard_eq : (D.attach.filter fun x : D => x.1 ∈ S).card = S.card := by
        refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hSD hx⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩)
      unfold agreeCountD
      refine le_trans (by omega : T ≤ (D.attach.filter fun x : D => x.1 ∈ S).card)
        (Finset.card_le_card fun x hx => ?_)
      have hxS : x.1 ∈ S := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
      have h := (hag x.1 hxS).2
      simp only [b_fn, extD, dite_eq_left x.2] at h
      exact h
    -- Map each `w` in the fiber to the unique scalar `z : F` with `w = w₀ + z • vW`.
    have hex_z : ∀ w ∈ GoodW.filter (fun w => Lv.mkQ w = Lv.mkQ w₀), ∃ z : F, w = w₀ + z • vW := by
      intro w hw
      have hmk : Lv.mkQ (w - w₀) = 0 := by
        rw [map_sub, (Finset.mem_filter.mp hw).2, sub_self]
      have hmem : w - w₀ ∈ Lv := (Submodule.Quotient.mk_eq_zero Lv).mp hmk
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨z, by rw [hz]; abel⟩
    choose zOf hzOf using hex_z
    let S_fib := GoodW.filter (fun w => Lv.mkQ w = Lv.mkQ w₀)
    let toZ : {w // w ∈ S_fib} → F := fun w => zOf w.1 w.2
    have htoZ_inj : Function.Injective toZ := by
      intro w₁ w₂ heq
      apply Subtype.ext
      have h1 := hzOf w₁.1 w₁.2
      have h2 := hzOf w₂.1 w₂.2
      dsimp only [toZ] at heq
      rw [h1, h2, heq]
    have htoZ_mem : ∀ w : {w // w ∈ S_fib}, toZ w ∈ badAffineShifts D K T a_fn b_fn := by
      intro w
      have hgood : IsGoodWordD D.attach K T (u₀ + w.1.1) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).2
      obtain ⟨f, hf_deg, hf_ag⟩ := hgood
      unfold badAffineShifts
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_deg, ?_⟩
      have hw_eq : w.1.1 = w₀.1 + toZ w • v := congrArg Subtype.val (hzOf w.1 w.2)
      have hsub : ((D.attach.filter fun x : D => f.eval x.1 = (u₀ + w.1.1) x).image Subtype.val) ⊆
          agreeSet D (fun x => a_fn x + toZ w * b_fn x) f := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
        refine Finset.mem_filter.mpr ⟨x'.2, ?_⟩
        have hfx := (Finset.mem_filter.mp hx').2
        rw [hfx, hw_eq]
        simp only [a_fn, b_fn, extD, dite_eq_left x'.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have himg_card : ((D.attach.filter fun x : D => f.eval x.1 =
        (u₀ + w.1.1) x).image Subtype.val).card =
          (D.attach.filter fun x : D => f.eval x.1 = (u₀ + w.1.1) x).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      unfold agreeCountD at hf_ag
      exact le_trans hf_ag (by rw [← himg_card]; exact Finset.card_le_card hsub)
    calc S_fib.card
        = (S_fib.attach.image toZ).card := by
            rw [Finset.card_image_of_injective _ htoZ_inj, Finset.card_attach]
      _ ≤ (badAffineShifts D K T a_fn b_fn).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr fun w _ => htoZ_mem w)
      _ ≤ P := hP_aff D Finset.Subset.rfl hTD a_fn b_fn hnoPair
  have hsum : GoodW.card ≤ Fintype.card (W ⧸ Lv) * P := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun w => Lv.mkQ w) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc ∑ y : W ⧸ Lv, (GoodW.filter fun w => Lv.mkQ w = y).card
        ≤ ∑ _y : W ⧸ Lv, P := Finset.sum_le_sum fun y _ => hfiber y
      _ = Fintype.card (W ⧸ Lv) * P := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc GoodW.card * q
      ≤ (Fintype.card (W ⧸ Lv) * P) * q := Nat.mul_le_mul_right q hsum
    _ = P * (Fintype.card (W ⧸ Lv) * q) := by ring
    _ = P * Fintype.card W := by rw [hcard_quot]

open Classical in
/-- **Step C (Subspace Linear Count):**
In any non-CA subspace `V ≤ (D → F)`, the number of `T`-close vectors in `V` satisfies
`|close(V)| * q ≤ P * |V|`. -/
theorem goodVectors_card_mul_q_le {D : Finset F} {K T L P : ℕ}
    (hK : 1 ≤ K) (hTD : T ≤ D.card)
    (hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L)
    (hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P)
    (hPq : P < Fintype.card F)
    (hL2 : L * (L + 1) / 2 < Fintype.card F)
    (hLP : L * P ≤ Fintype.card F)
    (V : Submodule F (D → F)) (hV_noCA : ¬ HasSubspaceCA D.attach K T V) :
    ((Finset.univ : Finset V).filter fun v => IsGoodWordD D.attach K T v.1).card *
        Fintype.card F ≤
      P * Fintype.card V := by
  obtain ⟨v, hvV, hv_far⟩ := exists_far_word hK hTD hL_bound hP_aff hPq hL2 hLP
    (Module.finrank F V) V rfl hV_noCA
  have h := goodInCoset_card_mul_q_le_of_far hK hTD hP_aff V 0 v hvV hv_far
  simpa only [zero_add] using h

end FarWordLift

/-! ## Section 5: Linear and Affine `P / q` Lift Theorems and Master Theorem -/

section MainLift

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- Finset of linear combination vectors `r ∈ F^m` for which `∑ r_i u_i` is `T`-close to `RS[D, K]`.
-/
@[expose] noncomputable def badLinearShifts {m : ℕ} (D : Finset F) (K T : ℕ) (u : Fin m → F → F) :
    Finset (Fin m → F) :=
  Finset.univ.filter fun r : Fin m → F =>
    ∃ f : F[X], f.natDegree < K ∧
      T ≤ (agreeSet D (fun x => ∑ i : Fin m, r i * u i x) f).card

open Classical in
/-- Finset of affine combination vectors `r ∈ F^k` for which `u₀ + ∑ r_i u_i` is `T`-close to `RS[D,
K]`. -/
@[expose] noncomputable def badAffineCombShifts {k : ℕ} (D : Finset F) (K T : ℕ)
    (u₀ : F → F) (u : Fin k → F → F) : Finset (Fin k → F) :=
  Finset.univ.filter fun r : Fin k → F =>
    ∃ f : F[X], f.natDegree < K ∧
      T ≤ (agreeSet D (fun x => u₀ x + ∑ i : Fin k, r i * u i x) f).card

/-- **Step C (Linear `P / q` Lift, `mcaLift_linear`):**
For ANY `m : ℕ` and ANY `u : Fin m → F → F` with `¬ HasCA D K T u`:
`(badLinearShifts D K T u).card * q ≤ P * q ^ m`. -/
theorem mcaLift_linear {m : ℕ} (D : Finset F) {K T L P : ℕ}
    (hK : 1 ≤ K) (hKT : K ≤ T) (hTD : T ≤ D.card)
    (hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L)
    (hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P)
    (hPq : P < Fintype.card F)
    (hL2 : L * (L + 1) / 2 < Fintype.card F)
    (hLP : L * P ≤ Fintype.card F)
    (u : Fin m → F → F) (hnoCA : ¬ HasCA D K T u) :
    (badLinearShifts D K T u).card * Fintype.card F ≤ P * (Fintype.card F) ^ m := by
  classical
  unfold badLinearShifts
  set q := Fintype.card F
  let Tu : (Fin m → F) →ₗ[F] (D → F) :=
    { toFun := fun r x => ∑ i : Fin m, r i * u i x.1
      map_add' := fun r₁ r₂ => by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c r => by ext x; simp [mul_assoc, Finset.mul_sum] }
  let V : Submodule F (D → F) := LinearMap.range Tu
  have hV_noCA : ¬ HasSubspaceCA D.attach K T V :=
    fun h => hnoCA ((hasSubspaceCA_range_iff_hasCA D hK hKT u).mp h)
  have hdim_sum : Module.finrank F V + Module.finrank F (LinearMap.ker Tu) = m := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Tu
    rwa [Module.finrank_fin_fun] at hrk
  have hcard_prod : Fintype.card V * Fintype.card (LinearMap.ker Tu) = q ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V),
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker Tu), ← pow_add, hdim_sum]
  let GoodV : Finset V := Finset.univ.filter fun v : V => IsGoodWordD D.attach K T v.1
  have hGoodV : GoodV.card * q ≤ P * Fintype.card V := by
    convert goodVectors_card_mul_q_le hK hTD hL_bound hP_aff hPq hL2 hLP V hV_noCA
  let BadR : Finset (Fin m → F) := Finset.univ.filter fun r : Fin m → F =>
    ∃ f : F[X], f.natDegree < K ∧
      T ≤ (agreeSet D (fun x => ∑ i : Fin m, r i * u i x) f).card
  let toV : (Fin m → F) → V := fun r => ⟨Tu r, ⟨r, rfl⟩⟩
  have hmaps_R : ∀ r ∈ BadR, toV r ∈ GoodV := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨f, hf_deg, hf_ag⟩ := (Finset.mem_filter.mp hr).2
    refine ⟨f, hf_deg, ?_⟩
    have heq_c : (agreeSet D (fun x => ∑ i : Fin m, r i * u i x) f).card =
        agreeCountD D.attach (toV r).1 f := by
      unfold agreeSet agreeCountD
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    omega
  have hfiber_R : ∀ v ∈ GoodV, (BadR.filter fun r => toV r =
    v).card ≤ Fintype.card (LinearMap.ker Tu) := by
    intro v _
    rcases v.2 with ⟨r₀, hr₀⟩
    have hsub : (BadR.filter fun r => toV r = v) ⊆
        (Finset.univ : Finset (LinearMap.ker Tu)).image (fun k => r₀ + k.1) := by
      intro r hr
      have heq_v : Tu r = Tu r₀ := by
        have h1 : (toV r).1 = v.1 := congrArg Subtype.val (Finset.mem_filter.mp hr).2
        rw [hr₀]; exact h1
      refine Finset.mem_image.mpr ⟨⟨r - r₀, by rw [LinearMap.mem_ker, map_sub, heq_v, sub_self]⟩,
        Finset.mem_univ _, by simp⟩
    calc (BadR.filter fun r => toV r = v).card
        ≤ ((Finset.univ : Finset (LinearMap.ker Tu)).image (fun k => r₀ + k.1)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (LinearMap.ker Tu)).card := Finset.card_image_le
      _ = Fintype.card (LinearMap.ker Tu) := Finset.card_univ
  have hBadR_le : BadR.card ≤ GoodV.card * Fintype.card (LinearMap.ker Tu) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := toV) hmaps_R]
    calc ∑ v ∈ GoodV, (BadR.filter fun r => toV r = v).card
        ≤ ∑ _v ∈ GoodV, Fintype.card (LinearMap.ker Tu) := Finset.sum_le_sum hfiber_R
      _ = GoodV.card * Fintype.card (LinearMap.ker Tu) := by rw [Finset.sum_const, smul_eq_mul]
  calc BadR.card * q
      ≤ (GoodV.card * Fintype.card (LinearMap.ker Tu)) * q := Nat.mul_le_mul_right q hBadR_le
    _ = (GoodV.card * q) * Fintype.card (LinearMap.ker Tu) := by ring
    _ ≤ (P * Fintype.card V) * Fintype.card (LinearMap.ker Tu) := Nat.mul_le_mul_right _ hGoodV
    _ = P * (Fintype.card V * Fintype.card (LinearMap.ker Tu)) := by ring
    _ = P * q ^ m := by rw [hcard_prod]

open Classical in
/-- Corollary of `mcaLift_linear` for `1 ≤ m`: `(badLinearShifts D K T u).card ≤ P * q^(m - 1)`. -/
lemma mcaLift_linear_pow_pred {m : ℕ} (hm : 1 ≤ m) (D : Finset F) {K T P : ℕ}
    {u : Fin m → F → F}
    (h : (badLinearShifts D K T u).card * Fintype.card F ≤ P * (Fintype.card F) ^ m) :
    (badLinearShifts D K T u).card ≤ P * (Fintype.card F) ^ (m - 1) := by
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hpow : q ^ m = q ^ (m - 1) * q := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1, pow_succ]
  rw [hpow, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h hq_pos

open Classical in
/-- **Step D (Sharp Affine `P / q` Lift, `mcaLift_affine`):**
For EVERY `k : ℕ`, EVERY `(u₀, u)` with `¬ HasCA D K T (Fin.cons u₀ u)`:
`(badAffineCombShifts D K T u₀ u).card * q ≤ P * q ^ k` (exact `P / q`, zero `(q - 1)` loss). -/
theorem mcaLift_affine {k : ℕ} (D : Finset F) {K T L P : ℕ}
    (hK : 1 ≤ K) (hKT : K ≤ T) (hTD : T ≤ D.card)
    (hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L)
    (hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P)
    (hPq : P < Fintype.card F)
    (hL2 : L * (L + 1) / 2 < Fintype.card F)
    (hLP : L * P ≤ Fintype.card F)
    (u₀ : F → F) (u : Fin k → F → F) (hnoCA : ¬ HasCA D K T (Fin.cons u₀ u)) :
    (badAffineCombShifts D K T u₀ u).card * Fintype.card F ≤ P * (Fintype.card F) ^ k := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := card_field_ge_two
  let u₀D : D → F := fun x => u₀ x.1
  let Tu : (Fin k → F) →ₗ[F] (D → F) :=
    { toFun := fun r x => ∑ i : Fin k, r i * u i x.1
      map_add' := fun r₁ r₂ => by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c r => by ext x; simp [mul_assoc, Finset.mul_sum] }
  let Tfull : (Fin (k + 1) → F) →ₗ[F] (D → F) :=
    { toFun := fun r x => ∑ i : Fin (k + 1), r i * Fin.cons (α := fun _ => F → F) u₀ u i x.1
      map_add' := fun r₁ r₂ => by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c r => by ext x; simp [mul_assoc, Finset.mul_sum] }
  let W' : Submodule F (D → F) := LinearMap.range Tu
  let V : Submodule F (D → F) := LinearMap.range Tfull
  have hV_noCA : ¬ HasSubspaceCA D.attach K T V :=
    fun h => hnoCA ((hasSubspaceCA_range_iff_hasCA D hK hKT (Fin.cons u₀ u)).mp h)
  have hV_eq : V = Submodule.span F {u₀D} ⊔ W' := by
    ext g
    constructor
    · rintro ⟨r, rfl⟩
      have hdecomp : Tfull r = r 0 • u₀D + Tu (fun i => r i.succ) := by
        ext x
        change ∑ i : Fin (k + 1), r i * Fin.cons (α := fun _ => F → F) u₀ u i x.1 =
          r 0 * u₀ x.1 + ∑ i : Fin k, r i.succ * u i x.1
        rw [Fin.sum_univ_succ]
        simp
      rw [hdecomp]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        ⟨fun i => r i.succ, rfl⟩
    · intro hg
      rcases Submodule.mem_sup.mp hg with ⟨a, ha, b, ⟨r, rfl⟩, rfl⟩
      rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
      refine ⟨Fin.cons (α := fun _ => F) c r, ?_⟩
      ext x
      change ∑ i : Fin (k + 1),
          Fin.cons (α := fun _ => F) c r i * Fin.cons (α := fun _ => F → F) u₀ u i x.1 =
        c * u₀ x.1 + ∑ i : Fin k, r i * u i x.1
      rw [Fin.sum_univ_succ]
      simp
  let GoodCoset : Finset W' := Finset.univ.filter fun w : W' => IsGoodWordD D.attach K T (u₀D + w.1)
  -- Core coset inequality: `GoodCoset.card * q ≤ P * Fintype.card W'`.
  have hCoset : GoodCoset.card * q ≤ P * Fintype.card W' := by
    by_cases hfar : ∃ v ∈ W', ¬ IsGoodWordD D.attach K T v
    · obtain ⟨v, hvW', hv_far⟩ := hfar
      convert goodInCoset_card_mul_q_le_of_far hK hTD hP_aff W' u₀D v hvW' hv_far
    · push Not at hfar
      -- Every word of `W'` is close; hence `u₀D ∉ W'` (else `V = W'` has a far word).
      have hu₀_not : u₀D ∉ W' := by
        intro hu₀_mem
        have hVW' : V = W' := by
          rw [hV_eq, sup_eq_right]
          exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀_mem)
        obtain ⟨v, hvV, hv_far⟩ := exists_far_word hK hTD hL_bound hP_aff hPq hL2 hLP
          (Module.finrank F V) V rfl hV_noCA
        exact hv_far (hfar v (hVW' ▸ hvV))
      -- Bijection `φ_bij : F × W' ≃ V` sending `(c, w) ↦ c • u₀D + w`.
      have hmemV : ∀ (c : F) (w : W'), c • u₀D + w.1 ∈ V := fun c w => by
        rw [hV_eq]
        exact Submodule.add_mem_sup
          (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))) w.2
      let φ_map : F × W' → V := fun cw => ⟨cw.1 • u₀D + cw.2.1, hmemV cw.1 cw.2⟩
      have hφ_inj : Function.Injective φ_map := by
        rintro ⟨c₁, w₁⟩ ⟨c₂, w₂⟩ heq
        have hval : c₁ • u₀D + w₁.1 = c₂ • u₀D + w₂.1 := congrArg Subtype.val heq
        have hc_eq : c₁ = c₂ := by
          by_contra hne
          have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
          have hdiff : (c₁ - c₂) • u₀D = w₂.1 - w₁.1 := by
            calc (c₁ - c₂) • u₀D
                = (c₁ • u₀D + w₁.1) - c₂ • u₀D - w₁.1 := by module
              _ = (c₂ • u₀D + w₂.1) - c₂ • u₀D - w₁.1 := by rw [hval]
              _ = w₂.1 - w₁.1 := by module
          have hu_in : u₀D ∈ W' := by
            have h1 : (c₁ - c₂)⁻¹ • (w₂.1 - w₁.1) = u₀D := by
              rw [← hdiff, smul_smul, inv_mul_cancel₀ hsub_ne, one_smul]
            rw [← h1]
            exact W'.smul_mem _ (W'.sub_mem w₂.2 w₁.2)
          exact hu₀_not hu_in
        subst hc_eq
        have hw_eq : w₁.1 = w₂.1 := add_left_cancel hval
        exact Prod.ext rfl (Subtype.ext hw_eq)
      have hφ_surj : Function.Surjective φ_map := by
        intro v
        have hv : v.1 ∈ Submodule.span F {u₀D} ⊔ W' := (SetLike.ext_iff.mp hV_eq v.1).mp v.2
        rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, hab⟩
        rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
        exact ⟨(c, ⟨b, hb⟩), Subtype.ext hab⟩
      let e_bij : (F × W') ≃ V := Equiv.ofBijective φ_map ⟨hφ_inj, hφ_surj⟩
      have hV_card : Fintype.card V = q * Fintype.card W' := by
        rw [← Fintype.card_congr e_bij, Fintype.card_prod]
      -- Count `GoodV` via `e_bij`: `GoodV.card = |W'| + (q - 1) * GoodCoset.card`.
      let GoodV : Finset V := Finset.univ.filter fun v : V => IsGoodWordD D.attach K T v.1
      let GoodProd : Finset (F × W') :=
        Finset.univ.filter fun cw : F × W' => IsGoodWordD D.attach K T (cw.1 • u₀D + cw.2.1)
      have hGoodV_eq : GoodV.card = GoodProd.card := by
        symm
        refine Finset.card_bij (fun cw _ => e_bij cw) ?_ ?_ ?_
        · intro cw hcw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcw).2⟩
        · intro _ _ _ _ h; exact e_bij.injective h
        · intro v hv
          refine ⟨e_bij.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            e_bij.apply_symm_apply v⟩
          have h1 : (e_bij (e_bij.symm v)).1 = v.1 :=
            congrArg Subtype.val (e_bij.apply_symm_apply v)
          have h2 : IsGoodWordD D.attach K T v.1 := (Finset.mem_filter.mp hv).2
          rwa [← h1] at h2
      have hGoodProd_sum : GoodProd.card =
          ∑ c : F, (GoodProd.filter fun cw => cw.1 = c).card :=
        Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
      have hslice_zero : (GoodProd.filter fun cw => cw.1 = 0).card = Fintype.card W' := by
        symm
        rw [← Finset.card_univ (α := W')]
        refine Finset.card_bij (fun w _ => ((0 : F), w)) ?_ ?_ ?_
        · intro w _
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simpa using hfar w.1 w.2
        · intro _ _ _ _ h; exact congrArg Prod.snd h
        · rintro ⟨c, w⟩ hcw
          have hc0 : c = 0 := (Finset.mem_filter.mp hcw).2
          subst hc0
          exact ⟨w, Finset.mem_univ _, rfl⟩
      have hslice_nz : ∀ c : F, c ≠ 0 →
          (GoodProd.filter fun cw => cw.1 = c).card = GoodCoset.card := by
        intro c hc
        symm
        refine Finset.card_bij (fun w _ => (c, c • w)) ?_ ?_ ?_
        · intro w hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hgood_w : IsGoodWordD D.attach K T (u₀D + w.1) := (Finset.mem_filter.mp hw).2
          have heq_sm : c • u₀D + (c • w).1 = c • (u₀D + w.1) := by
            simp only [Submodule.coe_smul_of_tower, smul_add]
          rw [heq_sm]
          exact (isGoodWordD_smul D.attach hc).mpr hgood_w
        · intro w₁ _ w₂ _ h
          have hsm : c • w₁ = c • w₂ := congrArg Prod.snd h
          exact smul_right_injective W' hc hsm
        · rintro ⟨c', w⟩ hcw
          have hcc : c' = c := (Finset.mem_filter.mp hcw).2
          rcases hcc with rfl
          have hgood_cw : IsGoodWordD D.attach K T (c' • u₀D + w.1) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hcw).1).2
          refine ⟨c'⁻¹ • w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have heq_sm : u₀D + (c'⁻¹ • w).1 = c'⁻¹ • (c' • u₀D + w.1) := by
              simp only [Submodule.coe_smul_of_tower, smul_add, smul_smul, inv_mul_cancel₀ hc,
                one_smul]
            rw [heq_sm]
            exact (isGoodWordD_smul D.attach (inv_ne_zero hc)).mpr hgood_cw
          · exact Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hc, one_smul])
      have hGoodV_formula : GoodV.card = Fintype.card W' + (q - 1) * GoodCoset.card := by
        rw [hGoodV_eq, hGoodProd_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), hslice_zero]
        congr 1
        rw [Finset.sum_congr rfl fun c hc => hslice_nz c (Finset.mem_erase.mp hc).1]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
          Finset.card_univ, smul_eq_mul]
      -- Combine with `GoodV.card * q ≤ P * |V| = (P * |W'|) * q`.
      have hGoodV_bound : GoodV.card * q ≤ P * Fintype.card V := by
        convert goodVectors_card_mul_q_le hK hTD hL_bound hP_aff hPq hL2 hLP V hV_noCA
      rw [hV_card, show P * (q * Fintype.card W') =
        (P * Fintype.card W') * q by ring] at hGoodV_bound
      have hGoodV_le : GoodV.card ≤ P * Fintype.card W' :=
        Nat.le_of_mul_le_mul_right hGoodV_bound Fintype.card_pos
      rw [hGoodV_formula] at hGoodV_le
      have hW'_pos : 0 < Fintype.card W' := Fintype.card_pos
      have hP1 : 1 ≤ P := by
        by_contra hP0
        have h0 : P = 0 := by omega
        rw [h0, zero_mul] at hGoodV_le
        omega
      have hstep : (q - 1) * GoodCoset.card ≤ (P - 1) * Fintype.card W' := by
        have hPW : P * Fintype.card W' = Fintype.card W' + (P - 1) * Fintype.card W' := by
          have h1 : P = 1 + (P - 1) := by omega
          conv_lhs => rw [h1, add_mul, one_mul]
        omega
      have hPQ_ineq : (P - 1) * q ≤ P * (q - 1) := by
        zify [hP1, (by omega : 1 ≤ q)]
        have : (P : ℤ) < q := by exact_mod_cast hPq
        nlinarith
      have hmul : (GoodCoset.card * q) * (q - 1) ≤ (P * Fintype.card W') * (q - 1) := by
        calc (GoodCoset.card * q) * (q - 1)
            = ((q - 1) * GoodCoset.card) * q := by ring
          _ ≤ ((P - 1) * Fintype.card W') * q := Nat.mul_le_mul_right q hstep
          _ = ((P - 1) * q) * Fintype.card W' := by ring
          _ ≤ (P * (q - 1)) * Fintype.card W' := Nat.mul_le_mul_right _ hPQ_ineq
          _ = (P * Fintype.card W') * (q - 1) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < q - 1)
  -- Pull back `GoodCoset` along `Tu : (Fin k → F) →ₗ[F] W'`.
  have hdim_sum : Module.finrank F W' + Module.finrank F (LinearMap.ker Tu) = k := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Tu
    rwa [Module.finrank_fin_fun] at hrk
  have hcard_prod : Fintype.card W' * Fintype.card (LinearMap.ker Tu) = q ^ k := by
    rw [Module.card_eq_pow_finrank (K := F) (V := W'),
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker Tu), ← pow_add, hdim_sum]
  let BadR := badAffineCombShifts D K T u₀ u
  let toW' : (Fin k → F) → W' := fun r => ⟨Tu r, ⟨r, rfl⟩⟩
  have hmaps_R : ∀ r ∈ BadR, toW' r ∈ GoodCoset := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold BadR badAffineCombShifts at hr
    obtain ⟨f, hf_deg, hf_ag⟩ := (Finset.mem_filter.mp hr).2
    refine ⟨f, hf_deg, ?_⟩
    have heq_c : (agreeSet D (fun x => u₀ x + ∑ i : Fin k, r i * u i x) f).card =
        agreeCountD D.attach (u₀D + (toW' r).1) f := by
      unfold agreeSet agreeCountD
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    omega
  have hfiber_R : ∀ w ∈ GoodCoset, (BadR.filter fun r => toW' r =
    w).card ≤ Fintype.card (LinearMap.ker Tu) := by
    intro w _
    rcases w.2 with ⟨r₀, hr₀⟩
    have hsub : (BadR.filter fun r => toW' r = w) ⊆
        (Finset.univ : Finset (LinearMap.ker Tu)).image (fun z => r₀ + z.1) := by
      intro r hr
      have heq_w : Tu r = Tu r₀ := by
        have h1 : (toW' r).1 = w.1 := congrArg Subtype.val (Finset.mem_filter.mp hr).2
        rw [hr₀]; exact h1
      refine Finset.mem_image.mpr ⟨⟨r - r₀, by rw [LinearMap.mem_ker, map_sub, heq_w, sub_self]⟩,
        Finset.mem_univ _, by simp⟩
    calc (BadR.filter fun r => toW' r = w).card
        ≤ ((Finset.univ : Finset (LinearMap.ker Tu)).image (fun z => r₀ + z.1)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (LinearMap.ker Tu)).card := Finset.card_image_le
      _ = Fintype.card (LinearMap.ker Tu) := Finset.card_univ
  have hBadR_le : BadR.card ≤ GoodCoset.card * Fintype.card (LinearMap.ker Tu) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := toW') hmaps_R]
    calc ∑ w ∈ GoodCoset, (BadR.filter fun r => toW' r = w).card
        ≤ ∑ _w ∈ GoodCoset, Fintype.card (LinearMap.ker Tu) := Finset.sum_le_sum hfiber_R
      _ = GoodCoset.card * Fintype.card (LinearMap.ker Tu) := by rw [Finset.sum_const, smul_eq_mul]
  calc BadR.card * q
      ≤ (GoodCoset.card * Fintype.card (LinearMap.ker Tu)) * q := Nat.mul_le_mul_right q hBadR_le
    _ = (GoodCoset.card * q) * Fintype.card (LinearMap.ker Tu) := by ring
    _ ≤ (P * Fintype.card W') * Fintype.card (LinearMap.ker Tu) := Nat.mul_le_mul_right _ hCoset
    _ = P * (Fintype.card W' * Fintype.card (LinearMap.ker Tu)) := by ring
    _ = P * q ^ k := by rw [hcard_prod]

/-- **Abstract Lossless Pair-to-Multi-Row Lift (`mcaLift_pair_to_multiRow`):**
Given a scalar list-size bound `L` on `D` and a uniform punctured affine-line pair-CA bound `P`
satisfying `P < q`, `L * P ≤ q`, and `L * (L + 1) / 2 < q`:
1. Every `m`-interleaved RS list has size `≤ L`.
2. Every non-CA `m`-row linear family satisfies `|BadLin| * q ≤ P * q ^ m`
   (and `|BadLin| ≤ P * q ^ (m - 1)` for `1 ≤ m`).
3. Every non-CA `(k + 1)`-row affine family satisfies `|BadAff| * q ≤
  P * q ^ k` (for ALL `k : ℕ`). -/
theorem mcaLift_pair_to_multiRow
    (D : Finset F) (K T L P : ℕ)
    (hK : 1 ≤ K) (hKT : K ≤ T) (hTD : T ≤ D.card)
    (hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L)
    (hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P)
    (hPq : P < Fintype.card F)
    (hL2 : L * (L + 1) / 2 < Fintype.card F)
    (hLP : L * P ≤ Fintype.card F) :
    let q := Fintype.card F
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < K) ∧
        T ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ L) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D K T u →
      (badLinearShifts D K T u).card * q ≤ P * q ^ m ∧
      (1 ≤ m → (badLinearShifts D K T u).card ≤ P * q ^ (m - 1))) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D K T (Fin.cons u₀ u) →
      (badAffineCombShifts D K T u₀ u).card * q ≤ P * q ^ k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m u S hS
    exact interleavedList_card_le D hK hL_bound hL2 u S hS
  · intro m u hnoCA
    have hlin := mcaLift_linear D hK hKT hTD hL_bound hP_aff hPq hL2 hLP u hnoCA
    exact ⟨hlin, fun hm => mcaLift_linear_pow_pred hm D hlin⟩
  · intro k u₀ u hnoCA
    exact mcaLift_affine D hK hKT hTD hL_bound hP_aff hPq hL2 hLP u₀ u hnoCA

/-- Unconditional ordering `2 ≤ verRL ≤ verRPStar`, showing `P < q` and `L * (L + 1) / 2 < q`
both follow automatically from the single inequality `verRL * verRPStar ≤ q`. -/
lemma verR_L_le_verR_P_star {n K T m B₁ : ℕ} (hKT : K ≤ T) (hTn : T ≤ n)
    (hB1 : 1 ≤ B₁) (h2B : 2 * B₁ ≤ gu1L0 K T m B₁) :
    2 ≤ verRL n K T m B₁ ∧ verRL n K T m B₁ ≤ verRPStar n K T m B₁ := by
  set L₀ := gu1L0 K T m B₁
  set A := gu1ParamAStar n K T m B₁
  set d := T - K + 1
  set rz := verRRzStar n K T m B₁
  set ry := verRRy K T m B₁
  have hL0_ge2 : 2 ≤ L₀ := by omega
  have hL0_ne : L₀ ≠ 0 := by omega
  have hmult_L0_ne : (2 * B₁ - 1) * L₀ ≠ 0 := Nat.mul_ne_zero (by omega) hL0_ne
  have hr0_1 : L₀ ≤ r0Bound n K T A L₀ := by
    unfold r0Bound; simp only [hL0_ne, ite_false]
    have h1 : 1 * L₀ ≤ (n - T + 1) * L₀ := Nat.mul_le_mul_right L₀ (by omega)
    omega
  have hr0_2 : (2 * B₁ - 1) * L₀ ≤
      r0Bound n K T ((2 * B₁ - 1) * A) ((2 * B₁ - 1) * L₀) := by
    unfold r0Bound; simp only [hmult_L0_ne, ite_false]
    have h1 : 1 * ((2 * B₁ - 1) * L₀) ≤ (n - T + 1) * ((2 * B₁ - 1) * L₀) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum_2BL : 2 * B₁ * L₀ = L₀ + (2 * B₁ - 1) * L₀ := by
    have : 2 * B₁ = 1 + (2 * B₁ - 1) := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  have hrz_pos : 1 ≤ rz := by
    dsimp only [rz, verRRzStar]
    have h1 : 1 ≤ B₁ * (ckDS1 K * gu1ParamAStar n K T m B₁ + 1) := Nat.mul_pos hB1 (Nat.succ_pos _)
    omega
  have hd_pos : 0 < d := Nat.succ_pos _
  have hd_le_nK : d ≤ n - K + 1 := by omega
  have hcdiv_le : cdiv (n * ry) d ≤
      cdiv ((n - K + 1) * ((rz + (n - T + 1) * B₁ * ry) * d + 2 * n * rz * ry)) (d * d) := by
    set Q := cdiv ((n - K + 1) * ((rz + (n - T + 1) * B₁ * ry) * d + 2 * n * rz * ry)) (d * d)
    have hmul_d : (n * ry) * d ≤ (Q * d) * d := by
      have h1 : (n * ry) * d ≤ (n - K + 1) * (2 * n * rz * ry) := by
        calc (n * ry) * d
            = d * (1 * (n * ry)) := by ring
          _ ≤ (n - K + 1) * ((2 * rz) * (n * ry)) :=
              Nat.mul_le_mul hd_le_nK (Nat.mul_le_mul_right _ (by omega))
          _ = (n - K + 1) * (2 * n * rz * ry) := by ring
      have h2 : (n - K + 1) * (2 * n * rz * ry) ≤
          (n - K + 1) * ((rz + (n - T + 1) * B₁ * ry) * d + 2 * n * rz * ry) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      have h3 : (n - K + 1) * ((rz + (n - T + 1) * B₁ * ry) * d + 2 * n * rz * ry) ≤
          (d * d) * Q := mul_cdiv_ge _ (Nat.mul_pos hd_pos hd_pos)
      have h4 : (d * d) * Q = (Q * d) * d := by ring
      omega
    have hle_Qd : n * ry ≤ Q * d := Nat.le_of_mul_le_mul_right hmul_d hd_pos
    unfold cdiv
    have hsub : n * ry + d - 1 < d * (Q + 1) := by
      have : d * (Q + 1) = Q * d + d := by ring
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hsub)
  have hL2 : 2 ≤ verRL n K T m B₁ := by
    unfold verRL
    have : 2 * 1 * 2 ≤ 2 * B₁ * gu1L0 K T m B₁ := Nat.mul_le_mul (by omega) hL0_ge2
    omega
  have hle : verRL n K T m B₁ ≤ verRPStar n K T m B₁ := by
    unfold verRL verRPStar
    dsimp only [L₀, A, d, rz, ry] at hr0_1 hr0_2 hsum_2BL hcdiv_le
    dsimp only
    omega
  exact ⟨hL2, hle⟩

lemma L2_lt_of_LP_le {L P q : ℕ} (hL1 : 1 ≤ L) (hLP_le : L ≤ P) (hP2 : 2 ≤ P)
    (hLP : L * P ≤ q) : L * (L + 1) / 2 < q := by
  have hstrict : L * (L + 1) < 2 * (L * P) := by
    have h1 : L * (L + 1) ≤ L * (P + 1) := Nat.mul_le_mul_left L (by omega)
    have h2 : L * (P + 1) < L * (2 * P) := Nat.mul_lt_mul_of_pos_left (by omega) hL1
    have h3 : L * (2 * P) = 2 * (L * P) := by ring
    omega
  have h2q : L * (L + 1) < 2 * q := lt_of_lt_of_le hstrict (Nat.mul_le_mul_left 2 hLP)
  exact Nat.div_lt_of_lt_mul h2q

/-- **Theorem 4.8 (Master Multi-Row Proximity Theorem, `grandCapacity_full_mRow_mca_verR`):**
Composes Theorems 2.1, 4.5, and 4.7 under the single field-size inequality
`hLP : verRL D.card K T m_gu B₁ * verRPStar D.card K T m_gu B₁ ≤ Fintype.card F`
with `P := verRPStar D.card K T m_gu B₁` (bilateral triangular `A_*`, unified regular branch
count without leading-coefficient peeling, and sharp `P / q` linear and affine lift):
1. **Scalar and `m`-interleaved list decoding:** every `m`-interleaved RS list has size `≤ L`.
2. **Linear correlated agreement:** for any `m : ℕ` and `u : Fin m → F → F` with
   `¬ HasCA D K T u`, `(badLinearShifts D K T u).card * q ≤ P * q ^ m`
   (and `(badLinearShifts D K T u).card ≤ P * q ^ (m - 1)` for `1 ≤ m`).
3. **Affine correlated agreement:** for any `k : ℕ` and `(u₀, u)` with
   `¬ HasCA D K T (Fin.cons u₀ u)`, `(badAffineCombShifts D K T u₀ u).card * q ≤ P * q ^ k`. -/
theorem grandCapacity_full_mRow_mca_verR
    (D : Finset F) (K T m_gu B₁ : ℕ)
    (hchar : CharGt F K) (hK : 2 ≤ K) (hKT : K ≤ T) (hTD : T ≤ D.card)
    (hm_gu : 1 ≤ m_gu) (hB1_pos : 1 ≤ B₁)
    (h2B : 2 * B₁ ≤ gu1L0 K T m_gu B₁)
    (hchar_r0 : (2 * B₁ - 1) * gu1L0 K T m_gu B₁ < K)
    (hsurplus : D.card * gu1LocalRank K T m_gu B₁ < gu1Dim K T m_gu B₁)
    (hLP : verRL D.card K T m_gu B₁ * verRPStar D.card K T m_gu B₁ ≤ Fintype.card F) :
    let q := Fintype.card F
    let L := verRL D.card K T m_gu B₁
    let P := verRPStar D.card K T m_gu B₁
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → F[X])),
      (∀ f ∈ S, (∀ i, (f i).natDegree < K) ∧
        T ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ L) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D K T u →
      (badLinearShifts D K T u).card * q ≤ P * q ^ m ∧
      (1 ≤ m → (badLinearShifts D K T u).card ≤ P * q ^ (m - 1))) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D K T (Fin.cons u₀ u) →
      (badAffineCombShifts D K T u₀ u).card * q ≤ P * q ^ k) := by
  classical
  set q := Fintype.card F
  set L := verRL D.card K T m_gu B₁
  set P := verRPStar D.card K T m_gu B₁
  have hB1_lt : B₁ < K := by
    have h1 : B₁ ≤ (2 * B₁ - 1) * gu1L0 K T m_gu B₁ := by
      have : 1 * B₁ ≤ (2 * B₁ - 1) * gu1L0 K T m_gu B₁ := Nat.mul_le_mul (by omega) (by omega)
      omega
    omega
  obtain ⟨hL_ge2, hL_le_P⟩ := verR_L_le_verR_P_star (n := D.card) hKT hTD hB1_pos h2B
  have hP_ge2 : 2 ≤ P := le_trans hL_ge2 hL_le_P
  have hPq : P < q := by
    have h2P : 2 * P ≤ L * P := Nat.mul_le_mul_right P hL_ge2
    omega
  have hL2 : L * (L + 1) / 2 < q := L2_lt_of_LP_le (by omega) hL_le_P hP_ge2 hLP
  have hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L :=
    fun u S hS => rsList_finset_card_le_verR D K T m_gu B₁ hchar hK hKT hTD hm_gu
      hB1_pos hB1_lt hsurplus u S hS
  have hP_aff : ∀ (D_F : Finset F), D_F ⊆ D → T ≤ D_F.card →
      ∀ (u₀ u₁ : F → F), ¬ HasPairCA D_F K T u₀ u₁ →
        (badAffineShifts D_F K T u₀ u₁).card ≤ P := fun D_F hDF_sub hDF_T u₀ u₁ hnoPair =>
    badAffineShifts_card_le_verR_star D_F D.card K T m_gu B₁ hchar hK hKT hDF_T
      (Finset.card_le_card hDF_sub) hm_gu hB1_pos hchar_r0 hsurplus u₀ u₁ hnoPair
  exact mcaLift_pair_to_multiRow D K T L P (by omega) hKT hTD hL_bound hP_aff hPq hL2 hLP

end MainLift


/-- Entry-point alias of Theorem 4.8 (`grandCapacity_full_mRow_mca_verR`) with sharp `P / q`
linear and affine bounds under `L * P <= q` (`P = verRPStar`). -/
theorem grandCapacityRS_versionR_master
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (K T m_gu B₁ : ℕ)
    (hchar : CharGt F K) (hK : 2 ≤ K) (hKT : K ≤ T) (hTD : T ≤ D.card)
    (hm_gu : 1 ≤ m_gu) (hB1_pos : 1 ≤ B₁)
    (h2B : 2 * B₁ ≤ gu1L0 K T m_gu B₁)
    (hchar_r0 : (2 * B₁ - 1) * gu1L0 K T m_gu B₁ < K)
    (hsurplus : D.card * gu1LocalRank K T m_gu B₁ < gu1Dim K T m_gu B₁)
    (hLP : verRL D.card K T m_gu B₁ * verRPStar D.card K T m_gu B₁ ≤ Fintype.card F) :
    let q := Fintype.card F
    let L := verRL D.card K T m_gu B₁
    let P := verRPStar D.card K T m_gu B₁
    (∀ {m : ℕ} (u : Fin m → F → F) (S : Finset (Fin m → Polynomial F)),
      (∀ f ∈ S, (∀ i, (f i).natDegree < K) ∧
        T ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) →
      S.card ≤ L) ∧
    (∀ {m : ℕ} (u : Fin m → F → F), ¬ HasCA D K T u →
      (badLinearShifts D K T u).card * q ≤ P * q ^ m ∧
      (1 ≤ m → (badLinearShifts D K T u).card ≤ P * q ^ (m - 1))) ∧
    (∀ {k : ℕ} (u₀ : F → F) (u : Fin k → F → F), ¬ HasCA D K T (Fin.cons u₀ u) →
      (badAffineCombShifts D K T u₀ u).card * q ≤ P * q ^ k) :=
  grandCapacity_full_mRow_mca_verR D K T m_gu B₁ hchar hK hKT hTD hm_gu hB1_pos
    h2B hchar_r0 hsurplus hLP

end Papers.grand_capacity_rs
