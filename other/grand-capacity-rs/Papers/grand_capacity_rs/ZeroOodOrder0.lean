module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.ZeroOodPolyHelpers

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# Case-A Lagrange Bound, Extension Invariance, and Order-0 Pair-CA Base Case

Proves the Case-A Lagrange bound, invariance of `¬ HasPairCA` under field extension, and the
elementary order-0 affine-line pair correlated-agreement base case.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 3: Case-A Lagrange Bound and Extension Invariance of `¬ HasPairCA` -/

section CaseALagrange

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- Two polynomials of degree `< Kdim` agreeing on a finset `Z₀` of size `Kdim` are equal. -/
lemma eq_of_agree_on_card {Kdim : ℕ} {Z₀ : Finset K} (hZ : Z₀.card = Kdim)
    {f g : K[X]} (hf : f.natDegree < Kdim) (hg : g.natDegree < Kdim)
    (heq : ∀ x ∈ Z₀, f.eval x = g.eval x) : f = g := by
  classical
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (f - g).natDegree < Kdim :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le f g) (max_lt hf hg)
  have hsub : Z₀ ⊆ (f - g).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, heq x hx, sub_self]
  have hc : Z₀.card ≤ (f - g).natDegree :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
  omega

omit [DecidableEq K] in
/-- Existence of a unique degree `< Kdim` Lagrange interpolant through any `Kdim`-point set `Z₀`. -/
lemma exists_lagrange_interp {Kdim : ℕ} (hK : 1 ≤ Kdim) {Z₀ : Finset K} (hZ : Z₀.card = Kdim)
    (v : K → K) :
    ∃ f : K[X], f.natDegree < Kdim ∧ ∀ x ∈ Z₀, f.eval x = v x := by
  classical
  refine ⟨Lagrange.interpolate Z₀ id v, ?_, ?_⟩
  · by_cases hf0 : Lagrange.interpolate Z₀ id v = 0
    · rw [hf0, Polynomial.natDegree_zero]; exact hK
    · have hlt := Lagrange.degree_interpolate_lt (s := Z₀) (v := id) v (Set.injOn_id (Z₀ : Set K))
      rw [Polynomial.degree_eq_natDegree hf0, hZ] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  · intro x hx
    exact Lagrange.eval_interpolate_at_node v (Set.injOn_id (Z₀ : Set K)) hx

/-- **Case-A Lagrange bound (`caseA_badShifts_le_e_add_one`):**
If `¬ HasPairCA D Kdim T u₀ u₁` (`1 ≤ Kdim ≤ T ≤ D.card`), and every `(z₀, f) ∈ S` (distinct `z₀`)
has `deg f < Kdim`, agrees with `u₀ + z₀ u₁` on `≥ T` points of `D`, AND agrees with `u₀ + z₀ u₁`
on a fixed subset `Z ⊆ D` of size `Kdim ≤ Z.card`, then `S.card ≤ D.card - T + 1`. -/
theorem caseA_badShifts_le_e_add_one
    (D : Finset K) (u₀ u₁ : K → K) {Kdim T : ℕ}
    (hK : 1 ≤ Kdim) (_hKT : Kdim ≤ T) (hTD : T ≤ D.card)
    (hnoCA : ¬ HasPairCA D Kdim T u₀ u₁)
    (Z : Finset K) (_hZD : Z ⊆ D) (hZcard : Kdim ≤ Z.card)
    (S : Finset (K × K[X])) (hinj : Set.InjOn Prod.fst (S : Set (K × K[X])))
    (hS : ∀ p ∈ S, p.2.natDegree < Kdim ∧
      T ≤ (agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2).card ∧
      ∀ x ∈ Z, p.2.eval x = u₀ x + p.1 * u₁ x) :
    S.card ≤ D.card - T + 1 := by
  classical
  obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hZcard
  obtain ⟨f₀, hf₀_deg, hf₀_ev⟩ := exists_lagrange_interp hK hZ₀_card u₀
  obtain ⟨f₁, hf₁_deg, hf₁_ev⟩ := exists_lagrange_interp hK hZ₀_card u₁
  -- Every `(z₀, f) ∈ S` equals `f₀ + C z₀ * f₁`.
  have hS_lin : ∀ p ∈ S, p.2 = f₀ + Polynomial.C p.1 * f₁ := by
    intro p hp
    have hdeg_rhs : (f₀ + Polynomial.C p.1 * f₁).natDegree < Kdim := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hf₀_deg ?_)
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le p.1 f₁) hf₁_deg
    refine eq_of_agree_on_card hZ₀_card (hS p hp).1 hdeg_rhs fun x hx => ?_
    rw [(hS p hp).2.2 x (hZ₀_sub hx), Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hf₀_ev x hx, hf₁_ev x hx]
  -- Common agreement set `S_common` of `(f₀, f₁)` has size `< T` since `¬ HasPairCA`.
  let S_common : Finset K := D.filter (fun x => f₀.eval x = u₀ x ∧ f₁.eval x = u₁ x)
  have hS_common_lt : S_common.card < T := by
    by_contra hge
    apply hnoCA
    exact ⟨S_common, Finset.filter_subset _ D, by omega, f₀, f₁, hf₀_deg, hf₁_deg,
      fun x hx => (Finset.mem_filter.mp hx).2⟩
  let E_diff : Finset K := D \ S_common
  have hE_card : E_diff.card = D.card - S_common.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ D)
  have hleft : ∀ p ∈ S, T - S_common.card ≤
      (E_diff.filter (fun x => p.2.eval x = u₀ x + p.1 * u₁ x)).card := by
    intro p hp
    let A := agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2
    have hsplit : A = (A ∩ S_common) ∪ (E_diff.filter (fun x => p.2.eval x =
      u₀ x + p.1 * u₁ x)) := by
      ext x
      simp only [A, E_diff, agreeSet, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (A ∩ S_common)
        (E_diff.filter (fun x => p.2.eval x = u₀ x + p.1 * u₁ x)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).2
    have hcard_eq : A.card = (A ∩ S_common).card +
        (E_diff.filter (fun x => p.2.eval x = u₀ x + p.1 * u₁ x)).card := by
      conv_lhs => rw [hsplit]
      exact Finset.card_union_of_disjoint hdisj
    have hinter : (A ∩ S_common).card ≤ S_common.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hA_ge : T ≤ A.card := (hS p hp).2.1
    omega
  have hright : ∀ x ∈ E_diff,
      (S.filter (fun p => p.2.eval x = u₀ x + p.1 * u₁ x)).card ≤ 1 := by
    intro x hx
    have hxD : x ∈ D := (Finset.mem_sdiff.mp hx).1
    have hxnot : ¬ (f₀.eval x = u₀ x ∧ f₁.eval x = u₁ x) := by
      intro hboth
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxD, hboth⟩)
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    have hp₁S := (Finset.mem_filter.mp hp₁).1
    have hp₂S := (Finset.mem_filter.mp hp₂).1
    have hev₁ := (Finset.mem_filter.mp hp₁).2
    have hev₂ := (Finset.mem_filter.mp hp₂).2
    rw [hS_lin p₁ hp₁S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev₁
    rw [hS_lin p₂ hp₂S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev₂
    have h1 : (f₀.eval x - u₀ x) + p₁.1 * (f₁.eval x - u₁ x) = 0 := by linear_combination hev₁
    have h2 : (f₀.eval x - u₀ x) + p₂.1 * (f₁.eval x - u₁ x) = 0 := by linear_combination hev₂
    have hne_f1 : f₁.eval x - u₁ x ≠ 0 := by
      intro h0
      have hf1eq : f₁.eval x = u₁ x := sub_eq_zero.mp h0
      rw [h0, mul_zero, add_zero] at h1
      exact hxnot ⟨sub_eq_zero.mp h1, hf1eq⟩
    have hdiff : (p₁.1 - p₂.1) * (f₁.eval x - u₁ x) = 0 := by linear_combination h1 - h2
    have hz_eq : p₁.1 = p₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne_f1)
    exact hinj hp₁S hp₂S hz_eq
  have hdc := double_count_card_mul_le S E_diff (fun p x => p.2.eval x =
    u₀ x + p.1 * u₁ x) hleft hright
  have hpos : 1 ≤ T - S_common.card := by omega
  have hmul : S.card * (T - S_common.card) ≤ (D.card - T + 1) * (T - S_common.card) := by
    have hstep : (D.card - S_common.card) ≤ (D.card - T + 1) * (T - S_common.card) := by
      set d := T - S_common.card
      have hd1 : 1 ≤ d := hpos
      have hdeq : D.card - S_common.card = (D.card - T) + d := by omega
      have hle : D.card - T ≤ (D.card - T) * d := Nat.le_mul_of_pos_right _ hd1
      have hexp : (D.card - T + 1) * d = (D.card - T) * d + d := by ring
      omega
    rw [hE_card, mul_one] at hdc
    exact le_trans hdc hstep
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- `¬ HasPairCA` persists under lifting along any injective field homomorphism `ι : F →+* E`. -/
theorem not_hasPairCA_lift {F E : Type*} [Field F] [Field E] [DecidableEq E]
    (ι : F →+* E) (D : Finset F) (u₀ u₁ : F → F) (u₀_E u₁_E : E → E)
    (hu₀ : ∀ x ∈ D, u₀_E (ι x) = ι (u₀ x)) (hu₁ : ∀ x ∈ D, u₁_E (ι x) = ι (u₁ x))
    {Kdim T : ℕ} (hK : 1 ≤ Kdim) (hKT : Kdim ≤ T)
    (hnoCA : ¬ HasPairCA D Kdim T u₀ u₁) :
    ¬ HasPairCA (D.image ι) Kdim T u₀_E u₁_E := by
  classical
  have hι : Function.Injective ι := RingHom.injective ι
  intro ⟨S_E, hSE_sub, hSE_card, f₀_E, f₁_E, hf₀E_deg, hf₁E_deg, hfE_ag⟩
  let S : Finset F := D.filter (fun x => ι x ∈ S_E)
  have hS_img : S.image ι = S_E := by
    ext y
    simp only [S, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxSE⟩, rfl⟩; exact hxSE
    · intro hy
      rcases Finset.mem_image.mp (hSE_sub hy) with ⟨x, hxD, rfl⟩
      exact ⟨x, ⟨hxD, hy⟩, rfl⟩
  have hS_card : S.card = S_E.card := by
    rw [← hS_img]; exact (Finset.card_image_of_injOn (fun _ _ _ _ h => hι h)).symm
  obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq (by omega : Kdim ≤ S.card)
  obtain ⟨f₀, hf₀_deg, hf₀_ev⟩ := exists_lagrange_interp hK hZ₀_card u₀
  obtain ⟨f₁, hf₁_deg, hf₁_ev⟩ := exists_lagrange_interp hK hZ₀_card u₁
  have hZ₀E_card : (Z₀.image ι).card = Kdim := by
    rw [Finset.card_image_of_injective _ hι, hZ₀_card]
  have hf₀_eq : f₀.map ι = f₀_E := by
    refine eq_of_agree_on_card hZ₀E_card
      (by rwa [Polynomial.natDegree_map_eq_of_injective hι]) hf₀E_deg fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨x, hxZ, rfl⟩
    have hxS : x ∈ S := hZ₀_sub hxZ
    have hxD : x ∈ D := (Finset.mem_filter.mp hxS).1
    have hxSE : ι x ∈ S_E := (Finset.mem_filter.mp hxS).2
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, hf₀_ev x hxZ, ← hu₀ x hxD, (hfE_ag (ι x) hxSE).1]
  have hf₁_eq : f₁.map ι = f₁_E := by
    refine eq_of_agree_on_card hZ₀E_card
      (by rwa [Polynomial.natDegree_map_eq_of_injective hι]) hf₁E_deg fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨x, hxZ, rfl⟩
    have hxS : x ∈ S := hZ₀_sub hxZ
    have hxD : x ∈ D := (Finset.mem_filter.mp hxS).1
    have hxSE : ι x ∈ S_E := (Finset.mem_filter.mp hxS).2
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, hf₁_ev x hxZ, ← hu₁ x hxD, (hfE_ag (ι x) hxSE).2]
  apply hnoCA
  refine ⟨S, Finset.filter_subset _ D, by omega, f₀, f₁, hf₀_deg, hf₁_deg, fun x hx => ?_⟩
  have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
  have hxSE : ι x ∈ S_E := (Finset.mem_filter.mp hx).2
  constructor
  · apply hι
    rw [← hu₀ x hxD, ← (hfE_ag (ι x) hxSE).1, ← hf₀_eq, Polynomial.eval_map, Polynomial.eval₂_hom]
  · apply hι
    rw [← hu₁ x hxD, ← (hfE_ag (ι x) hxSE).2, ← hf₁_eq, Polynomial.eval_map, Polynomial.eval₂_hom]

end CaseALagrange

/-! ## Section 4: Elementary Order `r = 0` Base Case (`card_badShifts_Poly3_r0_le`) -/

section Order0Base

/-- Linear `z`-polynomial `u_0(x) + z * u_1(x)` of `z`-degree `<= 1`. -/
@[expose] noncomputable def linShiftPoly {K : Type*} [Field K] (u₀ u₁ : K → K) (x : K) : Poly1 K :=
  Polynomial.C (u₀ x) + Polynomial.C (u₁ x) * Polynomial.X

lemma linShiftPoly_eval {K : Type*} [Field K] (u₀ u₁ : K → K) (x z₀ : K) :
    (linShiftPoly u₀ u₁ x).eval z₀ = u₀ x + z₀ * u₁ x := by
  unfold linShiftPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

lemma linShiftPoly_natDegree_le {K : Type*} [Field K] (u₀ u₁ : K → K) (x : K) :
    (linShiftPoly u₀ u₁ x).natDegree ≤ 1 := by
  unfold linShiftPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le

lemma evalJet3_r0_C {K : Type*} [CommRing K] (z₀ : K) (f : K[X]) (r : (Poly1 K)[X]) :
    evalJet3R0 z₀ f (Polynomial.C r) = r.map (Polynomial.evalRingHom z₀) := by
  unfold evalJet3R0 evalJet3R0Hom
  simp [Polynomial.map_C, Polynomial.eval_C]

variable {K : Type*} [Field K] [DecidableEq K] [Infinite K]

/-- Split bound for a single irreducible `G_0 : Poly3R0 K` of positive `Y_0`-degree `l >= 1`. -/
theorem card_badShifts_irred_r0_split
    (D : Finset K) (u₀ u₁ : K → K) {Kdim T a l : ℕ}
    (hK : 2 ≤ Kdim) (hKT : Kdim ≤ T) (hTD : T ≤ D.card)
    (hnoCA : ¬ HasPairCA D Kdim T u₀ u₁)
    (G₀ : Poly3R0 K) (hG₀_irr : Irreducible G₀)
    (hGz : degZR0 G₀ ≤ a) (hGl : G₀.natDegree = l) (hl_pos : 1 ≤ l)
    (hchar_l : CharGt K (l + 1))
    (S : Finset (K × K[X])) (hinj : Set.InjOn Prod.fst (S : Set (K × K[X])))
    (hS : ∀ p ∈ S, p.2.natDegree < Kdim ∧
      T ≤ (agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2).card ∧
      evalJet3R0 p.1 p.2 G₀ = 0) :
    ∃ (S_nonB S_B : Finset (K × K[X])),
      S ⊆ S_nonB ∪ S_B ∧
      S_nonB.card ≤ a + (D.card - T + 1) * l + (2 * l - 1) * a ∧
      S_B.card * (T - Kdim + 1) ≤ D.card * (a * ckTP0 Kdim l + l * (ckDS0 Kdim * a + 1)) := by
  classical
  let S_sing := S.filter (fun p => evalJet3R0 p.1 p.2 G₀.derivative = 0)
  let S_reg := S.filter (fun p => evalJet3R0 p.1 p.2 G₀.derivative ≠ 0)
  -- Step 1: Singular bound `S_sing.card <= (2 * l - 1) * a`.
  have hsing_card : S_sing.card ≤ (2 * l - 1) * a := by
    let R₀ : (Poly1 K)[X] := Polynomial.resultant G₀ G₀.derivative l (l - 1)
    have hR₀_ne : R₀ ≠ 0 := by
      dsimp only [R₀]; rw [← hGl]
      exact resultantY0Deriv_ne_zero hG₀_irr (by omega) (hGl.symm ▸ hchar_l)
    have hR₀_deg : degZZX R₀ ≤ (2 * l - 1) * a :=
      resultant_Y0_deriv_degZ_le G₀ hGz hl_pos
    have hZ_van : ∀ z₀ ∈ S_sing.image Prod.fst, R₀.map (Polynomial.evalRingHom z₀) = 0 := by
      intro z₀ hz₀
      rcases Finset.mem_image.mp hz₀ with ⟨p, hp, rfl⟩
      have hpS := (Finset.mem_filter.mp hp).1
      exact resultantY0Deriv_eval_eq_zero G₀ p.1 p.2 hl_pos (le_of_eq hGl)
        (hS p hpS).2.2 (Finset.mem_filter.mp hp).2
    have hc := card_vanish_ZX_le R₀ hR₀_ne (S_sing.image Prod.fst) hZ_van
    have hinj_s : Set.InjOn Prod.fst (S_sing : Set (K × K[X])) :=
      hinj.mono (Finset.filter_subset _ _)
    rw [Finset.card_image_of_injOn hinj_s] at hc
    exact le_trans hc hR₀_deg
  -- Step 2: Generic basepoint `x_0 ∈ K` via Lemma 3.4 (`exists_good_basepoint_r0`).
  obtain ⟨x₀, hx₀_deg, hx₀_U⟩ := exists_good_basepoint_r0 G₀ hG₀_irr.ne_zero S_reg
    (fun p hp => (Finset.mem_filter.mp hp).2)
  let C₀ : Poly2 K := evalX3R0 x₀ G₀
  have hC₀_deg : C₀.natDegree = l := by simpa [C₀, degY0_2, hGl] using hx₀_deg
  have hC₀_z : degZ2 C₀ ≤ a := le_trans (evalX3_r0_degZ2_le x₀ G₀) hGz
  have hC₀_ne : C₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hC₀_deg; omega
  obtain ⟨u_c, hs, hu_c, hhs_irr, hC₀_fac⟩ := ufd_exists_irred_factors_poly2 C₀ hC₀_ne
  have hhs_ne : ∀ H ∈ hs, H ≠ 0 := fun H hH => (hhs_irr H hH).ne_zero
  let hs_vert := hs.filter (fun H => decide (H.natDegree = 0))
  let hs_horiz := hs.filter (fun H => decide (0 < H.natDegree))
  have hsum_z : (hs.map degZ2).sum ≤ a := by
    have h := degZ2_list_prod_le u_c hu_c.ne_zero hs hhs_ne
    rw [← hC₀_fac] at h; exact le_trans h hC₀_z
  have hsum_z_vert : (hs_vert.map degZ2).sum ≤ a :=
    le_trans (list_filter_map_sum_le _ degZ2 hs) hsum_z
  have hsum_z_horiz : (hs_horiz.map degZ2).sum ≤ a :=
    le_trans (list_filter_map_sum_le _ degZ2 hs) hsum_z
  have hsum_d_horiz : (hs_horiz.map Polynomial.natDegree).sum ≤ l := by
    have h1 := list_filter_map_sum_le (fun H : Poly2 K => decide (0 < H.natDegree))
      Polynomial.natDegree hs
    have h2 := natDegree_list_prod_le u_c hu_c.ne_zero hs hhs_ne
    rw [← hC₀_fac, hC₀_deg] at h2
    exact le_trans h1 h2
  -- Define `P_x := ckEvalPoly0 G_0 x_0 x (linShiftPoly u_0 u_1 x) Kdim`.
  let P_fn : K → Poly2 K := fun x => ckEvalPoly0 G₀ x₀ x (linShiftPoly u₀ u₁ x) Kdim
  have hP_deg : ∀ x : K, degZ2 (P_fn x) ≤ ckDS0 Kdim * a + 1 ∧ degY0_2 (P_fn x) ≤ ckTP0 Kdim l :=
    fun x => ckEvalPoly0_deg_bounds G₀ x₀ x (linShiftPoly u₀ u₁ x) (by omega) hGz
      (le_of_eq hGl) hl_pos (linShiftPoly_natDegree_le u₀ u₁ x)
  -- Classify each horizontal `H ∈ hs_horiz` as Case A (`Kdim ≤ |{x ∈ D : H ∣ P_fn x}|`) or Case B.
  let isCaseA : Poly2 K → Bool := fun H => decide (Kdim ≤ (D.filter (fun x => H ∣ P_fn x)).card)
  let hs_A := hs_horiz.filter isCaseA
  let hs_B := hs_horiz.filter (fun H => !isCaseA H)
  let S_vert := hs_vert.toFinset.biUnion (fun H => S_reg.filter (fun p =>
    eval2 p.1 (p.2.eval x₀) H =
    0))
  let S_A := hs_A.toFinset.biUnion (fun H => S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0))
  let S_B := hs_B.toFinset.biUnion (fun H => S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0))
  refine ⟨S_sing ∪ (S_vert ∪ S_A), S_B, ?_, ?_, ?_⟩
  · -- Coverage: every `p ∈ S` lands in `S_sing ∪ S_vert ∪ S_A ∪ S_B`.
    intro p hp
    by_cases hder : evalJet3R0 p.1 p.2 G₀.derivative = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hder⟩))
    · have hp_reg : p ∈ S_reg := Finset.mem_filter.mpr ⟨hp, hder⟩
      have hC₀_0 : eval2 p.1 (p.2.eval x₀) C₀ = 0 := by
        rw [← eval_evalJet3_r0_eq_eval2_evalX3_r0, (hS p hp).2.2, Polynomial.eval_zero]
      have hprod0 : eval2Hom p.1 (p.2.eval x₀) hs.prod = 0 := by
        have hmul0 : eval2Hom p.1 (p.2.eval x₀) u_c * eval2Hom p.1 (p.2.eval x₀) hs.prod = 0 := by
          rw [← map_mul, ← hC₀_fac]; exact hC₀_0
        exact (mul_eq_zero.mp hmul0).resolve_left (hu_c.map (eval2Hom p.1 (p.2.eval x₀))).ne_zero
      rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hprod0
      obtain ⟨H, hH_mem, hH_ev0⟩ := hprod0
      by_cases hd0 : H.natDegree = 0
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        exact Finset.mem_biUnion.mpr ⟨H, List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨hH_mem, decide_eq_true hd0⟩),
          Finset.mem_filter.mpr ⟨hp_reg, hH_ev0⟩⟩
      · have hH_horiz : H ∈ hs_horiz :=
          List.mem_filter.mpr ⟨hH_mem, decide_eq_true (Nat.pos_of_ne_zero hd0)⟩
        by_cases hA : isCaseA H = true
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
          exact Finset.mem_biUnion.mpr ⟨H, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hH_horiz,
            hA⟩),
            Finset.mem_filter.mpr ⟨hp_reg, hH_ev0⟩⟩
        · refine Finset.mem_union_right _ ?_
          have hB : (!isCaseA H) = true := by cases h : isCaseA H <;> simp_all
          exact Finset.mem_biUnion.mpr ⟨H, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hH_horiz,
            hB⟩),
            Finset.mem_filter.mpr ⟨hp_reg, hH_ev0⟩⟩
  · -- Bound `S_sing ∪ (S_vert ∪ S_A)`.
    have hvert_card : S_vert.card ≤ a := by
      calc S_vert.card
          ≤ ∑ H ∈ hs_vert.toFinset, (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card :=
            Finset.card_biUnion_le
        _ ≤ (hs_vert.map fun H => (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H =
          0)).card).sum :=
            finset_toFinset_sum_le_list_sum hs_vert _
        _ ≤ (hs_vert.map degZ2).sum := by
            have hle : ∀ l : List (Poly2 K), (∀ H ∈ l, H ∈ hs_vert) →
                (l.map fun H => (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card).sum ≤
                (l.map degZ2).sum := by
              intro l hl; induction l with
              | nil => simp
              | cons H t iht =>
                have hHm := hl H (List.mem_cons_self ..)
                have hHne := hhs_ne H (List.mem_filter.mp hHm).1
                have hHd0 : H.natDegree = 0 := of_decide_eq_true (List.mem_filter.mp hHm).2
                have hc := card_vanish_Poly2_vert_le H hHne hHd0
                  (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0))
                  (hinj.mono (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1))
                  x₀ (fun p hp => (Finset.mem_filter.mp hp).2)
                have ht := iht (fun g hg => hl g (List.mem_cons_of_mem H hg))
                simp only [List.map_cons, List.sum_cons]; omega
            exact hle hs_vert (fun _ h => h)
        _ ≤ a := hsum_z_vert
    have hA_card : S_A.card ≤ (D.card - T + 1) * l := by
      have hH_A : ∀ H ∈ hs_A,
          (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card ≤
            (D.card - T + 1) * H.natDegree := by
        intro H hH
        have hH_horiz : H ∈ hs_horiz := (List.mem_filter.mp hH).1
        have hHd_pos : 1 ≤ H.natDegree := of_decide_eq_true (List.mem_filter.mp hH_horiz).2
        have hZ_ge : Kdim ≤ (D.filter (fun x => H ∣ P_fn x)).card :=
          of_decide_eq_true (List.mem_filter.mp hH).2
        have hc := caseA_badShifts_le_e_add_one D u₀ u₁ (by omega) hKT hTD hnoCA
          (D.filter (fun x => H ∣ P_fn x)) (Finset.filter_subset _ D) hZ_ge
          (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0))
          (hinj.mono (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1))
          (fun p hp => by
            have hp_reg := (Finset.mem_filter.mp hp).1
            have hpS := (Finset.mem_filter.mp hp_reg).1
            refine ⟨(hS p hpS).1, (hS p hpS).2.1, fun x hx => ?_⟩
            obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hx).2
            have hP0 : eval2 p.1 (p.2.eval x₀) (P_fn x) = 0 := by
              change eval2Hom p.1 (p.2.eval x₀) (P_fn x) = 0
              rw [hq, map_mul, eval2Hom_apply, (Finset.mem_filter.mp hp).2, zero_mul]
            have hev := ckEvalPoly0_eval_eq G₀ x₀ x p.1 (linShiftPoly u₀ u₁ x) p.2
              (hS p hpS).1 (hS p hpS).2.2 (hx₀_U p hp_reg)
            rw [hP0, linShiftPoly_eval] at hev
            have hsub0 := (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ (hx₀_U p hp_reg))
            exact sub_eq_zero.mp hsub0)
        exact le_trans hc (Nat.le_mul_of_pos_right _ hHd_pos)
      calc S_A.card
          ≤ ∑ H ∈ hs_A.toFinset, (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card :=
            Finset.card_biUnion_le
        _ ≤ (hs_A.map fun H => (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card).sum :=
            finset_toFinset_sum_le_list_sum hs_A _
        _ ≤ (hs_A.map fun H => (D.card - T + 1) * H.natDegree).sum := by
            have hle : ∀ l' : List (Poly2 K), (∀ H ∈ l', H ∈ hs_A) →
                (l'.map fun H => (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card).sum ≤
                (l'.map fun H => (D.card - T + 1) * H.natDegree).sum := by
              intro l' hl'; induction l' with
              | nil => simp
              | cons H t iht =>
                have ha := hH_A H (hl' H (List.mem_cons_self ..))
                have ht := iht (fun g hg => hl' g (List.mem_cons_of_mem H hg))
                simp only [List.map_cons, List.sum_cons]; omega
            exact hle hs_A (fun _ h => h)
        _ = (D.card - T + 1) * (hs_A.map Polynomial.natDegree).sum :=
            list_map_const_mul_sum hs_A _ _
        _ ≤ (D.card - T + 1) * (hs_horiz.map Polynomial.natDegree).sum :=
            Nat.mul_le_mul_left _ (list_filter_map_sum_le isCaseA Polynomial.natDegree hs_horiz)
        _ ≤ (D.card - T + 1) * l := Nat.mul_le_mul_left _ hsum_d_horiz
    have hu1 := Finset.card_union_le S_sing (S_vert ∪ S_A)
    have hu2 := Finset.card_union_le S_vert S_A
    omega
  · -- Bound `S_B.card * (T - Kdim + 1)`.
    have hH_B : ∀ H ∈ hs_B,
        (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card * (T - Kdim + 1) ≤
          D.card * (degZ2 H * ckTP0 Kdim l + H.natDegree * (ckDS0 Kdim * a + 1)) := by
      intro H hH
      have hH_horiz : H ∈ hs_horiz := (List.mem_filter.mp hH).1
      have hH_irr : Irreducible H := hhs_irr H (List.mem_filter.mp hH_horiz).1
      have hHd_pos : 0 < H.natDegree := of_decide_eq_true (List.mem_filter.mp hH_horiz).2
      have hnotA : ¬ (Kdim ≤ (D.filter (fun x => H ∣ P_fn x)).card) := by
        have hfalse : isCaseA H = false := by
          have hb := (List.mem_filter.mp hH).2
          cases h : isCaseA H <;> simp_all
        exact of_decide_eq_false hfalse
      let Z_H := D.filter (fun x => H ∣ P_fn x)
      have hnotA' : ¬ (Kdim ≤ Z_H.card) := hnotA
      let E_H := D \ Z_H
      let S_H := S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)
      have hleft : ∀ p ∈ S_H, T - Kdim + 1 ≤
          (E_H.filter (fun x => p.2.eval x = u₀ x + p.1 * u₁ x)).card := by
        intro p hp
        have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        let A := agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2
        have hsplit : A = (A ∩ Z_H) ∪ (E_H.filter (fun x => p.2.eval x = u₀ x + p.1 * u₁ x)) := by
          ext x; simp only [A, E_H, agreeSet, Finset.mem_union, Finset.mem_inter,
            Finset.mem_filter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (A ∩ Z_H) (E_H.filter (fun x => p.2.eval x = u₀ x + p.1 * u₁ x)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).2
        have hcard_eq : A.card = (A ∩ Z_H).card +
            (E_H.filter (fun x => p.2.eval x = u₀ x + p.1 * u₁ x)).card := by
          conv_lhs => rw [hsplit]; exact Finset.card_union_of_disjoint hdisj
        have hinter : (A ∩ Z_H).card ≤ Z_H.card := Finset.card_le_card Finset.inter_subset_right
        have hA_ge : T ≤ A.card := (hS p hpS).2.1
        omega
      have hright : ∀ x ∈ E_H,
          (S_H.filter (fun p => p.2.eval x = u₀ x + p.1 * u₁ x)).card ≤
            degZ2 H * ckTP0 Kdim l + H.natDegree * (ckDS0 Kdim * a + 1) := by
        intro x hx
        have hxD : x ∈ D := (Finset.mem_sdiff.mp hx).1
        have hndvd : ¬ (H ∣ P_fn x) := fun hd =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxD, hd⟩)
        let R_x : Poly1 K := Polynomial.resultant H (P_fn x) H.natDegree (ckTP0 Kdim l)
        have hR_ne : R_x ≠ 0 :=
          resultant_ne_zero_of_irreducible_not_dvd hH_irr hHd_pos hndvd (hP_deg x).2
        have hR_deg : R_x.natDegree ≤ degZ2 H * ckTP0 Kdim l + H.natDegree * (ckDS0 Kdim * a + 1) :=
          bivariate_bezout_degZ H (P_fn x) le_rfl (hP_deg x).1
        let S_hit := S_H.filter (fun p => p.2.eval x = u₀ x + p.1 * u₁ x)
        have hinj_hit : Set.InjOn Prod.fst (S_hit : Set (K × K[X])) :=
          hinj.mono (fun p hp =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
        have hsub : S_hit.image Prod.fst ⊆ R_x.roots.toFinset := by
          intro z₀ hz₀
          rcases Finset.mem_image.mp hz₀ with ⟨p, hp, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
          have hpH := (Finset.mem_filter.mp hp).1
          have hp_reg := (Finset.mem_filter.mp hpH).1
          have hpS := (Finset.mem_filter.mp hp_reg).1
          have hpx := (Finset.mem_filter.mp hp).2
          have hH0 : (H.map (Polynomial.evalRingHom p.1)).eval (p.2.eval x₀) = 0 :=
            (Finset.mem_filter.mp hpH).2
          have hP0 : ((P_fn x).map (Polynomial.evalRingHom p.1)).eval (p.2.eval x₀) = 0 := by
            change eval2 p.1 (p.2.eval x₀) (P_fn x) = 0
            rw [ckEvalPoly0_eval_eq G₀ x₀ x p.1 (linShiftPoly u₀ u₁ x) p.2
              (hS p hpS).1 (hS p hpS).2.2 (hx₀_U p hp_reg), linShiftPoly_eval, hpx, sub_self,
                mul_zero]
          exact resultant_map_eq_zero_of_common_root (Polynomial.evalRingHom p.1)
            H (P_fn x) le_rfl (hP_deg x).2 (Or.inl (Nat.ne_of_gt hHd_pos)) hH0 hP0
        calc S_hit.card
            = (S_hit.image Prod.fst).card := (Finset.card_image_of_injOn hinj_hit).symm
          _ ≤ R_x.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ R_x.roots.card := Multiset.toFinset_card_le _
          _ ≤ R_x.natDegree := Polynomial.card_roots' _
          _ ≤ degZ2 H * ckTP0 Kdim l + H.natDegree * (ckDS0 Kdim * a + 1) := hR_deg
      have hdc := double_count_card_mul_le S_H E_H (fun p x => p.2.eval x =
        u₀ x + p.1 * u₁ x) hleft hright
      exact le_trans hdc (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset))
    calc S_B.card * (T - Kdim + 1)
        ≤ (∑ H ∈ hs_B.toFinset, (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card) *
            (T - Kdim + 1) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ ≤ (hs_B.map fun H => (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card).sum *
            (T - Kdim + 1) := Nat.mul_le_mul_right _ (finset_toFinset_sum_le_list_sum hs_B _)
      _ = (hs_B.map fun H =>
            (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card * (T - Kdim + 1)).sum :=
          (list_map_mul_const_sum hs_B _ _).symm
      _ ≤ (hs_B.map fun H => D.card * (degZ2 H * ckTP0 Kdim l + H.natDegree * (ckDS0 Kdim * a +
        1))).sum := by
          have hle : ∀ l' : List (Poly2 K), (∀ H ∈ l', H ∈ hs_B) →
              (l'.map fun H =>
                (S_reg.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)).card * (T - Kdim + 1)).sum ≤
              (l'.map fun H => D.card * (degZ2 H * ckTP0 Kdim l + H.natDegree * (ckDS0 Kdim * a +
                1))).sum := by
            intro l' hl'; induction l' with
            | nil => simp
            | cons H t iht =>
              have ha := hH_B H (hl' H (List.mem_cons_self ..))
              have ht := iht (fun g hg => hl' g (List.mem_cons_of_mem H hg))
              simp only [List.map_cons, List.sum_cons]; omega
          exact hle hs_B (fun _ h => h)
      _ = D.card * ((hs_B.map degZ2).sum * ckTP0 Kdim l +
            (hs_B.map Polynomial.natDegree).sum * (ckDS0 Kdim * a + 1)) := by
          rw [list_map_const_mul_sum, list_map_add_sum, list_map_mul_const_sum,
            list_map_mul_const_sum]
      _ ≤ D.card * (a * ckTP0 Kdim l + l * (ckDS0 Kdim * a + 1)) := by
          refine Nat.mul_le_mul_left D.card (Nat.add_le_add ?_ ?_)
          · exact Nat.mul_le_mul_right _
              (le_trans (list_filter_map_sum_le _ degZ2 hs_horiz) hsum_z_horiz)
          · exact Nat.mul_le_mul_right _
              (le_trans (list_filter_map_sum_le _ Polynomial.natDegree hs_horiz) hsum_d_horiz)

/-- **Elementary Order-0 Pair Bound (`card_badShifts_Poly3_r0_le`):**
For ANY nonzero `Q_0 : Poly3R0 K` with `degZR0 Q_0 <= A`, `Q_0.natDegree <= L_0`,
`CharGt K (L_0 + 1)`, and `¬ HasPairCA D Kdim T u_0 u_1`, every distinct-`z_0` set `S`
vanishing on `Q_0` satisfies `S.card <= r0Bound D.card Kdim T A L_0`. -/
theorem card_badShifts_Poly3_r0_le
    (D : Finset K) (u₀ u₁ : K → K) {Kdim T A L₀ : ℕ}
    (hK : 2 ≤ Kdim) (hKT : Kdim ≤ T) (hTD : T ≤ D.card)
    (hnoCA : ¬ HasPairCA D Kdim T u₀ u₁)
    (hchar_L : CharGt K (L₀ + 1))
    (Q₀ : Poly3R0 K) (hQ₀ : Q₀ ≠ 0) (hQz : degZR0 Q₀ ≤ A) (hQl : Q₀.natDegree ≤ L₀)
    (S : Finset (K × K[X])) (hinj : Set.InjOn Prod.fst (S : Set (K × K[X])))
    (hS : ∀ p ∈ S, p.2.natDegree < Kdim ∧
      T ≤ (agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2).card ∧
      evalJet3R0 p.1 p.2 Q₀ = 0) :
    S.card ≤ r0Bound D.card Kdim T A L₀ := by
  classical
  obtain ⟨u_Q, fs, hu_Q, hfs_irr, hQ_fac⟩ := ufd_exists_irred_factors_poly3_r0 Q₀ hQ₀
  have hfs_ne : ∀ g ∈ fs, g ≠ 0 := fun g hg => (hfs_irr g hg).ne_zero
  have hsum_z : (fs.map degZR0).sum ≤ A := by
    have h := degZ_r0_list_prod_le u_Q hu_Q.ne_zero fs hfs_ne
    rw [← hQ_fac] at h; exact le_trans h hQz
  have hsum_l : (fs.map Polynomial.natDegree).sum ≤ L₀ := by
    have h := natDegree_list_prod_le u_Q hu_Q.ne_zero fs hfs_ne
    rw [← hQ_fac] at h; exact le_trans h hQl
  have hcover : ∀ p ∈ S, ∃ g ∈ fs, evalJet3R0 p.1 p.2 g = 0 := by
    intro p hp
    have hprod0 : evalJet3R0Hom p.1 p.2 fs.prod = 0 := by
      have hmul0 : evalJet3R0Hom p.1 p.2 u_Q * evalJet3R0Hom p.1 p.2 fs.prod = 0 := by
        rw [← map_mul, ← hQ_fac]; exact (hS p hp).2.2
      exact (mul_eq_zero.mp hmul0).resolve_left (hu_Q.map (evalJet3R0Hom p.1 p.2)).ne_zero
    rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hprod0
    obtain ⟨g, hg, hgv⟩ := hprod0
    exact ⟨g, hg, hgv⟩
  by_cases hL0 : L₀ = 0
  · -- Pure `(z, X)` case: every `g ∈ fs` has `g.natDegree = 0`.
    subst hL0
    have hQ0_C : Q₀ = Polynomial.C (Q₀.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQl)
    have hc_ne : Q₀.coeff 0 ≠ 0 := fun h0 => hQ₀ (by rw [hQ0_C, h0, map_zero])
    have hZ_van : ∀ z₀ ∈ S.image Prod.fst, (Q₀.coeff 0).map (Polynomial.evalRingHom z₀) = 0 := by
      intro z₀ hz₀
      rcases Finset.mem_image.mp hz₀ with ⟨p, hp, rfl⟩
      have hv := (hS p hp).2.2
      rw [hQ0_C, evalJet3_r0_C] at hv
      exact hv
    have hc := card_vanish_ZX_le (Q₀.coeff 0) hc_ne (S.image Prod.fst) hZ_van
    rw [Finset.card_image_of_injOn hinj] at hc
    have hdeg_le : degZZX (Q₀.coeff 0) ≤ A :=
      Finset.sup_le fun ix _ => degZ_r0_le_iff.mp hQz 0 ix
    unfold r0Bound; simp only [ite_true]; omega
  · have hL_pos : 1 ≤ L₀ := Nat.pos_of_ne_zero hL0
    -- Build split `(S_nonB_g, S_B_g)` for every factor `g ∈ fs`.
    have hsplit_g : ∀ g ∈ fs,
        ∃ (S_nonB S_B : Finset (K × K[X])),
          S.filter (fun p => evalJet3R0 p.1 p.2 g = 0) ⊆ S_nonB ∪ S_B ∧
          S_nonB.card ≤ degZR0 g + (D.card - T + 1) * g.natDegree + (2 * L₀ - 1) * degZR0 g ∧
          S_B.card * (T - Kdim + 1) ≤
            D.card * (degZR0 g * ckTP0 Kdim L₀ + g.natDegree * (ckDS0 Kdim * A + 1)) := by
      intro g hg
      let S_g := S.filter (fun p => evalJet3R0 p.1 p.2 g = 0)
      have hg_irr := hfs_irr g hg
      have hg_z_le : degZR0 g ≤ A :=
        le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg,
          rfl⟩)) hsum_z
      have hg_l_le : g.natDegree ≤ L₀ :=
        le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg,
          rfl⟩)) hsum_l
      by_cases hgl0 : g.natDegree = 0
      · refine ⟨S_g, ∅, by simp [S_g], ?_, by simp⟩
        have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgl0
        have hc_ne : g.coeff 0 ≠ 0 := fun h0 => hg_irr.ne_zero (by rw [hgC, h0, map_zero])
        have hZ_van : ∀ z₀ ∈ S_g.image Prod.fst, (g.coeff 0).map (Polynomial.evalRingHom z₀) =
          0 := by
          intro z₀ hz₀
          rcases Finset.mem_image.mp hz₀ with ⟨p, hp, rfl⟩
          have hv := (Finset.mem_filter.mp hp).2
          rw [hgC, evalJet3_r0_C] at hv; exact hv
        have hc := card_vanish_ZX_le (g.coeff 0) hc_ne (S_g.image Prod.fst) hZ_van
        rw [Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))] at hc
        have hdeg_le : degZZX (g.coeff 0) ≤ degZR0 g :=
          Finset.sup_le fun ix _ => degZ_r0_le_iff.mp le_rfl 0 ix
        dsimp only [S_g]
        omega
      · have hgl_pos : 1 ≤ g.natDegree := Nat.pos_of_ne_zero hgl0
        obtain ⟨S_nonB, S_B, hsub, hnonB, hB⟩ := card_badShifts_irred_r0_split D u₀ u₁
          hK hKT hTD hnoCA g hg_irr le_rfl rfl hgl_pos (hchar_L.mono (by omega))
          S_g (hinj.mono (Finset.filter_subset _ _))
          (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).1,
            (hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
        refine ⟨S_nonB, S_B, hsub, ?_, ?_⟩
        · have hmul : (2 * g.natDegree - 1) * degZR0 g ≤ (2 * L₀ - 1) * degZR0 g :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · have hTP_mono : ckTP0 Kdim g.natDegree ≤ ckTP0 Kdim L₀ := by
            unfold ckTP0
            exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
          have hnum : degZR0 g * ckTP0 Kdim g.natDegree + g.natDegree * (ckDS0 Kdim * degZR0 g +
            1) ≤
              degZR0 g * ckTP0 Kdim L₀ + g.natDegree * (ckDS0 Kdim * A + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hTP_mono)
              (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg_z_le) 1))
          exact le_trans hB (Nat.mul_le_mul_left D.card hnum)
    -- Aggregate `S_nonB` and `S_B` across `fs`.
    choose S_nonB_fn h_exB using hsplit_g
    choose S_B_fn h_spec using h_exB
    let S_nonB_all := fs.toFinset.biUnion (fun g => if h : g ∈ fs then S_nonB_fn g h else ∅)
    let S_B_all := fs.toFinset.biUnion (fun g => if h : g ∈ fs then S_B_fn g h else ∅)
    have hS_sub : S ⊆ S_nonB_all ∪ S_B_all := by
      intro p hp
      obtain ⟨g, hg, hgv⟩ := hcover p hp
      have hp_mem := (h_spec g hg).1 (Finset.mem_filter.mpr ⟨hp, hgv⟩)
      rcases Finset.mem_union.mp hp_mem with h1 | h2
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, ?_⟩)
        simpa [hg] using h1
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, ?_⟩)
        simpa [hg] using h2
    have hnonB_all : S_nonB_all.card ≤ A + (D.card - T + 1) * L₀ + (2 * L₀ - 1) * A := by
      have h1 : S_nonB_all.card ≤ (fs.map fun g =>
          if h : g ∈ fs then (S_nonB_fn g h).card else 0).sum := by
        refine le_trans Finset.card_biUnion_le ?_
        have hcongr : ∑ g ∈ fs.toFinset, (if h : g ∈ fs then S_nonB_fn g h else ∅).card =
            ∑ g ∈ fs.toFinset, (if h : g ∈ fs then (S_nonB_fn g h).card else 0) := by
          refine Finset.sum_congr rfl fun g _ => ?_; split_ifs <;> simp
        rw [hcongr]
        exact finset_toFinset_sum_le_list_sum fs _
      have h2 : (fs.map fun g => if h : g ∈ fs then (S_nonB_fn g h).card else 0).sum ≤
          (fs.map fun g => degZR0 g + (D.card - T + 1) * g.natDegree +
            (2 * L₀ - 1) * degZR0 g).sum := by
        have hle : ∀ l : List (Poly3R0 K), (∀ g ∈ l, g ∈ fs) →
            (l.map fun g => if h : g ∈ fs then (S_nonB_fn g h).card else 0).sum ≤
            (l.map fun g => degZR0 g + (D.card - T + 1) * g.natDegree +
              (2 * L₀ - 1) * degZR0 g).sum := by
          intro l hl; induction l with
          | nil => simp
          | cons g t iht =>
            have hg := hl g (List.mem_cons_self ..)
            have ht := iht (fun x hx => hl x (List.mem_cons_of_mem g hx))
            simp only [List.map_cons, List.sum_cons, dite_eq_left hg]
            have hgb := (h_spec g hg).2.1
            omega
        exact hle fs (fun _ h => h)
      have h3 : (fs.map fun g => degZR0 g + (D.card - T + 1) * g.natDegree +
        (2 * L₀ - 1) * degZR0 g).sum =
          (fs.map degZR0).sum + (D.card - T + 1) * (fs.map Polynomial.natDegree).sum +
            (2 * L₀ - 1) * (fs.map degZR0).sum := by
        rw [list_map_add_sum, list_map_add_sum, list_map_const_mul_sum, list_map_const_mul_sum]
      have h4 : (D.card - T + 1) * (fs.map Polynomial.natDegree).sum ≤ (D.card - T + 1) * L₀ :=
        Nat.mul_le_mul_left _ hsum_l
      have h5 : (2 * L₀ - 1) * (fs.map degZR0).sum ≤ (2 * L₀ - 1) * A :=
        Nat.mul_le_mul_left _ hsum_z
      omega
    have hB_all : S_B_all.card * (T - Kdim + 1) ≤
        D.card * (A * ckTP0 Kdim L₀ + L₀ * (ckDS0 Kdim * A + 1)) := by
      have h1 : S_B_all.card ≤ (fs.map fun g =>
          if h : g ∈ fs then (S_B_fn g h).card else 0).sum := by
        refine le_trans Finset.card_biUnion_le ?_
        have hcongr : ∑ g ∈ fs.toFinset, (if h : g ∈ fs then S_B_fn g h else ∅).card =
            ∑ g ∈ fs.toFinset, (if h : g ∈ fs then (S_B_fn g h).card else 0) := by
          refine Finset.sum_congr rfl fun g _ => ?_; split_ifs <;> simp
        rw [hcongr]
        exact finset_toFinset_sum_le_list_sum fs _
      calc S_B_all.card * (T - Kdim + 1)
          ≤ (fs.map fun g => if h : g ∈ fs then (S_B_fn g h).card else 0).sum * (T - Kdim + 1) :=
            Nat.mul_le_mul_right _ h1
        _ = (fs.map fun g => (if h : g ∈ fs then (S_B_fn g h).card else 0) * (T - Kdim + 1)).sum :=
            (list_map_mul_const_sum fs _ _).symm
        _ ≤ (fs.map fun g => D.card * (degZR0 g * ckTP0 Kdim L₀ +
              g.natDegree * (ckDS0 Kdim * A + 1))).sum := by
            have hle : ∀ l : List (Poly3R0 K), (∀ g ∈ l, g ∈ fs) →
                (l.map fun g => (if h : g ∈ fs then (S_B_fn g h).card else 0) * (T - Kdim +
                  1)).sum ≤
                (l.map fun g => D.card * (degZR0 g * ckTP0 Kdim L₀ +
                  g.natDegree * (ckDS0 Kdim * A + 1))).sum := by
              intro l hl; induction l with
              | nil => simp
              | cons g t iht =>
                have hg := hl g (List.mem_cons_self ..)
                have ht := iht (fun x hx => hl x (List.mem_cons_of_mem g hx))
                simp only [List.map_cons, List.sum_cons, dite_eq_left hg]
                have hgb := (h_spec g hg).2.2
                omega
            exact hle fs (fun _ h => h)
        _ = D.card * ((fs.map degZR0).sum * ckTP0 Kdim L₀ +
              (fs.map Polynomial.natDegree).sum * (ckDS0 Kdim * A + 1)) := by
            rw [list_map_const_mul_sum, list_map_add_sum, list_map_mul_const_sum,
              list_map_mul_const_sum]
        _ ≤ D.card * (A * ckTP0 Kdim L₀ + L₀ * (ckDS0 Kdim * A + 1)) :=
            Nat.mul_le_mul_left D.card (Nat.add_le_add (Nat.mul_le_mul_right _ hsum_z)
              (Nat.mul_le_mul_right _ hsum_l))
    have hB_cdiv : S_B_all.card ≤
        cdiv (D.card * (A * ckTP0 Kdim L₀ + L₀ * (ckDS0 Kdim * A + 1))) (T - Kdim + 1) :=
      le_cdiv_of_mul_le (Nat.succ_pos _) hB_all
    have hS_le : S.card ≤ S_nonB_all.card + S_B_all.card :=
      le_trans (Finset.card_le_card hS_sub) (Finset.card_union_le _ _)
    unfold r0Bound
    simp only [hL0, ite_false]
    dsimp only [ckTP0] at hB_cdiv
    omega

end Order0Base

end Papers.grand_capacity_rs
