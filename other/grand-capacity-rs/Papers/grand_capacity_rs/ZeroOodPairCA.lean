module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.ZeroOodOrder0

import Mathlib.Tactic

/-!
# Theorem 4.7: Unified Elementary Order-1 Affine-Line Pair Bound (`verRPStar`)

Combines valuation-ring multi-branch elimination, derivative-drop conservation, and the
order-0 base case to prove the unified regular pair bound `badAffineShifts_card_le_verR_star`
uniformly across all punctured domains `T <= |S| <= n`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 5: Lemma 4.3 Curve Bound and Order `r = 1` Superadditivity -/

section Order1Core

variable {K : Type*} [Field K] [DecidableEq K] [Infinite K]

omit [Infinite K] in
/-- **Lemma 4.3 Horizontal-Curve Split Bound:**
For ANY irreducible horizontal curve `H : Poly2 K` (`degZ2 H = aH`, `H.natDegree = dH >= 1`),
trivariate `C : Poly3 K` (`not (C H ∣ C)`, degrees `(aC, lC, bC)` with `bC <= lC`), and family
`P_fn : K -> Poly3 K` of degree bounds `(dPz, TP, BP)` (`BP <= TP`):
every distinct-`z_0` set `S` of regular solutions on `H = 0, C = 0` splits into `S_A ∪ S_B` with
`S_A.card <= (D.card - T + 1) * bC` and
`S_B.card * (T - Kdim + 1) <= D.card * (aH * ryC + dH * rzC)`,
where `rzC = aC * BP + bC * dPz` and `ryC = lC * BP + bC * TP - bC * BP`. -/
theorem card_badShifts_on_horiz_curve_via_lemma6
    (D : Finset K) (u₀ u₁ : K → K) (x₀ : K) {Kdim T aC ℓC bC dPz TP BP : ℕ}
    (hK : 1 ≤ Kdim) (hKT : Kdim ≤ T) (hTD : T ≤ D.card)
    (hnoCA : ¬ HasPairCA D Kdim T u₀ u₁)
    (H : Poly2 K) (hH_irr : Irreducible H) (hHd_pos : 0 < H.natDegree)
    (C : Poly3 K) (hndvd : ¬ (Polynomial.C H ∣ C))
    (hCz : degZ3 C ≤ aC) (hCtot : degTot3 C ≤ ℓC) (hCy1 : degY1P3 C ≤ bC) (hbL : bC ≤ ℓC)
    (P_fn : K → Poly3 K) (hBT : BP ≤ TP)
    (hP_deg : ∀ x ∈ D, degZ3 (P_fn x) ≤ dPz ∧ degTot3 (P_fn x) ≤ TP ∧ degY1P3 (P_fn x) ≤ BP)
    (S : Finset (K × K[X])) (hinj : Set.InjOn Prod.fst (S : Set (K × K[X])))
    (hS : ∀ p ∈ S, p.2.natDegree < Kdim ∧
      T ≤ (agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2).card ∧
      eval2 p.1 (p.2.eval x₀) H = 0 ∧
      eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) C = 0 ∧
      eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) C.derivative ≠ 0 ∧
      ∀ x ∈ D, eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) (P_fn x) = 0 ↔
        p.2.eval x = u₀ x + p.1 * u₁ x) :
    ∃ (S_A S_B : Finset (K × K[X])),
      S ⊆ S_A ∪ S_B ∧
      S_A.card ≤ (D.card - T + 1) * bC ∧
      S_B.card * (T - Kdim + 1) ≤
        D.card * (degZ2 H * (ℓC * BP + bC * TP - bC * BP) + H.natDegree * (aC * BP +
          bC * dPz)) := by
  classical
  obtain ⟨d₀, hd₀_le, isZero, W, hW_prop, hbranch⟩ :=
    lemma6_eps_multibranch H hH_irr C hndvd hCz hCtot hCy1 hbL
  set rzC := aC * BP + bC * dPz
  set ryC := ℓC * BP + bC * TP - bC * BP
  -- Branch zero-sets `Z_branch γ := {x ∈ D | isZero γ (P_fn x)}`.
  let Z_branch : Fin d₀ → Finset K := fun γ => D.filter (fun x => isZero γ (P_fn x))
  let S_A_γ : Fin d₀ → Finset (K × K[X]) := fun γ =>
    if Kdim ≤ (Z_branch γ).card then
      S.filter (fun p => ∀ x ∈ Z_branch γ, p.2.eval x = u₀ x + p.1 * u₁ x)
    else ∅
  let S_A : Finset (K × K[X]) := Finset.univ.biUnion S_A_γ
  let S_B : Finset (K × K[X]) := S \ S_A
  refine ⟨S_A, S_B, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hmem : p ∈ S_A
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hmem⟩)
  · -- Case A bound: at most `e + 1` per branch `γ : Fin d₀`, total `≤ (e + 1) * d₀ ≤ (e + 1) * bC`.
    have hγ_le : ∀ γ : Fin d₀, (S_A_γ γ).card ≤ D.card - T + 1 := by
      intro γ
      dsimp only [S_A_γ]
      split_ifs with hZ
      · exact caseA_badShifts_le_e_add_one D u₀ u₁ hK hKT hTD hnoCA
          (Z_branch γ) (Finset.filter_subset _ D) hZ
          (S.filter (fun p => ∀ x ∈ Z_branch γ, p.2.eval x = u₀ x + p.1 * u₁ x))
          (hinj.mono (Finset.filter_subset _ _))
          (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).1,
            (hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
      · simp
    calc S_A.card
        ≤ ∑ γ : Fin d₀, (S_A_γ γ).card := Finset.card_biUnion_le
      _ ≤ ∑ _γ : Fin d₀, (D.card - T + 1) := Finset.sum_le_sum (fun γ _ => hγ_le γ)
      _ = d₀ * (D.card - T + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = (D.card - T + 1) * d₀ := mul_comm _ _
      _ ≤ (D.card - T + 1) * bC := Nat.mul_le_mul_left _ hd₀_le
  · -- Case B bound: double-count `(p, x) ∈ S_B × D` where
    -- `eval2 p.1 (p.2.eval x₀) (W (P_fn x) BP) = 0`.
    have hleft : ∀ p ∈ S_B, T - Kdim + 1 ≤
        (D.filter (fun x => eval2 p.1 (p.2.eval x₀) (W (P_fn x) BP) = 0)).card := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
      have hp_notA : p ∉ S_A := (Finset.mem_sdiff.mp hp).2
      have hSp := hS p hpS
      obtain ⟨γ, hγ⟩ :=
        hbranch p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) hSp.2.2.1 hSp.2.2.2.1 hSp.2.2.2.2.1
      -- Must have `(Z_branch γ).card < Kdim`, else `p ∈ S_A_γ γ ⊆ S_A`.
      have hZ_lt : (Z_branch γ).card < Kdim := by
        by_contra hge
        push Not at hge
        apply hp_notA
        refine Finset.mem_biUnion.mpr ⟨γ, Finset.mem_univ γ, ?_⟩
        dsimp only [S_A_γ]
        rw [ite_eq_left hge]
        refine Finset.mem_filter.mpr ⟨hpS, fun x hx => ?_⟩
        have hxD := (Finset.mem_filter.mp hx).1
        have hisZ := (Finset.mem_filter.mp hx).2
        have hP0 := (hγ (P_fn x) (hP_deg x hxD).2.2).1 hisZ
        exact (hSp.2.2.2.2.2 x hxD).mp hP0
      -- Every `x ∈ agreeSet \ Z_branch γ` has `eval2 p.1 (p.2.eval x₀) (W (P_fn x) BP) = 0`.
      let A := agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2
      have hsub : A \ Z_branch γ ⊆ D.filter (fun x => eval2 p.1 (p.2.eval x₀) (W (P_fn x) BP) =
        0) := by
        intro x hx
        have hxA := (Finset.mem_sdiff.mp hx).1
        have hxD : x ∈ D := (Finset.mem_filter.mp hxA).1
        have hpx : p.2.eval x = u₀ x + p.1 * u₁ x := (Finset.mem_filter.mp hxA).2
        have hnotZ : ¬ isZero γ (P_fn x) := fun hz =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxD, hz⟩)
        have hP0 : eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) (P_fn x) = 0 :=
          (hSp.2.2.2.2.2 x hxD).mpr hpx
        exact Finset.mem_filter.mpr ⟨hxD, (hγ (P_fn x) (hP_deg x hxD).2.2).2 hnotZ hP0⟩
      have hcard_sdiff : A.card ≤ (A ∩ Z_branch γ).card + (A \ Z_branch γ).card := by
        refine le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le _ _)
        by_cases hz : x ∈ Z_branch γ
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hz⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hz⟩)
      have hinter : (A ∩ Z_branch γ).card ≤ (Z_branch γ).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hsub_card := Finset.card_le_card hsub
      have hA_ge : T ≤ A.card := hSp.2.1
      omega
    have hright : ∀ x ∈ D,
        (S_B.filter (fun p => eval2 p.1 (p.2.eval x₀) (W (P_fn x) BP) = 0)).card ≤
          degZ2 H * ryC + H.natDegree * rzC := by
      intro x hxD
      obtain ⟨hndvd_W, hWz_d₀, hWy_d₀⟩ := hW_prop (P_fn x) (hP_deg x hxD).1 (hP_deg x hxD).2.1
        (hP_deg x hxD).2.2 hBT
      have hWz : degZ2 (W (P_fn x) BP) ≤ rzC := by
        have h1 : d₀ * dPz ≤ bC * dPz := Nat.mul_le_mul_right dPz hd₀_le
        dsimp only [rzC]; omega
      have hWy : degY0_2 (W (P_fn x) BP) ≤ ryC := by
        have h1 : d₀ * (TP - BP) ≤ bC * (TP - BP) := Nat.mul_le_mul_right _ hd₀_le
        have h2 : d₀ * TP - d₀ * BP = d₀ * (TP - BP) := (Nat.mul_sub_left_distrib d₀ TP BP).symm
        have h3 : bC * TP - bC * BP = bC * (TP - BP) := (Nat.mul_sub_left_distrib bC TP BP).symm
        have h4 : d₀ * BP ≤ d₀ * TP := Nat.mul_le_mul_left d₀ hBT
        have h5 : bC * BP ≤ bC * TP := Nat.mul_le_mul_left bC hBT
        dsimp only [ryC]; omega
      let R_x : Poly1 K := Polynomial.resultant H (W (P_fn x) BP) H.natDegree ryC
      have hR_ne : R_x ≠ 0 :=
        resultant_ne_zero_of_irreducible_not_dvd hH_irr hHd_pos hndvd_W hWy
      have hR_deg : R_x.natDegree ≤ degZ2 H * ryC + H.natDegree * rzC :=
        bivariate_bezout_degZ H (W (P_fn x) BP) le_rfl hWz
      let S_hit := S_B.filter (fun p => eval2 p.1 (p.2.eval x₀) (W (P_fn x) BP) = 0)
      have hinj_hit : Set.InjOn Prod.fst (S_hit : Set (K × K[X])) :=
        hinj.mono (fun p hp => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
      have hsub : S_hit.image Prod.fst ⊆ R_x.roots.toFinset := by
        intro z₀ hz₀
        rcases Finset.mem_image.mp hz₀ with ⟨p, hp, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
        have hpS : p ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
        have hH0 : (H.map (Polynomial.evalRingHom p.1)).eval (p.2.eval x₀) = 0 := (hS p hpS).2.2.1
        have hW0 : ((W (P_fn x) BP).map (Polynomial.evalRingHom p.1)).eval (p.2.eval x₀) = 0 :=
          (Finset.mem_filter.mp hp).2
        exact resultant_map_eq_zero_of_common_root (Polynomial.evalRingHom p.1)
          H (W (P_fn x) BP) le_rfl hWy (Or.inl (Nat.ne_of_gt hHd_pos)) hH0 hW0
      calc S_hit.card
          = (S_hit.image Prod.fst).card := (Finset.card_image_of_injOn hinj_hit).symm
        _ ≤ R_x.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ R_x.roots.card := Multiset.toFinset_card_le _
        _ ≤ R_x.natDegree := Polynomial.card_roots' _
        _ ≤ degZ2 H * ryC + H.natDegree * rzC := hR_deg
    exact double_count_card_mul_le S_B D
      (fun p x => eval2 p.1 (p.2.eval x₀) (W (P_fn x) BP) = 0) hleft hright

private lemma sdiff_mul_gap_le {n m T Kdim s : ℕ}
    (hKT : Kdim ≤ T) (hTm : T ≤ m) (hmn : m ≤ n) (hs : s < Kdim) :
    (m - s) * (T - Kdim + 1) ≤ (n - Kdim + 1) * (T - s) := by
  have hs_m : s ≤ m := by omega
  have hs_T : s ≤ T := by omega
  have hKn : Kdim ≤ n := by omega
  zify [hs_m, hKT, hKn, hs_T]
  nlinarith

/-- **Unified Order-1 Regular Branch Bound (`card_badShifts_irred_r1_reg_star`):**
For a nonzero `G : Poly4 K` (`degZ4 G <= A`, `degTot4 G <= L_0`, `1 <= degY1P4 G <= B_1`),
using frozen global `(TP, BP, dPz)` without leading-coefficient peeling,
every distinct-`z_0` set `S_reg` of regular solutions (`evalJet4 z_0 f G = 0` and
`evalJet4 z_0 f G.derivative != 0`) on `D` (`T <= D.card <= n`) satisfies
`S_reg.card * d^2 <= (n - K + 1) * ((R_g + (e + 1) * degY1P4 G * S_g) * d + 2 * n * R_g * S_g)`. -/
theorem card_badShifts_irred_r1_reg_star
    (D : Finset K) (u₀ u₁ : K → K) {n Kdim T A L₀ B₁ : ℕ}
    (hchar : CharGt K Kdim) (hK : 2 ≤ Kdim) (hKT : Kdim ≤ T)
    (hTD : T ≤ D.card) (hDn : D.card ≤ n)
    (hnoCA : ¬ HasPairCA D Kdim T u₀ u₁)
    (G : Poly4 K) (hG_ne : G ≠ 0)
    (hGz : degZ4 G ≤ A) (hGtot : degTot4 G ≤ L₀)
    (hGb_pos : 1 ≤ degY1P4 G) (hGb_le : degY1P4 G ≤ B₁)
    (S_reg : Finset (K × K[X])) (hinj : Set.InjOn Prod.fst (S_reg : Set (K × K[X])))
    (hS : ∀ p ∈ S_reg, p.2.natDegree < Kdim ∧
      T ≤ (agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2).card ∧
      evalJet4 p.1 p.2 G = 0 ∧
      evalJet4 p.1 p.2 G.derivative ≠ 0) :
    let dPz := ckDS1 Kdim * A + 1
    let TP := ckTP1 Kdim L₀
    let BP := ckBP1 Kdim L₀ B₁
    let d := T - Kdim + 1
    let e := n - T
    let R_g := degZ4 G * BP + degY1P4 G * dPz
    let S_g := degTot4 G * BP + degY1P4 G * (TP - BP)
    S_reg.card * (d * d) ≤
      (n - Kdim + 1) * ((R_g + (e + 1) * degY1P4 G * S_g) * d + 2 * n * R_g * S_g) := by
  classical
  dsimp only
  have hℓ_pos : 1 ≤ degTot4 G := le_trans hGb_pos (degY1_4_le_degTot4 G)
  set dPz := ckDS1 Kdim * A + 1
  set TP := ckTP1 Kdim L₀
  set BP := ckBP1 Kdim L₀ B₁
  set d := T - Kdim + 1
  set e := n - T
  set R_g := degZ4 G * BP + degY1P4 G * dPz
  set S_g := degTot4 G * BP + degY1P4 G * (TP - BP)
  have hBP_le_TP : BP ≤ TP := Nat.min_le_left _ _
  have hTP_pos : 1 ≤ TP := by dsimp only [TP, ckTP1]; omega
  have hBP_pos : 1 ≤ BP := by
    dsimp only [BP, ckBP1]
    exact le_min hTP_pos (by omega)
  -- Step 1: Generic basepoint `x_0 ∈ K` via Lemma 3.4 (`exists_good_basepoint_r1`).
  obtain ⟨x₀, hx₀_deg, hx₀_U⟩ :=
    exists_good_basepoint_r1 G hG_ne S_reg (fun p hp => (hS p hp).2.2.2)
  let C₀ : Poly3 K := evalX4 x₀ G
  have hC₀_z : degZ3 C₀ ≤ degZ4 G := evalX4_degZ3_le x₀ G
  have hC₀_tot : degTot3 C₀ ≤ degTot4 G := evalX4_degTot3_le x₀ G
  have hC₀_y1 : degY1P3 C₀ = degY1P4 G := hx₀_deg
  have hC₀_ne : C₀ ≠ 0 := fun h0 => by rw [h0] at hC₀_y1; simp [degY1P3] at hC₀_y1; omega
  let P_fn : K → Poly3 K := fun x => ckEvalPoly1 G x₀ x (linShiftPoly u₀ u₁ x) Kdim
  have hP_deg : ∀ x ∈ D, degZ3 (P_fn x) ≤ dPz ∧ degTot3 (P_fn x) ≤ TP ∧ degY1P3 (P_fn x) ≤ BP := by
    intro x _
    have hloc := ckEvalPoly1_deg_bounds G x₀ x (linShiftPoly u₀ u₁ x) hK le_rfl le_rfl le_rfl
      hℓ_pos hGb_pos (linShiftPoly_natDegree_le u₀ u₁ x)
    refine ⟨le_trans hloc.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hGz) 1),
      le_trans hloc.2.1 (ckTP1_mono hGtot),
      le_trans hloc.2.2 (ckBP1_mono hGtot hGb_le)⟩
  have hP_iff : ∀ p ∈ S_reg, ∀ x ∈ D,
      eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) (P_fn x) = 0 ↔
        p.2.eval x = u₀ x + p.1 * u₁ x := by
    intro p hp x _
    have hev := ckEvalPoly1_eval_eq hchar G x₀ x p.1 (linShiftPoly u₀ u₁ x) p.2
      (hS p hp).1 (hS p hp).2.2.1 (hx₀_U p hp)
    rw [hev, linShiftPoly_eval, mul_eq_zero]
    have hpow : (eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) C₀.derivative) ^ (ckDS1 Kdim) ≠
      0 :=
      pow_ne_zero _ (hx₀_U p hp)
    constructor
    · intro h0; exact sub_eq_zero.mp (h0.resolve_left hpow)
    · intro heq; exact Or.inr (sub_eq_zero.mpr heq)
  -- Step 2: Factor `C_0 = u_c * cs.prod` directly in `Poly3 K`.
  obtain ⟨u_c, cs, hu_c, hcs_irr, hC₀_fac⟩ := ufd_exists_irred_factors_poly3 C₀ hC₀_ne
  have hcs_ne : ∀ c ∈ cs, c ≠ 0 := fun c hc => (hcs_irr c hc).ne_zero
  let cs_pos := cs.filter (fun c => decide (0 < degY1P3 c))
  have hsum_z_c : (cs_pos.map degZ3).sum ≤ degZ4 G := by
    have h1 := list_filter_map_sum_le (fun c : Poly3 K => decide (0 < degY1P3 c)) degZ3 cs
    have h2 := degZ3_list_prod_le u_c hu_c.ne_zero cs hcs_ne
    rw [← hC₀_fac] at h2; exact le_trans h1 (le_trans h2 hC₀_z)
  have hsum_tot_c : (cs_pos.map degTot3).sum ≤ degTot4 G := by
    have h1 := list_filter_map_sum_le (fun c : Poly3 K => decide (0 < degY1P3 c)) degTot3 cs
    have h2 := degTot3_list_prod_le u_c hu_c.ne_zero cs hcs_ne
    rw [← hC₀_fac] at h2; exact le_trans h1 (le_trans h2 hC₀_tot)
  have hsum_y1_c : (cs_pos.map degY1P3).sum ≤ degY1P4 G := by
    have h1 := list_filter_map_sum_le (fun c : Poly3 K => decide (0 < degY1P3 c)) degY1P3 cs
    have h2 := degY1_3_list_prod_le u_c hu_c.ne_zero cs hcs_ne
    rw [← hC₀_fac, hC₀_y1] at h2; exact le_trans h1 h2
  -- Every `p ∈ S_reg` vanishes on some positive-`y_1`-degree irreducible `c ∈ cs_pos`.
  have hcover_c : ∀ p ∈ S_reg, ∃ c ∈ cs_pos,
      eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) c = 0 := by
    intro p hp
    have hC₀_0 : eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) C₀ = 0 := by
      rw [← eval_evalJet4_eq_eval3_evalX4, (hS p hp).2.2.1, Polynomial.eval_zero]
    have hprod0 : eval3Hom p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) cs.prod = 0 := by
      have hmul0 : eval3Hom p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) u_c *
          eval3Hom p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) cs.prod = 0 := by
        rw [← map_mul, ← hC₀_fac]; exact hC₀_0
      exact (mul_eq_zero.mp hmul0).resolve_left
        (hu_c.map (eval3Hom p.1 (p.2.eval x₀) (p.2.derivative.eval x₀))).ne_zero
    rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hprod0
    obtain ⟨c, hc_mem, hc_ev0⟩ := hprod0
    refine ⟨c, List.mem_filter.mpr ⟨hc_mem, decide_eq_true ?_⟩, hc_ev0⟩
    by_contra hnotpos
    have hc0 : c.natDegree = 0 := by simpa [degY1P3] using Nat.eq_zero_of_not_pos hnotpos
    have hcC : c = Polynomial.C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc0
    obtain ⟨q, hq⟩ : c ∣ C₀ := by
      rw [hC₀_fac]; exact dvd_mul_of_dvd_right (List.dvd_prod hc_mem) u_c
    have hder_eq : C₀.derivative = c * q.derivative := by rw [hq, hcC, Polynomial.derivative_C_mul]
    apply hx₀_U p hp
    change eval3Hom p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) C₀.derivative = 0
    rw [hder_eq, map_mul, hc_ev0, zero_mul]
  -- Step 3: Per-factor unified bound for each `c ∈ cs_pos`.
  let R_c : Poly3 K → ℕ := fun c => degZ3 c * BP + degY1P3 c * dPz
  let T_c : Poly3 K → ℕ := fun c => degTot3 c * BP + degY1P3 c * (TP - BP)
  have hTc_eq : ∀ c : Poly3 K, degTot3 c * BP + degY1P3 c * TP - degY1P3 c * BP = T_c c := by
    intro c
    have h1 : degY1P3 c * BP ≤ degY1P3 c * TP := Nat.mul_le_mul_left _ hBP_le_TP
    have h2 : degY1P3 c * (TP - BP) = degY1P3 c * TP - degY1P3 c * BP :=
      Nat.mul_sub_left_distrib _ _ _
    dsimp only [T_c]; omega
  have hbound_c : ∀ c ∈ cs_pos,
      (S_reg.filter (fun p => eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) c =
        0)).card * (d * d) ≤
        (n - Kdim + 1) * ((R_c c + (e + 1) * degY1P3 c * T_c c) * d + 2 * n * R_c c * T_c c) := by
    intro c hc
    have hc_mem := (List.mem_filter.mp hc).1
    have hc_irr := hcs_irr c hc_mem
    have hcb_pos : 0 < degY1P3 c := of_decide_eq_true (List.mem_filter.mp hc).2
    have hcb_le_tot : degY1P3 c ≤ degTot3 c := degY1_3_le_degTot3 c
    have hTc_pos : 1 ≤ T_c c := by
      have h1 : 1 ≤ degTot3 c * BP := Nat.mul_pos (by omega) hBP_pos
      dsimp only [T_c]; omega
    let S_c := S_reg.filter (fun p => eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) c = 0)
    have hc_der_ne : ∀ p ∈ S_c,
        eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) c.derivative ≠ 0 := by
      intro p hp h0
      have hp_reg := (Finset.mem_filter.mp hp).1
      obtain ⟨q, hq⟩ : c ∣ C₀ := by
        rw [hC₀_fac]; exact dvd_mul_of_dvd_right (List.dvd_prod hc_mem) u_c
      apply hx₀_U p hp_reg
      change eval3Hom p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) C₀.derivative = 0
      rw [hq, Polynomial.derivative_mul, map_add, map_mul, map_mul]
      simp only [eval3Hom_apply, (Finset.mem_filter.mp hp).2, h0, zero_mul, add_zero]
    let Z_c := D.filter (fun x => c ∣ P_fn x)
    by_cases hZc : Kdim ≤ Z_c.card
    · -- Case A: `Z_c.card ≥ Kdim` -> `S_c.card ≤ D.card - T + 1 ≤ e + 1`.
      have hSc_le : S_c.card ≤ e + 1 := by
        have h1 := caseA_badShifts_le_e_add_one D u₀ u₁ (by omega) hKT hTD hnoCA
          Z_c (Finset.filter_subset _ D) hZc S_c (hinj.mono (Finset.filter_subset _ _))
          (fun p hp => by
            have hp_reg := (Finset.mem_filter.mp hp).1
            refine ⟨(hS p hp_reg).1, (hS p hp_reg).2.1, fun x hx => ?_⟩
            have hxD := (Finset.mem_filter.mp hx).1
            obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hx).2
            have hP0 : eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) (P_fn x) = 0 := by
              change eval3Hom p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) (P_fn x) = 0
              rw [hq, map_mul, eval3Hom_apply, (Finset.mem_filter.mp hp).2, zero_mul]
            exact (hP_iff p hp_reg x hxD).mp hP0)
        omega
      have hd_le_nK : d ≤ n - Kdim + 1 := by omega
      have hbc_Tc : 1 ≤ degY1P3 c * T_c c := Nat.mul_pos hcb_pos hTc_pos
      calc S_c.card * (d * d)
          ≤ (e + 1) * (d * d) := Nat.mul_le_mul_right _ hSc_le
        _ = d * ((e + 1) * 1 * d) := by ring
        _ ≤ (n - Kdim + 1) * ((e + 1) * (degY1P3 c * T_c c) * d) :=
            Nat.mul_le_mul hd_le_nK (Nat.mul_le_mul_right d (Nat.mul_le_mul_left (e + 1) hbc_Tc))
        _ = (n - Kdim + 1) * (((e + 1) * degY1P3 c * T_c c) * d) := by ring
        _ ≤ (n - Kdim + 1) * ((R_c c + (e + 1) * degY1P3 c * T_c c) * d +
          2 * n * R_c c * T_c c) := by
            refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.le_add_right _ _))
            exact Nat.mul_le_mul_right d (Nat.le_add_left _ _)
    · -- Case B: `s_c := Z_c.card ≤ Kdim - 1`, exact double-count over `E_c := D \ Z_c`.
      let E_c := D \ Z_c
      set s_c := Z_c.card
      have hEc_add : E_c.card + s_c = D.card := by
        have hdisj : Disjoint E_c Z_c := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx1).2 hx2
        have hun : E_c ∪ Z_c = D := by
          ext x; simp only [E_c, Z_c, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hleft_c : ∀ p ∈ S_c, T - s_c ≤
          (E_c.filter (fun x₁ => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)).card := by
        intro p hp
        have hp_reg := (Finset.mem_filter.mp hp).1
        let A_set := agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2
        have hsplit : A_set = (A_set ∩ Z_c) ∪ (E_c.filter (fun x₁ => p.2.eval x₁ =
          u₀ x₁ + p.1 * u₁ x₁)) := by
          ext x; simp only [A_set, E_c, agreeSet, Finset.mem_union, Finset.mem_inter,
            Finset.mem_filter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (A_set ∩ Z_c) (E_c.filter (fun x₁ => p.2.eval x₁ =
          u₀ x₁ + p.1 * u₁ x₁)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).2
        have hcard_eq : A_set.card = (A_set ∩ Z_c).card +
            (E_c.filter (fun x₁ => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)).card := by
          conv_lhs => rw [hsplit]; exact Finset.card_union_of_disjoint hdisj
        have hinter : (A_set ∩ Z_c).card ≤ s_c := Finset.card_le_card Finset.inter_subset_right
        have hA_ge : T ≤ A_set.card := (hS p hp_reg).2.1
        omega
      have hright_x1 : ∀ x₁ ∈ E_c,
          (S_c.filter (fun p => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)).card * d ≤
            (R_c c + (e + 1) * degY1P3 c * T_c c) * d + 2 * n * R_c c * T_c c := by
        intro x₁ hx₁
        have hx₁D : x₁ ∈ D := (Finset.mem_sdiff.mp hx₁).1
        have hndvd_c : ¬ (c ∣ P_fn x₁) := fun hd =>
          (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_filter.mpr ⟨hx₁D, hd⟩)
        let R_x1 : Poly2 K := Polynomial.resultant c (P_fn x₁) (degY1P3 c) BP
        have hR_ne : R_x1 ≠ 0 :=
          resultant_ne_zero_of_irreducible_not_dvd hc_irr hcb_pos hndvd_c (hP_deg x₁ hx₁D).2.2
        have hR_shave := sylvester_shaveR1_sub c (P_fn x₁) le_rfl le_rfl le_rfl (hP_deg x₁ hx₁D).1
          (hP_deg x₁ hx₁D).2.1 (hP_deg x₁ hx₁D).2.2 hcb_le_tot hBP_le_TP
        have hR_z : degZ2 R_x1 ≤ R_c c := hR_shave.1
        have hR_y : degY0_2 R_x1 ≤ T_c c := by simpa [hTc_eq c] using hR_shave.2
        let S_hit := S_c.filter (fun p => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)
        have hS_hit_van : ∀ p ∈ S_hit, eval2 p.1 (p.2.eval x₀) R_x1 = 0 := by
          intro p hp
          have hp_c := (Finset.mem_filter.mp hp).1
          have hp_reg := (Finset.mem_filter.mp hp_c).1
          have hpx₁ := (Finset.mem_filter.mp hp).2
          have hc0 : (c.map (eval2Hom p.1 (p.2.eval x₀))).eval (p.2.derivative.eval x₀) = 0 :=
            (Finset.mem_filter.mp hp_c).2
          have hP0 : ((P_fn x₁).map (eval2Hom p.1 (p.2.eval x₀))).eval (p.2.derivative.eval x₀) =
            0 :=
            (hP_iff p hp_reg x₁ hx₁D).mpr hpx₁
          exact resultant_map_eq_zero_of_common_root (eval2Hom p.1 (p.2.eval x₀)) c (P_fn x₁)
            le_rfl (hP_deg x₁ hx₁D).2.2 (Or.inl (Nat.ne_of_gt hcb_pos)) hc0 hP0
        obtain ⟨u_r, hs, hu_r, hhs_irr, hR_fac⟩ := ufd_exists_irred_factors_poly2 R_x1 hR_ne
        have hhs_ne : ∀ H ∈ hs, H ≠ 0 := fun H hH => (hhs_irr H hH).ne_zero
        let hs_vert := hs.filter (fun H => decide (H.natDegree = 0))
        let hs_horiz := hs.filter (fun H => decide (0 < H.natDegree))
        have hsum_z_r : (hs.map degZ2).sum ≤ R_c c := by
          have h := degZ2_list_prod_le u_r hu_r.ne_zero hs hhs_ne
          rw [← hR_fac] at h; exact le_trans h hR_z
        have hsum_d_r : (hs_horiz.map Polynomial.natDegree).sum ≤ T_c c := by
          have h1 := list_filter_map_sum_le (fun H : Poly2 K => decide (0 < H.natDegree))
            Polynomial.natDegree hs
          have h2 := natDegree_list_prod_le u_r hu_r.ne_zero hs hhs_ne
          rw [← hR_fac] at h2; exact le_trans h1 (le_trans h2 hR_y)
        let S_v := hs_vert.toFinset.biUnion (fun H =>
          S_hit.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0))
        have hhoriz_r : ∀ H ∈ hs_horiz,
            ∃ (SA SB : Finset (K × K[X])),
              S_hit.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0) ⊆ SA ∪ SB ∧
              SA.card ≤ (e + 1) * degY1P3 c * H.natDegree ∧
              SB.card * d ≤ n * (degZ2 H * T_c c + H.natDegree * R_c c) := by
          intro H hH
          have hH_irr := hhs_irr H (List.mem_filter.mp hH).1
          have hHd_pos : 0 < H.natDegree := of_decide_eq_true (List.mem_filter.mp hH).2
          have hH_ndvd_c : ¬ (Polynomial.C H ∣ c) := by
            intro hd
            have hprim := isPrimitive_of_irreducible_natDegree_pos hc_irr hcb_pos
            have huH : IsUnit H := (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) H hd
            have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit huH
            omega
          let S_H := S_hit.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0)
          obtain ⟨SA, SB, hsub, hSA, hSB⟩ := card_badShifts_on_horiz_curve_via_lemma6 D u₀ u₁ x₀
            (by omega) hKT hTD hnoCA H hH_irr hHd_pos c hH_ndvd_c le_rfl le_rfl le_rfl
            hcb_le_tot P_fn hBP_le_TP hP_deg S_H
            (hinj.mono (fun p hp =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1))
            (fun p hp => by
              have hp_hit := (Finset.mem_filter.mp hp).1
              have hp_c := (Finset.mem_filter.mp hp_hit).1
              have hp_reg := (Finset.mem_filter.mp hp_c).1
              exact ⟨(hS p hp_reg).1, (hS p hp_reg).2.1, (Finset.mem_filter.mp hp).2,
                (Finset.mem_filter.mp hp_c).2, hc_der_ne p hp_c, hP_iff p hp_reg⟩)
          refine ⟨SA, SB, hsub, ?_, ?_⟩
          · have h1 : (D.card - T + 1) * degY1P3 c ≤ (e + 1) * degY1P3 c :=
              Nat.mul_le_mul_right _ (by omega)
            exact le_trans hSA (le_trans h1 (Nat.le_mul_of_pos_right _ hHd_pos))
          · rw [hTc_eq c] at hSB
            exact le_trans hSB (Nat.mul_le_mul_right _ hDn)
        choose SA_fn h_exB using hhoriz_r
        choose SB_fn h_spec using h_exB
        let S_A := hs_horiz.toFinset.biUnion (fun H => if h : H ∈ hs_horiz then SA_fn H h else ∅)
        let S_B := hs_horiz.toFinset.biUnion (fun H => if h : H ∈ hs_horiz then SB_fn H h else ∅)
        have hcov : S_hit ⊆ S_v ∪ S_A ∪ S_B := by
          intro p hp
          have hprod0 : eval2Hom p.1 (p.2.eval x₀) hs.prod = 0 := by
            have hmul0 : eval2Hom p.1 (p.2.eval x₀) u_r * eval2Hom p.1 (p.2.eval x₀) hs.prod =
              0 := by
              rw [← map_mul, ← hR_fac]; exact hS_hit_van p hp
            exact (mul_eq_zero.mp hmul0).resolve_left
              (hu_r.map (eval2Hom p.1 (p.2.eval x₀))).ne_zero
          rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hprod0
          obtain ⟨H, hH_mem, hH_ev0⟩ := hprod0
          by_cases hd0 : H.natDegree = 0
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            exact Finset.mem_biUnion.mpr ⟨H, List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨hH_mem, decide_eq_true hd0⟩), Finset.mem_filter.mpr ⟨hp,
                hH_ev0⟩⟩
          · have hH_horiz : H ∈ hs_horiz :=
              List.mem_filter.mpr ⟨hH_mem, decide_eq_true (Nat.pos_of_ne_zero hd0)⟩
            rcases Finset.mem_union.mp ((h_spec H hH_horiz).1 (Finset.mem_filter.mpr ⟨hp, hH_ev0⟩))
              with h1 | h2
            · refine Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨H, List.mem_toFinset.mpr hH_horiz, ?_⟩))
              simpa [hH_horiz] using h1
            · refine Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨H, List.mem_toFinset.mpr hH_horiz, ?_⟩)
              simpa [hH_horiz] using h2
        have hSv_le : S_v.card ≤ R_c c := by
          calc S_v.card
              ≤ ∑ H ∈ hs_vert.toFinset, (S_hit.filter (fun p => eval2 p.1 (p.2.eval x₀) H =
                0)).card :=
                Finset.card_biUnion_le
            _ ≤ (hs_vert.map fun H => (S_hit.filter (fun p => eval2 p.1 (p.2.eval x₀) H =
              0)).card).sum :=
                finset_toFinset_sum_le_list_sum hs_vert _
            _ ≤ (hs_vert.map degZ2).sum := by
                have hle : ∀ l' : List (Poly2 K), (∀ H ∈ l', H ∈ hs_vert) →
                    (l'.map fun H => (S_hit.filter (fun p => eval2 p.1 (p.2.eval x₀) H =
                      0)).card).sum ≤
                    (l'.map degZ2).sum := by
                  intro l' hl'; induction l' with
                  | nil => simp
                  | cons H t iht =>
                    have hHm := hl' H (List.mem_cons_self ..)
                    have hHne := hhs_ne H (List.mem_filter.mp hHm).1
                    have hHd0 : H.natDegree = 0 := of_decide_eq_true (List.mem_filter.mp hHm).2
                    have hc' := card_vanish_Poly2_vert_le H hHne hHd0
                      (S_hit.filter (fun p => eval2 p.1 (p.2.eval x₀) H = 0))
                      (hinj.mono (fun p hp =>
                        (Finset.mem_filter.mp
                          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1))
                      x₀ (fun p hp => (Finset.mem_filter.mp hp).2)
                    have ht := iht (fun g hg => hl' g (List.mem_cons_of_mem H hg))
                    simp only [List.map_cons, List.sum_cons]; omega
                exact hle hs_vert (fun _ h => h)
            _ ≤ R_c c := le_trans (list_filter_map_sum_le _ degZ2 hs) hsum_z_r
        have hSA_le : S_A.card ≤ (e + 1) * degY1P3 c * T_c c := by
          have h1 : S_A.card ≤ (hs_horiz.map fun H =>
              if h : H ∈ hs_horiz then (SA_fn H h).card else 0).sum := by
            refine le_trans Finset.card_biUnion_le ?_
            have hcongr : ∑ H ∈ hs_horiz.toFinset,
              (if h : H ∈ hs_horiz then SA_fn H h else ∅).card =
                ∑ H ∈ hs_horiz.toFinset, (if h : H ∈ hs_horiz then (SA_fn H h).card else 0) := by
              refine Finset.sum_congr rfl fun H _ => ?_; split_ifs <;> simp
            rw [hcongr]; exact finset_toFinset_sum_le_list_sum hs_horiz _
          calc S_A.card
              ≤ (hs_horiz.map fun H => if h : H ∈ hs_horiz then (SA_fn H h).card else 0).sum := h1
            _ ≤ (hs_horiz.map fun H => ((e + 1) * degY1P3 c) * H.natDegree).sum := by
                have hle : ∀ l' : List (Poly2 K), (∀ H ∈ l', H ∈ hs_horiz) →
                    (l'.map fun H => if h : H ∈ hs_horiz then (SA_fn H h).card else 0).sum ≤
                    (l'.map fun H => ((e + 1) * degY1P3 c) * H.natDegree).sum := by
                  intro l' hl'; induction l' with
                  | nil => simp
                  | cons H t iht =>
                    have hHm := hl' H (List.mem_cons_self ..)
                    have ht := iht (fun g hg => hl' g (List.mem_cons_of_mem H hg))
                    simp only [List.map_cons, List.sum_cons, dite_eq_left hHm]
                    have hHb := (h_spec H hHm).2.1; omega
                exact hle hs_horiz (fun _ h => h)
            _ = ((e + 1) * degY1P3 c) * (hs_horiz.map Polynomial.natDegree).sum :=
                list_map_const_mul_sum hs_horiz _ _
            _ ≤ (e + 1) * degY1P3 c * T_c c := Nat.mul_le_mul_left _ hsum_d_r
        have hSB_le : S_B.card * d ≤ 2 * n * R_c c * T_c c := by
          have h1 : S_B.card ≤ (hs_horiz.map fun H =>
              if h : H ∈ hs_horiz then (SB_fn H h).card else 0).sum := by
            refine le_trans Finset.card_biUnion_le ?_
            have hcongr : ∑ H ∈ hs_horiz.toFinset,
              (if h : H ∈ hs_horiz then SB_fn H h else ∅).card =
                ∑ H ∈ hs_horiz.toFinset, (if h : H ∈ hs_horiz then (SB_fn H h).card else 0) := by
              refine Finset.sum_congr rfl fun H _ => ?_; split_ifs <;> simp
            rw [hcongr]; exact finset_toFinset_sum_le_list_sum hs_horiz _
          calc S_B.card * d
              ≤ (hs_horiz.map fun H => if h : H ∈ hs_horiz then (SB_fn H h).card else 0).sum * d :=
                Nat.mul_le_mul_right d h1
            _ = (hs_horiz.map fun H =>
                  (if h : H ∈ hs_horiz then (SB_fn H h).card else 0) * d).sum :=
                (list_map_mul_const_sum hs_horiz _ _).symm
            _ ≤ (hs_horiz.map fun H => n * (degZ2 H * T_c c + H.natDegree * R_c c)).sum := by
                have hle : ∀ l' : List (Poly2 K), (∀ H ∈ l', H ∈ hs_horiz) →
                    (l'.map fun H => (if h : H ∈ hs_horiz then (SB_fn H h).card else 0) * d).sum ≤
                    (l'.map fun H => n * (degZ2 H * T_c c + H.natDegree * R_c c)).sum := by
                  intro l' hl'; induction l' with
                  | nil => simp
                  | cons H t iht =>
                    have hHm := hl' H (List.mem_cons_self ..)
                    have ht := iht (fun g hg => hl' g (List.mem_cons_of_mem H hg))
                    simp only [List.map_cons, List.sum_cons, dite_eq_left hHm]
                    have hHb := (h_spec H hHm).2.2; omega
                exact hle hs_horiz (fun _ h => h)
            _ = n * ((hs_horiz.map degZ2).sum * T_c c +
                  (hs_horiz.map Polynomial.natDegree).sum * R_c c) := by
                rw [list_map_const_mul_sum, list_map_add_sum, list_map_mul_const_sum,
                  list_map_mul_const_sum]
            _ ≤ n * (R_c c * T_c c + T_c c * R_c c) :=
                Nat.mul_le_mul_left n (Nat.add_le_add
                  (Nat.mul_le_mul_right _ (le_trans (list_filter_map_sum_le _ degZ2 hs) hsum_z_r))
                  (Nat.mul_le_mul_right _ hsum_d_r))
            _ = 2 * n * R_c c * T_c c := by ring
        have hhit_le : S_hit.card ≤ S_v.card + S_A.card + S_B.card :=
          le_trans (Finset.card_le_card hcov)
            (le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        calc S_hit.card * d
            ≤ (S_v.card + S_A.card + S_B.card) * d := Nat.mul_le_mul_right d hhit_le
          _ = (S_v.card + S_A.card) * d + S_B.card * d := by ring
          _ ≤ (R_c c + (e + 1) * degY1P3 c * T_c c) * d + 2 * n * R_c c * T_c c :=
              Nat.add_le_add (Nat.mul_le_mul_right d (Nat.add_le_add hSv_le hSA_le)) hSB_le
      -- Double-count on `S_c × E_c` and multiply by `d` using `E_c.card * d ≤ (n - K + 1) * (T -
      -- s_c)`.
      set B_c := (R_c c + (e + 1) * degY1P3 c * T_c c) * d + 2 * n * R_c c * T_c c
      have hsum_dc :
          (∑ p ∈ S_c, (E_c.filter (fun x₁ => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)).card) =
          ∑ x₁ ∈ E_c, (S_c.filter (fun p => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      have hsum_lb : S_c.card * (T - s_c) ≤
          ∑ p ∈ S_c, (E_c.filter (fun x₁ => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)).card := by
        calc S_c.card * (T - s_c)
            = ∑ _p ∈ S_c, (T - s_c) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ p ∈ S_c, (E_c.filter (fun x₁ => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)).card :=
              Finset.sum_le_sum hleft_c
      have hsum_ub :
          (∑ x₁ ∈ E_c, (S_c.filter (fun p => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)).card) * d ≤
          E_c.card * B_c := by
        rw [Finset.sum_mul]
        calc ∑ x₁ ∈ E_c, (S_c.filter (fun p => p.2.eval x₁ = u₀ x₁ + p.1 * u₁ x₁)).card * d
            ≤ ∑ _x₁ ∈ E_c, B_c := Finset.sum_le_sum hright_x1
          _ = E_c.card * B_c := by rw [Finset.sum_const, smul_eq_mul]
      have hdc : S_c.card * (T - s_c) * d ≤ E_c.card * B_c :=
        le_trans (Nat.mul_le_mul_right d hsum_lb) (by rw [hsum_dc]; exact hsum_ub)
      have hEc_mul : E_c.card * d ≤ (n - Kdim + 1) * (T - s_c) := by
        have hEc_eq : E_c.card = D.card - s_c := by omega
        rw [hEc_eq]
        exact sdiff_mul_gap_le hKT hTD hDn (by omega)
      have hmul_cancel : (S_c.card * (d * d)) * (T - s_c) ≤ ((n - Kdim + 1) * B_c) * (T - s_c) := by
        calc (S_c.card * (d * d)) * (T - s_c)
            = (S_c.card * (T - s_c) * d) * d := by ring
          _ ≤ (E_c.card * B_c) * d := Nat.mul_le_mul_right d hdc
          _ = (E_c.card * d) * B_c := by ring
          _ ≤ ((n - Kdim + 1) * (T - s_c)) * B_c := Nat.mul_le_mul_right B_c hEc_mul
          _ = ((n - Kdim + 1) * B_c) * (T - s_c) := by ring
      exact Nat.le_of_mul_le_mul_right hmul_cancel (by omega : 0 < T - s_c)
  -- Step 4: Sum `hbound_c` across all `c ∈ cs_pos` before dividing by `d * d`.
  have hS_reg_sub : S_reg ⊆ cs_pos.toFinset.biUnion
      (fun c => S_reg.filter (fun p => eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) c =
        0)) := by
    intro p hp
    obtain ⟨c, hc_mem, hc_ev0⟩ := hcover_c p hp
    exact Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc_mem, Finset.mem_filter.mpr ⟨hp,
      hc_ev0⟩⟩
  have hcard_le : S_reg.card ≤ (cs_pos.map fun c =>
      (S_reg.filter (fun p => eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) c = 0)).card).sum :=
    le_trans (Finset.card_le_card hS_reg_sub)
      (le_trans Finset.card_biUnion_le (finset_toFinset_sum_le_list_sum cs_pos _))
  have hsum_Rc : (cs_pos.map R_c).sum ≤ R_g := by
    dsimp only [R_c, R_g]
    rw [list_map_add_sum, list_map_mul_const_sum, list_map_mul_const_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_right BP hsum_z_c) (Nat.mul_le_mul_right dPz hsum_y1_c)
  have hsum_Tc : (cs_pos.map T_c).sum ≤ S_g := by
    dsimp only [T_c, S_g]
    rw [list_map_add_sum, list_map_mul_const_sum, list_map_mul_const_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_right BP hsum_tot_c)
      (Nat.mul_le_mul_right (TP - BP) hsum_y1_c)
  calc S_reg.card * (d * d)
      ≤ (cs_pos.map fun c =>
          (S_reg.filter (fun p => eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) c =
            0)).card).sum *
          (d * d) := Nat.mul_le_mul_right _ hcard_le
    _ = (cs_pos.map fun c =>
          (S_reg.filter (fun p => eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) c = 0)).card *
            (d * d)).sum := (list_map_mul_const_sum cs_pos _ _).symm
    _ ≤ (cs_pos.map fun c =>
          (n - Kdim + 1) * ((R_c c + (e + 1) * degY1P3 c * T_c c) * d +
            2 * n * R_c c * T_c c)).sum := by
        have hle : ∀ l' : List (Poly3 K), (∀ c ∈ l', c ∈ cs_pos) →
            (l'.map fun c =>
              (S_reg.filter (fun p => eval3 p.1 (p.2.eval x₀) (p.2.derivative.eval x₀) c =
                0)).card *
                (d * d)).sum ≤
            (l'.map fun c =>
              (n - Kdim + 1) * ((R_c c + (e + 1) * degY1P3 c * T_c c) * d +
                2 * n * R_c c * T_c c)).sum := by
          intro l' hl'; induction l' with
          | nil => simp
          | cons c t iht =>
            have hcm := hl' c (List.mem_cons_self ..)
            have ht := iht (fun g hg => hl' g (List.mem_cons_of_mem c hg))
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hbound_c c hcm) ht
        exact hle cs_pos (fun _ h => h)
    _ = (n - Kdim + 1) *
          (((cs_pos.map R_c).sum + (e + 1) * (cs_pos.map fun c => degY1P3 c * T_c c).sum) * d +
            (2 * n) * (cs_pos.map fun c => R_c c * T_c c).sum) := by
        rw [list_map_const_mul_sum]
        congr 1
        rw [list_map_add_sum, list_map_mul_const_sum, list_map_add_sum]
        have h1 : (cs_pos.map fun c => (e + 1) * degY1P3 c * T_c c).sum =
            (e + 1) * (cs_pos.map fun c => degY1P3 c * T_c c).sum := by
          rw [← list_map_const_mul_sum]
          exact congrArg List.sum (List.map_congr_left fun c _ => by ring)
        have h2 : (cs_pos.map fun c => 2 * n * R_c c * T_c c).sum =
            (2 * n) * (cs_pos.map fun c => R_c c * T_c c).sum := by
          rw [← list_map_const_mul_sum]
          exact congrArg List.sum (List.map_congr_left fun c _ => by ring)
        rw [h1, h2]
    _ ≤ (n - Kdim + 1) * ((R_g + (e + 1) * (degY1P4 G * S_g)) * d + (2 * n) * (R_g * S_g)) := by
        refine Nat.mul_le_mul_left _
          (Nat.add_le_add (Nat.mul_le_mul_right d (Nat.add_le_add hsum_Rc ?_)) ?_)
        · exact Nat.mul_le_mul_left _ (le_trans (list_sum_mul_le_mul_sum cs_pos degY1P3 T_c)
            (Nat.mul_le_mul hsum_y1_c hsum_Tc))
        · exact Nat.mul_le_mul_left _ (le_trans (list_sum_mul_le_mul_sum cs_pos R_c T_c)
            (Nat.mul_le_mul hsum_Rc hsum_Tc))
    _ = (n - Kdim + 1) * ((R_g + (e + 1) * degY1P4 G * S_g) * d + 2 * n * R_g * S_g) := by ring

/-- **Unified `Poly4 K` Affine-Line Pair Bound (`card_badShifts_Poly4_star_le`):**
Combines order-0 factors, single-step singular `resultantY1Deriv`, and the unified regular
branch count (without leading-coefficient peeling) for any nonzero `Q : Poly4 K` with
`degZ4 Q ≤ A`,
`degTot4 Q ≤ L₀`, `degY1P4 Q ≤ B₁`, `2 ≤ Kdim ≤ T ≤ D.card ≤ n`, `1 ≤ B₁`,
`(2 * B₁ - 1) * L₀ < Kdim`, `CharGt K Kdim`, and `¬ HasPairCA D Kdim T u₀ u₁`. -/
theorem card_badShifts_Poly4_star_le
    (D : Finset K) (u₀ u₁ : K → K) {n Kdim T A L₀ B₁ : ℕ}
    (hchar : CharGt K Kdim) (hK : 2 ≤ Kdim) (hKT : Kdim ≤ T)
    (hTD : T ≤ D.card) (hDn : D.card ≤ n)
    (hB1_pos : 1 ≤ B₁) (hchar_r0 : (2 * B₁ - 1) * L₀ < Kdim)
    (hnoCA : ¬ HasPairCA D Kdim T u₀ u₁)
    (Q : Poly4 K) (hQ : Q ≠ 0)
    (hQz : degZ4 Q ≤ A) (hQtot : degTot4 Q ≤ L₀) (hQy1 : degY1P4 Q ≤ B₁)
    (S : Finset (K × K[X])) (hinj : Set.InjOn Prod.fst (S : Set (K × K[X])))
    (hS : ∀ p ∈ S, p.2.natDegree < Kdim ∧
      T ≤ (agreeSet D (fun x => u₀ x + p.1 * u₁ x) p.2).card ∧
      evalJet4 p.1 p.2 Q = 0) :
    let dPz := ckDS1 Kdim * A + 1
    let TP := ckTP1 Kdim L₀
    let BP := ckBP1 Kdim L₀ B₁
    let rz := A * BP + B₁ * dPz
    let ry := L₀ * BP + B₁ * TP - B₁ * BP
    let d := T - Kdim + 1
    let e := n - T
    let mult := 2 * B₁ - 1
    S.card ≤
      r0Bound n Kdim T A L₀ + r0Bound n Kdim T (mult * A) (mult * L₀) +
      cdiv ((n - Kdim + 1) * ((rz + (e + 1) * B₁ * ry) * d + 2 * n * rz * ry)) (d * d) := by
  classical
  dsimp only
  set dPz := ckDS1 Kdim * A + 1
  set TP := ckTP1 Kdim L₀
  set BP := ckBP1 Kdim L₀ B₁
  set rz := A * BP + B₁ * dPz
  set ry := L₀ * BP + B₁ * TP - B₁ * BP
  set d := T - Kdim + 1
  set e := n - T
  set mult := 2 * B₁ - 1
  have hBP_le_TP : BP ≤ TP := Nat.min_le_left _ _
  have hry_eq : L₀ * BP + B₁ * (TP - BP) = ry := by
    have h1 : B₁ * BP ≤ B₁ * TP := Nat.mul_le_mul_left _ hBP_le_TP
    have h2 : B₁ * (TP - BP) = B₁ * TP - B₁ * BP := Nat.mul_sub_left_distrib _ _ _
    dsimp only [ry]; omega
  -- Factor `Q = u_Q * fs.prod` into irreducibles in `Poly4 K`.
  obtain ⟨u_Q, fs, hu_Q, hfs_irr, hQ_fac⟩ := ufd_exists_irred_factors_poly4 Q hQ
  have hfs_ne : ∀ g ∈ fs, (g : Poly4 K) ≠ 0 := fun g hg => (hfs_irr g hg).ne_zero
  have hsum_z_all : (fs.map degZ4).sum ≤ A := by
    have h := degZ4_list_prod_le u_Q hu_Q.ne_zero fs hfs_ne
    rw [← hQ_fac] at h; exact le_trans h hQz
  have hsum_tot_all : (fs.map degTot4).sum ≤ L₀ := by
    have h := degTot4_list_prod_le u_Q hu_Q.ne_zero fs hfs_ne
    rw [← hQ_fac] at h; exact le_trans h hQtot
  have hsum_y1_all : (fs.map degY1P4).sum ≤ B₁ := by
    have h := degY1_4_list_prod_le u_Q hu_Q.ne_zero fs hfs_ne
    rw [← hQ_fac] at h; exact le_trans h hQy1
  let fs_zero := fs.filter (fun g => decide (degY1P4 g = 0))
  let fs_pos := fs.filter (fun g => decide (0 < degY1P4 g))
  have hsum_z_zero : (fs_zero.map degZ4).sum ≤ A :=
    le_trans (list_filter_map_sum_le _ degZ4 fs) hsum_z_all
  have hsum_tot_zero : (fs_zero.map degTot4).sum ≤ L₀ :=
    le_trans (list_filter_map_sum_le _ degTot4 fs) hsum_tot_all
  have hsum_z_pos : (fs_pos.map degZ4).sum ≤ A :=
    le_trans (list_filter_map_sum_le _ degZ4 fs) hsum_z_all
  have hsum_tot_pos : (fs_pos.map degTot4).sum ≤ L₀ :=
    le_trans (list_filter_map_sum_le _ degTot4 fs) hsum_tot_all
  have hsum_y1_pos : (fs_pos.map degY1P4).sum ≤ B₁ :=
    le_trans (list_filter_map_sum_le _ degY1P4 fs) hsum_y1_all
  have hcover_all : ∀ p ∈ S, ∃ g ∈ fs, evalJet4 p.1 p.2 g = 0 := by
    intro p hp
    have hprod0 : evalJet4Hom p.1 p.2 fs.prod = 0 := by
      have hmul0 : evalJet4Hom p.1 p.2 u_Q * evalJet4Hom p.1 p.2 fs.prod = 0 := by
        rw [← map_mul, ← hQ_fac]; exact (hS p hp).2.2
      exact (mul_eq_zero.mp hmul0).resolve_left (hu_Q.map (evalJet4Hom p.1 p.2)).ne_zero
    rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hprod0
    obtain ⟨g, hg, hgv⟩ := hprod0
    exact ⟨g, hg, hgv⟩
  -- Bucket 1: `S_ord0` (vanishes on `Q_ord0 : Poly3R0 K`).
  let Q_ord0 : Poly3R0 K := (fs_zero.map fun g => g.coeff 0).prod
  have hQ_ord0_facs_ne : ∀ r ∈ fs_zero.map (fun g => g.coeff 0), r ≠ 0 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨g, hg, rfl⟩
    have hg0 : degY1P4 g = 0 := of_decide_eq_true (List.mem_filter.mp hg).2
    have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
    intro h0; exact hfs_ne g (List.mem_filter.mp hg).1 (by rw [hgC, h0, map_zero])
  have hQ_ord0_ne : Q_ord0 ≠ 0 := List.prod_ne_zero (fun h0 => hQ_ord0_facs_ne 0 h0 rfl)
  have hQ_ord0_z : degZR0 Q_ord0 ≤ A := by
    rw [degZ_r0_list_prod_eq _ hQ_ord0_facs_ne, List.map_map]
    refine le_trans ?_ hsum_z_zero
    have hle : ∀ l : List (Poly4 K), (l.map (degZR0 ∘ fun g => g.coeff 0)).sum ≤
      (l.map degZ4).sum := by
      intro l; induction l with
      | nil => simp
      | cons g t iht =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        have hg : degZR0 (g.coeff 0) ≤ degZ4 g :=
          degZ_r0_le_iff.mpr fun i₀ ix => degZ4_le_iff.mp le_rfl 0 i₀ ix
        omega
    exact hle fs_zero
  have hQ_ord0_l : Q_ord0.natDegree ≤ L₀ := by
    rw [natDegree_list_prod_eq _ hQ_ord0_facs_ne, List.map_map]
    refine le_trans ?_ hsum_tot_zero
    have hle : ∀ l : List (Poly4 K),
        (l.map (Polynomial.natDegree ∘ fun g => g.coeff 0)).sum ≤ (l.map degTot4).sum := by
      intro l; induction l with
      | nil => simp
      | cons g t iht =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        have hg : (g.coeff 0).natDegree ≤ degTot4 g := by
          by_cases h0 : g.coeff 0 = 0
          · simp [h0]
          · have h := degTot4_le_iff.mp (le_refl (degTot4 g)) 0 (g.coeff 0).natDegree
              (Polynomial.leadingCoeff_ne_zero.mpr h0)
            omega
        omega
    exact hle fs_zero
  let S_ord0 := S.filter (fun p => evalJet3R0 p.1 p.2 Q_ord0 = 0)
  have hS_ord0_card : S_ord0.card ≤ r0Bound n Kdim T A L₀ := by
    have hD_ord0 := card_badShifts_Poly3_r0_le D u₀ u₁ hK hKT hTD hnoCA
      (hchar.mono (by have : L₀ ≤ mult * L₀ := Nat.le_mul_of_pos_left L₀ (by omega); omega))
      Q_ord0 hQ_ord0_ne hQ_ord0_z hQ_ord0_l S_ord0 (hinj.mono (Finset.filter_subset _ _))
      (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).1,
        (hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
    exact le_trans hD_ord0 (r0_bound_mono hDn le_rfl le_rfl)
  -- Bucket 2: `S_sing` (vanishes on `Q_sing := ∏_{g ∈ fs_pos} resultantY1Deriv g (degY1P4 g)`).
  let Q_sing : Poly3R0 K := (fs_pos.map fun g => resultantY1Deriv g (degY1P4 g)).prod
  have hQ_sing_facs_ne : ∀ r ∈ fs_pos.map (fun g => resultantY1Deriv g (degY1P4 g)), r ≠ 0 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨g, hg, rfl⟩
    have hg_irr := hfs_irr g (List.mem_filter.mp hg).1
    have hgb_pos : 0 < degY1P4 g := of_decide_eq_true (List.mem_filter.mp hg).2
    have hgb_le : degY1P4 g ≤ B₁ :=
      le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg,
        rfl⟩)) hsum_y1_pos
    have hgtot_le : degTot4 g ≤ L₀ :=
      le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg,
        rfl⟩)) hsum_tot_pos
    have hL0_pos : 1 ≤ L₀ := le_trans (le_trans hgb_pos (degY1_4_le_degTot4 g)) hgtot_le
    have hgb_lt_K : degY1P4 g < Kdim := by
      have h1 : B₁ ≤ mult * L₀ := by
        have h2 : B₁ * 1 ≤ mult * L₀ := Nat.mul_le_mul (by omega) hL0_pos
        omega
      omega
    exact resultantY1Deriv_ne_zero hg_irr hgb_pos (hchar.mono (by omega))
  have hQ_sing_ne : Q_sing ≠ 0 := List.prod_ne_zero (fun h0 => hQ_sing_facs_ne 0 h0 rfl)
  have hQ_sing_z : degZR0 Q_sing ≤ mult * A := by
    rw [degZ_r0_list_prod_eq _ hQ_sing_facs_ne, List.map_map]
    have hle : ∀ l : List (Poly4 K), (∀ g ∈ l, g ∈ fs_pos) →
        (l.map (degZR0 ∘ fun g => resultantY1Deriv g (degY1P4 g))).sum ≤
        (l.map fun g => mult * degZ4 g).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons g t iht =>
        have hg := hl g (List.mem_cons_self ..)
        have ht := iht (fun x hx => hl x (List.mem_cons_of_mem g hx))
        have hgb_pos : 1 ≤ degY1P4 g := of_decide_eq_true (List.mem_filter.mp hg).2
        have hgb_le : degY1P4 g ≤ B₁ :=
          le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg,
            rfl⟩)) hsum_y1_pos
        have hres := (resultant_Y1_deriv_deg_bounds g le_rfl le_rfl le_rfl hgb_pos
          (degY1_4_le_degTot4 g)).1
        have hmul : (2 * degY1P4 g - 1) * degZ4 g ≤ mult * degZ4 g :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]; omega
    exact le_trans (hle fs_pos (fun _ h => h))
      (by rw [list_map_const_mul_sum]; exact Nat.mul_le_mul_left mult hsum_z_pos)
  have hQ_sing_l : Q_sing.natDegree ≤ mult * L₀ := by
    rw [natDegree_list_prod_eq _ hQ_sing_facs_ne, List.map_map]
    have hle : ∀ l : List (Poly4 K), (∀ g ∈ l, g ∈ fs_pos) →
        (l.map (Polynomial.natDegree ∘ fun g => resultantY1Deriv g (degY1P4 g))).sum ≤
        (l.map fun g => mult * degTot4 g).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons g t iht =>
        have hg := hl g (List.mem_cons_self ..)
        have ht := iht (fun x hx => hl x (List.mem_cons_of_mem g hx))
        have hgb_pos : 1 ≤ degY1P4 g := of_decide_eq_true (List.mem_filter.mp hg).2
        have hgb_le : degY1P4 g ≤ B₁ :=
          le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg,
            rfl⟩)) hsum_y1_pos
        have hres := (resultant_Y1_deriv_deg_bounds g le_rfl le_rfl le_rfl hgb_pos
          (degY1_4_le_degTot4 g)).2
        have hmul : (2 * degY1P4 g - 1) * degTot4 g ≤ mult * degTot4 g :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]; omega
    exact le_trans (hle fs_pos (fun _ h => h))
      (by rw [list_map_const_mul_sum]; exact Nat.mul_le_mul_left mult hsum_tot_pos)
  let S_sing := S.filter (fun p => evalJet3R0 p.1 p.2 Q_sing = 0)
  have hS_sing_card : S_sing.card ≤ r0Bound n Kdim T (mult * A) (mult * L₀) := by
    have hD_sing := card_badShifts_Poly3_r0_le D u₀ u₁ hK hKT hTD hnoCA (hchar.mono (by omega))
      Q_sing hQ_sing_ne hQ_sing_z hQ_sing_l S_sing (hinj.mono (Finset.filter_subset _ _))
      (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).1,
        (hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
    exact le_trans hD_sing (r0_bound_mono hDn le_rfl le_rfl)
  -- Bucket 3: Unified regular set `S_reg_all` across all `g ∈ fs_pos`.
  let R_g : Poly4 K → ℕ := fun g => degZ4 g * BP + degY1P4 g * dPz
  let S_g : Poly4 K → ℕ := fun g => degTot4 g * BP + degY1P4 g * (TP - BP)
  let S_reg_g : Poly4 K → Finset (K × K[X]) := fun g =>
    S.filter (fun p => evalJet4 p.1 p.2 g = 0 ∧ evalJet4 p.1 p.2 g.derivative ≠ 0)
  let S_reg_all := fs_pos.toFinset.biUnion S_reg_g
  have hS_cov : S ⊆ S_ord0 ∪ S_sing ∪ S_reg_all := by
    intro p hp
    obtain ⟨g, hg_mem, hgv⟩ := hcover_all p hp
    by_cases hgy0 : degY1P4 g = 0
    · have hg_z : g ∈ fs_zero := List.mem_filter.mpr ⟨hg_mem, decide_eq_true hgy0⟩
      have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgy0
      have hQ0_ev : evalJet3R0 p.1 p.2 Q_ord0 = 0 := by
        change evalJet3R0Hom p.1 p.2 (fs_zero.map fun g => g.coeff 0).prod = 0
        rw [map_list_prod]
        apply List.prod_eq_zero
        rw [List.mem_map]
        refine ⟨g.coeff 0, List.mem_map.mpr ⟨g, hg_z, rfl⟩, ?_⟩
        change evalJet3R0 p.1 p.2 (g.coeff 0) = 0
        rw [← evalJet4_C_eq_evalJet3_r0, ← hgC]; exact hgv
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hQ0_ev⟩))
    · have hg_pos : g ∈ fs_pos :=
        List.mem_filter.mpr ⟨hg_mem, decide_eq_true (Nat.pos_of_ne_zero hgy0)⟩
      by_cases hder : evalJet4 p.1 p.2 g.derivative = 0
      · have hQs_ev : evalJet3R0 p.1 p.2 Q_sing = 0 := by
          change evalJet3R0Hom p.1 p.2 (fs_pos.map fun g => resultantY1Deriv g (degY1P4 g)).prod =
            0
          rw [map_list_prod]
          apply List.prod_eq_zero
          rw [List.mem_map]
          refine ⟨resultantY1Deriv g (degY1P4 g), List.mem_map.mpr ⟨g, hg_pos, rfl⟩, ?_⟩
          exact resultantY1Deriv_evalJet3_eq_zero
            g p.1 p.2 (Nat.pos_of_ne_zero hgy0) le_rfl hgv hder
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,
          hQs_ev⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨g, List.mem_toFinset.mpr hg_pos, Finset.mem_filter.mpr ⟨hp, hgv, hder⟩⟩)
  have hsum_Rg : (fs_pos.map R_g).sum ≤ rz := by
    dsimp only [R_g, rz]
    rw [list_map_add_sum, list_map_mul_const_sum, list_map_mul_const_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_right BP hsum_z_pos) (Nat.mul_le_mul_right dPz hsum_y1_pos)
  have hsum_Sg : (fs_pos.map S_g).sum ≤ ry := by
    rw [← hry_eq]
    dsimp only [S_g]
    rw [list_map_add_sum, list_map_mul_const_sum, list_map_mul_const_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_right BP hsum_tot_pos)
      (Nat.mul_le_mul_right (TP - BP) hsum_y1_pos)
  have hS_reg_card : S_reg_all.card ≤
      cdiv ((n - Kdim + 1) * ((rz + (e + 1) * B₁ * ry) * d + 2 * n * rz * ry)) (d * d) := by
    apply le_cdiv_of_mul_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have h1 : S_reg_all.card ≤ (fs_pos.map fun g => (S_reg_g g).card).sum :=
      le_trans Finset.card_biUnion_le (finset_toFinset_sum_le_list_sum fs_pos _)
    calc S_reg_all.card * (d * d)
        ≤ (fs_pos.map fun g => (S_reg_g g).card).sum * (d * d) := Nat.mul_le_mul_right _ h1
      _ = (fs_pos.map fun g => (S_reg_g g).card * (d * d)).sum :=
          (list_map_mul_const_sum fs_pos _ _).symm
      _ ≤ (fs_pos.map fun g =>
            (n - Kdim + 1) * ((R_g g + (e + 1) * degY1P4 g * S_g g) * d +
              2 * n * R_g g * S_g g)).sum := by
          have hle : ∀ l : List (Poly4 K), (∀ g ∈ l, g ∈ fs_pos) →
              (l.map fun g => (S_reg_g g).card * (d * d)).sum ≤
              (l.map fun g =>
                (n - Kdim + 1) * ((R_g g + (e + 1) * degY1P4 g * S_g g) * d +
                  2 * n * R_g g * S_g g)).sum := by
            intro l hl; induction l with
            | nil => simp
            | cons g t iht =>
              have hg := hl g (List.mem_cons_self ..)
              have ht := iht (fun x hx => hl x (List.mem_cons_of_mem g hx))
              have hg_ne := hfs_ne g (List.mem_filter.mp hg).1
              have hg_z : degZ4 g ≤ A :=
                le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg,
                  rfl⟩)) hsum_z_pos
              have hg_tot : degTot4 g ≤ L₀ :=
                le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg,
                  rfl⟩)) hsum_tot_pos
              have hgb_pos : 1 ≤ degY1P4 g := of_decide_eq_true (List.mem_filter.mp hg).2
              have hgb_le : degY1P4 g ≤ B₁ :=
                le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨g, hg,
                  rfl⟩)) hsum_y1_pos
              have hgb := card_badShifts_irred_r1_reg_star
                D u₀ u₁ hchar hK hKT hTD hDn hnoCA g hg_ne
                hg_z hg_tot hgb_pos hgb_le (S_reg_g g) (hinj.mono (Finset.filter_subset _ _))
                (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).1,
                  (hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2.1,
                  (Finset.mem_filter.mp hp).2.2⟩)
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add hgb ht
          exact hle fs_pos (fun _ h => h)
      _ = (n - Kdim + 1) *
            (((fs_pos.map R_g).sum + (e + 1) * (fs_pos.map fun g => degY1P4 g * S_g g).sum) * d +
              (2 * n) * (fs_pos.map fun g => R_g g * S_g g).sum) := by
          rw [list_map_const_mul_sum]
          congr 1
          rw [list_map_add_sum, list_map_mul_const_sum, list_map_add_sum]
          have h1 : (fs_pos.map fun g => (e + 1) * degY1P4 g * S_g g).sum =
              (e + 1) * (fs_pos.map fun g => degY1P4 g * S_g g).sum := by
            rw [← list_map_const_mul_sum]
            exact congrArg List.sum (List.map_congr_left fun g _ => by ring)
          have h2 : (fs_pos.map fun g => 2 * n * R_g g * S_g g).sum =
              (2 * n) * (fs_pos.map fun g => R_g g * S_g g).sum := by
            rw [← list_map_const_mul_sum]
            exact congrArg List.sum (List.map_congr_left fun g _ => by ring)
          rw [h1, h2]
      _ ≤ (n - Kdim + 1) * ((rz + (e + 1) * (B₁ * ry)) * d + (2 * n) * (rz * ry)) := by
          refine Nat.mul_le_mul_left _
            (Nat.add_le_add (Nat.mul_le_mul_right d (Nat.add_le_add hsum_Rg ?_)) ?_)
          · exact Nat.mul_le_mul_left _ (le_trans (list_sum_mul_le_mul_sum fs_pos degY1P4 S_g)
              (Nat.mul_le_mul hsum_y1_pos hsum_Sg))
          · exact Nat.mul_le_mul_left _ (le_trans (list_sum_mul_le_mul_sum fs_pos R_g S_g)
              (Nat.mul_le_mul hsum_Rg hsum_Sg))
      _ = (n - Kdim + 1) * ((rz + (e + 1) * B₁ * ry) * d + 2 * n * rz * ry) := by ring
  have hS_le : S.card ≤ S_ord0.card + S_sing.card + S_reg_all.card :=
    le_trans (Finset.card_le_card hS_cov)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

end Order1Core

/-! ## Section 6: Theorem 4.7 (Unified Order-1 Affine-Line Pair Bound `verRPStar`) -/

section MainTheorem2

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Theorem 4.7 (Arbitrary-Field Finset Form `verRPStar`):**
Over ANY field `F` with `CharGt F K`, for ANY evaluation domain `D : Finset F` with
`2 ≤ K ≤ T ≤ D.card ≤ n`, `1 ≤ m`, `1 ≤ B₁`, `(2 * B₁ - 1) * gu1L0 K T m B₁ < K`, and
`n * gu1LocalRank K T m B₁ < gu1Dim K T m B₁`:
if `¬ HasPairCA D K T u₀ u₁`, then every finite set `Z : Finset F` of affine shifts
for which `u₀ + z * u₁` admits a degree `< K` codeword with agreement `≥ T` on `D`
satisfies `Z.card ≤ verRPStar n K T m B₁`. -/
theorem badAffineShifts_finset_card_le_verR_star
    (D : Finset F) (n K T m B₁ : ℕ)
    (hchar : CharGt F K) (hK : 2 ≤ K) (hKT : K ≤ T)
    (hTD : T ≤ D.card) (hDn : D.card ≤ n)
    (hm : 1 ≤ m) (hB1_pos : 1 ≤ B₁)
    (hchar_r0 : (2 * B₁ - 1) * gu1L0 K T m B₁ < K)
    (hsurplus : n * gu1LocalRank K T m B₁ < gu1Dim K T m B₁)
    (u₀ u₁ : F → F) (hnoCA : ¬ HasPairCA D K T u₀ u₁)
    (Z : Finset F)
    (hZ : ∀ z ∈ Z, ∃ f : F[X], f.natDegree < K ∧
      T ≤ (agreeSet D (fun x => u₀ x + z * u₁ x) f).card) :
    Z.card ≤ verRPStar n K T m B₁ := by
  classical
  have hmT : 1 ≤ m * T := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hm (by omega))
  obtain ⟨Q, hQne, hQz, hQtot, hQy1, _, hQvan⟩ :=
    exists_gu1_param_poly_star D n K T m B₁ hDn hK hmT hsurplus u₀ u₁
  -- Lift to `E := AlgebraicClosure F`.
  let E := AlgebraicClosure F
  let ι : F →+* E := algebraMap F E
  have hι : Function.Injective ι := RingHom.injective ι
  have hcharE : CharGt E K := hchar.algebraicClosure
  let Q_E : Poly4 E := mapPoly4 ι Q
  have hQ_E_ne : Q_E ≠ 0 := fun h0 => hQne (mapPoly4_injective hι (by rw [map_zero]; exact h0))
  obtain ⟨hQEz, hQEtot, hQEy1⟩ := mapPoly4_deg_bounds ι Q
  let D_E : Finset E := D.image ι
  have hD_E_card : D_E.card = D.card := Finset.card_image_of_injective D hι
  let u₀_E : E → E := fun y => if h : ∃ x ∈ D, ι x = y then ι (u₀ (Classical.choose h)) else 0
  let u₁_E : E → E := fun y => if h : ∃ x ∈ D, ι x = y then ι (u₁ (Classical.choose h)) else 0
  have hu₀_apply : ∀ x ∈ D, u₀_E (ι x) = ι (u₀ x) := by
    intro x hx
    have hex : ∃ x' ∈ D, ι x' = ι x := ⟨x, hx, rfl⟩
    simp only [u₀_E, dite_eq_left hex]
    rw [hι (Classical.choose_spec hex).2]
  have hu₁_apply : ∀ x ∈ D, u₁_E (ι x) = ι (u₁ x) := by
    intro x hx
    have hex : ∃ x' ∈ D, ι x' = ι x := ⟨x, hx, rfl⟩
    simp only [u₁_E, dite_eq_left hex]
    rw [hι (Classical.choose_spec hex).2]
  have hnoCA_E : ¬ HasPairCA D_E K T u₀_E u₁_E :=
    not_hasPairCA_lift ι D u₀ u₁ u₀_E u₁_E hu₀_apply hu₁_apply (by omega) hKT hnoCA
  choose wit hwit using hZ
  let S_E : Finset (E × E[X]) :=
    Z.attach.image (fun z => (ι z.1, (wit z.1 z.2).map ι))
  have hinj_attach : Function.Injective (fun z : {z // z ∈ Z} => (ι z.1, (wit z.1 z.2).map ι)) := by
    intro a b heq
    exact Subtype.ext (hι (congrArg Prod.fst heq))
  have hS_E_card : S_E.card = Z.card := by
    rw [Finset.card_image_of_injective _ hinj_attach, Finset.card_attach]
  have hinj_fst : Set.InjOn Prod.fst (S_E : Set (E × E[X])) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_image.mp hp₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨b, _, rfl⟩
    have hab : a = b := Subtype.ext (hι heq)
    subst hab; rfl
  have hS_E : ∀ p ∈ S_E, p.2.natDegree < K ∧
      T ≤ (agreeSet D_E (fun x => u₀_E x + p.1 * u₁_E x) p.2).card ∧
      evalJet4 p.1 p.2 Q_E = 0 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨z, hz⟩, _, rfl⟩
    have hwf := hwit z hz
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hι]; exact hwf.1
    · have hsub : (agreeSet D (fun x => u₀ x + z * u₁ x) (wit z hz)).image ι ⊆
          agreeSet D_E (fun x => u₀_E x + ι z * u₁_E x) ((wit z hz).map ι) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
        have hfx : (wit z hz).eval x = u₀ x + z * u₁ x := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxD, rfl⟩, ?_⟩
        dsimp only
        rw [Polynomial.eval_map, Polynomial.eval₂_hom, hfx, map_add, map_mul,
          hu₀_apply x hxD, hu₁_apply x hxD]
      have hcard_img : ((agreeSet D (fun x => u₀ x + z * u₁ x) (wit z hz)).image ι).card =
          (agreeSet D (fun x => u₀ x + z * u₁ x) (wit z hz)).card :=
        Finset.card_image_of_injective _ hι
      exact le_trans hwf.2 (hcard_img ▸ Finset.card_le_card hsub)
    · have hvan := hQvan z (wit z hz) hwf.1 hwf.2
      rw [← map_evalJet4_eq ι z (wit z hz) Q, hvan, Polynomial.map_zero]
  have hbound := card_badShifts_Poly4_star_le D_E u₀_E u₁_E hcharE hK hKT
    (hD_E_card ▸ hTD) (hD_E_card ▸ hDn) hB1_pos hchar_r0 hnoCA_E Q_E hQ_E_ne
    (le_trans hQEz hQz) (le_trans hQEtot hQtot) (le_trans hQEy1 hQy1) S_E hinj_fst hS_E
  rw [hS_E_card] at hbound
  unfold verRPStar verRRzStar verRRy
  exact hbound

/-- **Theorem 4.7 (Uniform Punctured Finite-Field Form
`badAffineShifts_card_le_verR_star`):**
For ANY domain `D : Finset F` with `T ≤ D.card ≤ n` and `¬ HasPairCA D K T u₀ u₁`,
`(badAffineShifts D K T u₀ u₁).card ≤ verRPStar n K T m B₁`. -/
theorem badAffineShifts_card_le_verR_star [Fintype F]
    (D : Finset F) (n K T m B₁ : ℕ)
    (hchar : CharGt F K) (hK : 2 ≤ K) (hKT : K ≤ T)
    (hTD : T ≤ D.card) (hDn : D.card ≤ n)
    (hm : 1 ≤ m) (hB1_pos : 1 ≤ B₁)
    (hchar_r0 : (2 * B₁ - 1) * gu1L0 K T m B₁ < K)
    (hsurplus : n * gu1LocalRank K T m B₁ < gu1Dim K T m B₁)
    (u₀ u₁ : F → F) (hnoCA : ¬ HasPairCA D K T u₀ u₁) :
    (badAffineShifts D K T u₀ u₁).card ≤ verRPStar n K T m B₁ := by
  classical
  refine badAffineShifts_finset_card_le_verR_star D n K T m B₁ hchar hK hKT hTD hDn hm hB1_pos
    hchar_r0 hsurplus u₀ u₁ hnoCA (badAffineShifts D K T u₀ u₁) fun z hz => ?_
  unfold badAffineShifts at hz
  exact (Finset.mem_filter.mp hz).2

end MainTheorem2

end Papers.grand_capacity_rs
