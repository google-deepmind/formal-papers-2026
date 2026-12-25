module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "How Many Measurement Settings Can Quantum Nonlocality Require?",
Hexagon 2612.03323v1 (2026), https://hexagonmath.org/2612.03323v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/bell-setting-bound/tree/ab18fec137d1681a56a7152df98a306f79330061
-/

public import Papers.bell_setting_bound.RationalCHSH

/-!
# Proof of Theorem 1: Sharpness of the Bell Locality Setting Bound for Quantum Correlations

Combines:
- `FacetCore` (diagonal quantum centroid `pCirc`, Theorem 7 `exists_signed_decomp`,
  and `evalBell_nonneg_of_isLocalOn`),
- `FacetTwo` / `FacetMulti` (self-contained facet families for `X = 2` and `X ≥ 3`),
- `RationalCHSH` (universal rational `(3, 4, 5)` two-qubit violation `evalBell F pQ = -1 / 5`),
- `Basic.isQuantum_convexComb` (direct-sum quantum realization in dimension `d_A = d_B = A ^ X +
2`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators

private lemma sum_satVert_eq {X A K B : ℕ}
    [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (S : Finset (Fin K))
    {M : Type} [AddCommMonoid M]
    (φ : (Fin X → Fin A) → (S → Fin B) → M)
    (hφ0 : ∀ α g, (¬ ∀ y : S, g y ∈ minSet (B := B) F y.val α) → φ α g = 0) :
    (∑ α : Fin X → Fin A, ∑ g : S → Fin B, φ α g) =
      ∑ u : SatVert (B := B) F S, φ u.val.1 u.val.2 := by
  rw [← Fintype.sum_prod_type']
  let P : (Fin X → Fin A) × (S → Fin B) → Prop :=
    fun p => ∀ y : S, p.2 y ∈ minSet (B := B) F y.val p.1
  have hfilt :
      (∑ p ∈ Finset.univ.filter P, φ p.1 p.2) =
        ∑ p : (Fin X → Fin A) × (S → Fin B), φ p.1 p.2 :=
    Finset.sum_subset (Finset.filter_subset P Finset.univ) fun p _ hp =>
      hφ0 p.1 p.2 fun hP => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hP⟩)
  rw [← hfilt]
  symm
  refine Finset.sum_nbij (fun u : SatVert (B := B) F S => u.val) ?_ ?_ ?_ ?_
  · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.val, u.property⟩
  · intro u₁ _ u₂ _ h; exact Subtype.ext h
  · intro p hp
    exact ⟨⟨p, (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2⟩,
      Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro _ _; rfl

/-- General inward-mixture assembly: given any `FacetFamily X A K` (with `K ≥ 2`) and any
quantum behavior `pQ` strictly violating `evalBell F pQ < 0`, constructs a single mixing
weight `λ ∈ (0, 1]` such that `p_λ = (1 - λ) p° + λ pQ` is quantum, nonlocal on `Finset.univ`,
and local on `Finset.univ.erase y₀` for every `y₀ : Fin K`. -/
theorem exists_sharp_quantum_of_facet {X A K B : ℕ}
    [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (hK : 2 ≤ K) (hB : 2 ≤ B)
    (F : FacetFamily X A K)
    {pQ : Behavior X A K B} (hpQ : IsQuantum pQ) (hviol : evalBell F pQ < 0) :
    ∃ p : Behavior X A K B,
      IsQuantum p ∧
      ¬ IsLocalOn Finset.univ p ∧
      ∀ y₀ : Fin K, IsLocalOn (Finset.univ.erase y₀) p := by
  -- Every deleted setting subset `S = Finset.univ.erase y₀` is nonempty since `K ≥ 2`
  have hS_nonempty : ∀ y₀ : Fin K, (Finset.univ.erase y₀).Nonempty := by
    intro y₀
    have hcard : (Finset.univ.erase y₀).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ, Fintype.card_fin]
    exact Finset.card_pos.mp (by omega)
  let pickYStar : ∀ y₀ : Fin K, Finset.univ.erase y₀ :=
    fun y₀ => ⟨(hS_nonempty y₀).choose, (hS_nonempty y₀).choose_spec⟩
  -- For each `y₀`, obtain a signed affine decomposition `γ_{y₀}` of `pQ` on `S = univ.erase y₀`
  have hdecomp : ∀ y₀ : Fin K,
      ∃ γ : SatVert (B := B) F (Finset.univ.erase y₀) → ℝ,
        (∑ u : SatVert (B := B) F (Finset.univ.erase y₀), γ u = 1) ∧
        (∑ u : SatVert (B := B) F (Finset.univ.erase y₀),
          γ u • coordMap (Finset.univ.erase y₀) (pickYStar y₀)
            (detBehaviorOn (Finset.univ.erase y₀) u.val.1 u.val.2) =
          coordMap (Finset.univ.erase y₀) (pickYStar y₀) pQ) :=
    fun y₀ => exists_signed_decomp F hB y₀ (pickYStar y₀) pQ
  choose γ hγ_sum hγ_coord using hdecomp
  -- Closed-form local visibility margin `λ_{y₀} = (1 + C_{y₀})⁻¹ ∈ (0, 1]`
  let C : Fin K → ℝ := fun y₀ =>
    ∑ u : SatVert (B := B) F (Finset.univ.erase y₀),
      |γ y₀ u| / muS (B := B) F (Finset.univ.erase y₀) u.val.1 u.val.2
  have hC_nonneg : ∀ y₀ : Fin K, 0 ≤ C y₀ := fun y₀ =>
    Finset.sum_nonneg fun u _ =>
      div_nonneg (abs_nonneg _) (le_of_lt (muS_pos_of_sat F (Finset.univ.erase y₀) u))
  let lamOf : Fin K → ℝ := fun y₀ => (1 + C y₀)⁻¹
  have hlamOf_pos : ∀ y₀ : Fin K, 0 < lamOf y₀ := fun y₀ =>
    inv_pos.mpr (by linarith [hC_nonneg y₀])
  have hlamOf_le_one : ∀ y₀ : Fin K, lamOf y₀ ≤ 1 := fun y₀ => by
    have hge1 : (1 : ℝ) ≤ 1 + C y₀ := by linarith [hC_nonneg y₀]
    exact inv_le_one_of_one_le₀ hge1
  -- Uniform mixing parameter `λ = min_{y₀} λ_{y₀} ∈ (0, 1]`
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨0, Finset.mem_univ 0⟩
  let lam : ℝ := Finset.univ.inf' huniv_ne lamOf
  have hlam_le : ∀ y₀ : Fin K, lam ≤ lamOf y₀ := fun y₀ =>
    Finset.inf'_le lamOf (Finset.mem_univ y₀)
  have hlam_pos : 0 < lam := by
    rw [Finset.lt_inf'_iff]
    intro y₀ _; exact hlamOf_pos y₀
  have hlam_le_one : lam ≤ 1 := le_trans (hlam_le 0) (hlamOf_le_one 0)
  -- Define the inward convex mixture `p_λ = (1 - λ) p° + λ pQ`
  let pLam : Behavior X A K B :=
    fun a b x y => (1 - lam) * pCirc (B := B) F a b x y + lam * pQ a b x y
  have hpLam_q : IsQuantum pLam :=
    isQuantum_convexComb (isQuantum_pCirc F hB) hpQ (le_of_lt hlam_pos) hlam_le_one
  refine ⟨pLam, hpLam_q, ?_, ?_⟩
  · -- 1. Nonlocality on `Finset.univ`
    intro hloc
    have hnonneg : 0 ≤ evalBell F pLam := evalBell_nonneg_of_isLocalOn F hloc
    have hval : evalBell F pLam = lam * evalBell F pQ := by
      have hc := evalBell_convexComb F (pCirc (B := B) F) pQ lam
      rw [evalBell_pCirc_eq_zero F hB, mul_zero, zero_add] at hc
      exact hc
    have hneg : evalBell F pLam < 0 := by
      rw [hval]
      exact mul_neg_of_pos_of_neg hlam_pos hviol
    linarith
  · -- 2. Locality on every deleted setting `S = Finset.univ.erase y₀`
    intro y₀
    set S : Finset (Fin K) := Finset.univ.erase y₀
    have hγ_sum_S : (∑ u : SatVert (B := B) F S, γ y₀ u) = 1 := hγ_sum y₀
    have hγ_coord_S :
        (∑ u : SatVert (B := B) F S,
          γ y₀ u • coordMap S (pickYStar y₀) (detBehaviorOn S u.val.1 u.val.2)) =
        coordMap S (pickYStar y₀) pQ := hγ_coord y₀
    -- Explicit nonnegative weights `w_S(α, g)` supported on `SatVert F S`
    let w : (Fin X → Fin A) → (S → Fin B) → ℝ := fun α g =>
      if hsat : ∀ y : S, g y ∈ minSet (B := B) F y.val α then
        (1 - lam) * muS (B := B) F S α g + lam * γ y₀ ⟨(α, g), hsat⟩
      else 0
    have hw_nonneg : ∀ α g, 0 ≤ w α g := by
      intro α g
      dsimp only [w]
      split_ifs with hsat
      · let u : SatVert (B := B) F S := ⟨(α, g), hsat⟩
        have hmu_pos : 0 < muS (B := B) F S α g := muS_pos_of_sat F S u
        have hterm_le : |γ y₀ u| / muS (B := B) F S α g ≤ C y₀ := by
          change |γ y₀ u| / muS (B := B) F S u.val.1 u.val.2 ≤
            ∑ u' : SatVert (B := B) F S, |γ y₀ u'| / muS (B := B) F S u'.val.1 u'.val.2
          exact Finset.single_le_sum
            (f := fun u' : SatVert (B := B) F S => |γ y₀ u'| / muS (B := B) F S u'.val.1 u'.val.2)
            (fun u' _ => div_nonneg (abs_nonneg (γ y₀ u')) (le_of_lt (muS_pos_of_sat F S u')))
            (Finset.mem_univ u)
        have hlamC : lam * C y₀ ≤ 1 - lam := by
          have h1 : lam ≤ (1 + C y₀)⁻¹ := hlam_le y₀
          have hpos : 0 < 1 + C y₀ := by linarith [hC_nonneg y₀]
          have hmul : lam * (1 + C y₀) ≤ 1 := by
            calc
              lam * (1 + C y₀) ≤ (1 + C y₀)⁻¹ * (1 + C y₀) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
          linarith
        have habs_le : lam * |γ y₀ u| ≤ (1 - lam) * muS (B := B) F S α g := by
          have h1 : |γ y₀ u| ≤ C y₀ * muS (B := B) F S α g :=
            (div_le_iff₀ hmu_pos).mp hterm_le
          calc
            lam * |γ y₀ u| ≤ lam * (C y₀ * muS (B := B) F S α g) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_pos)
            _ = (lam * C y₀) * muS (B := B) F S α g := by ring
            _ ≤ (1 - lam) * muS (B := B) F S α g :=
              mul_le_mul_of_nonneg_right hlamC (le_of_lt hmu_pos)
        have hneg_le : -γ y₀ u ≤ |γ y₀ u| := neg_le_abs (γ y₀ u)
        have hmul_neg : lam * (-γ y₀ u) ≤ lam * |γ y₀ u| :=
          mul_le_mul_of_nonneg_left hneg_le (le_of_lt hlam_pos)
        change 0 ≤ (1 - lam) * muS (B := B) F S α g + lam * γ y₀ u
        linarith
      · exact le_rfl
    have hmu_sum_sat :
        (∑ u : SatVert (B := B) F S, muS (B := B) F S u.val.1 u.val.2) = 1 :=
      (sum_satVert_eq F S (muS (B := B) F S)
        (fun α g h => muS_eq_zero_of_not_sat F S h)).symm.trans (sum_muS_eq_one F hB S)
    have hw_sum : ∑ α : Fin X → Fin A, ∑ g : S → Fin B, w α g = 1 := by
      rw [sum_satVert_eq F S w (fun α g h => by dsimp only [w]; exact dite_eq_right h)]
      have hterm : ∀ u : SatVert (B := B) F S,
          w u.val.1 u.val.2 = (1 - lam) * muS (B := B) F S u.val.1 u.val.2 + lam * γ y₀ u := by
        intro u; dsimp only [w]; rw [dite_eq_left u.property]; rfl
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmu_sum_sat, hγ_sum_S]
      ring
    -- Define the local behavior `q_S` induced by `w`
    let qS : Behavior X A K B :=
      fun a b x y =>
        ∑ α : Fin X → Fin A, ∑ g : S → Fin B, w α g * detBehaviorOn S α g a b x y
    have hqS_local : IsLocalOn S qS := by
      refine ⟨w, hw_nonneg, hw_sum, fun a b x y => ?_⟩
      simp [qS, detBehaviorOn, y.property]
    -- Show `coordMap S (pickYStar y₀) qS = coordMap S (pickYStar y₀) pLam`
    have hqS_coord :
        coordMap S (pickYStar y₀) qS = coordMap S (pickYStar y₀) pLam := by
      have hqS_eq_sum : qS =
          ∑ α : Fin X → Fin A, ∑ g : S → Fin B, w α g • detBehaviorOn S α g := by
        ext a b x y
        simp [qS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hpCirc_eq_on_S :
          coordMap S (pickYStar y₀) (pCirc (B := B) F) =
          ∑ u : SatVert (B := B) F S,
            muS (B := B) F S u.val.1 u.val.2 •
              coordMap S (pickYStar y₀) (detBehaviorOn S u.val.1 u.val.2) := by
        let qCirc : Behavior X A K B :=
          ∑ α : Fin X → Fin A, ∑ g : S → Fin B,
            muS (B := B) F S α g • detBehaviorOn S α g
        have hagree : coordMap S (pickYStar y₀) (pCirc (B := B) F) =
            coordMap S (pickYStar y₀) qCirc := by
          have hpt : ∀ a b x (y : S), pCirc (B := B) F a b x y.val = qCirc a b x y.val := by
            intro a b x y
            rw [pCirc_eq_sum_muS F hB S a b x y]
            simp [qCirc, detBehaviorOn, y.property, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Prod.ext (funext fun ⟨x, a⟩ => ?_)
            (Prod.ext (funext fun ⟨y, b⟩ => ?_) (funext fun ⟨x, y, a, b⟩ => ?_))
          · simp only [coordMap, LinearMap.coe_mk, AddHom.coe_mk]
            exact Finset.sum_congr rfl fun b _ => hpt a.val b x (pickYStar y₀)
          · simp only [coordMap, LinearMap.coe_mk, AddHom.coe_mk]
            exact Finset.sum_congr rfl fun a _ => hpt a b.val 0 y
          · exact hpt a.val b.val x y
        rw [hagree, map_sum]
        simp_rw [map_sum, map_smul]
        exact sum_satVert_eq F S
          (fun α g => muS (B := B) F S α g • coordMap S (pickYStar y₀) (detBehaviorOn S α g))
          (fun α g h => by rw [muS_eq_zero_of_not_sat F S h, zero_smul])
      rw [hqS_eq_sum, map_sum]
      simp_rw [map_sum, map_smul]
      rw [sum_satVert_eq F S
            (fun α g => w α g • coordMap S (pickYStar y₀) (detBehaviorOn S α g))
            (fun α g h => by dsimp only [w]; rw [dite_eq_right h, zero_smul])]
      have hterm : ∀ u : SatVert (B := B) F S,
          w u.val.1 u.val.2 • coordMap S (pickYStar y₀) (detBehaviorOn S u.val.1 u.val.2) =
          (1 - lam) • (muS (B := B) F S u.val.1 u.val.2 •
            coordMap S (pickYStar y₀) (detBehaviorOn S u.val.1 u.val.2)) +
          lam • (γ y₀ u • coordMap S (pickYStar y₀) (detBehaviorOn S u.val.1 u.val.2)) := by
        intro u
        dsimp only [w]
        rw [dite_eq_left u.property, add_smul, mul_smul, mul_smul]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
        ← hpCirc_eq_on_S, hγ_coord_S]
      have hpLam_lin : pLam = (1 - lam) • pCirc (B := B) F + lam • pQ := by
        ext a b x y; simp [pLam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hpLam_lin, map_add, map_smul, map_smul]
    -- Apply Coordinate Injectivity (Lemma 4) to conclude `pLam = qS` entrywise on `S`
    have hns_qS : IsNormalizedNS S qS := isNormalizedNS_of_isLocalOn hqS_local
    have hns_pLam : IsNormalizedNS S pLam := isNormalizedNS_of_isQuantum hpLam_q
    have hentry := coordMap_inj_on_ns (pickYStar y₀) hns_qS hns_pLam hqS_coord
    refine ⟨w, hw_nonneg, hw_sum, fun a b x y => ?_⟩
    rw [← hentry a b x y]
    simp [qS, detBehaviorOn, y.property]

/-- **Main Theorem (Theorem 1):** For every integers `X, A, B ≥ 2` with
`K = A ^ X - X * (A - 1)`,
there exists a finite-dimensional quantum behavior with unspecified local dimensions that is
nonlocal on all `K` Bob settings yet local on `[K] \ {y₀}` for every `y₀ ∈ [K]`. -/
theorem sharp_quantum_bell_setting_bound :
    ∀ (X A B : ℕ), 2 ≤ X → 2 ≤ A → 2 ≤ B →
      ∃ p : Behavior X A (settingBound X A) B,
        IsQuantum p ∧
        ¬ IsLocalOn Finset.univ p ∧
        ∀ y₀ : Fin (settingBound X A), IsLocalOn (Finset.univ.erase y₀) p := by
  intro X A B hX hA hB
  have hK : 2 ≤ settingBound X A := settingBound_ge_two hX hA
  have : NeZero X := ⟨by omega⟩
  have : NeZero A := ⟨by omega⟩
  have : NeZero B := ⟨by omega⟩
  have : NeZero (settingBound X A) := ⟨by omega⟩
  by_cases hX2 : X = 2
  · subst hX2
    exact exists_sharp_quantum_of_facet hK hB (facetFamilyTwo A hA)
      (isQuantum_pQTwo A B hA hB) (by rw [evalBell_pQTwo A B hA hB]; norm_num)
  · have hX3 : 3 ≤ X := by omega
    exact exists_sharp_quantum_of_facet hK hB (facetFamilyMulti X A hX3 hA)
      (isQuantum_pQMulti X A B hX3 hA hB) (by rw [evalBell_pQMulti X A B hX3 hA hB]; norm_num)

end SharpBell

end

end Papers.bell_setting_bound
