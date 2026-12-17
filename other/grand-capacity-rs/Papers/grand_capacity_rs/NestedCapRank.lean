module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.NestedCapLocal

import Mathlib.Tactic

/-!
# Lemma 3.1: Scalar and Parametric `GU_1` Interpolation and Bilateral Degree Cap `A_*`

Proves scalar and parametric `GU_1` interpolation existence under `N > n * C`, together with
the uniform bilateral triangular `z`-degree cap `A_* = gu1ParamAStar`
(`exists_gu1_param_poly_star`) across all punctured domains `|S| <= n`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 5: Lemma 3.1 (Scalar and Parametric `GU_1` Interpolation Existence) -/

noncomputable section Lemma1

variable {F : Type*} [Field F] [DecidableEq F]

/-- Linear space of degree-bounded `Poly4 F` polynomials parameterized by a finite set of
4-tuples `(i₁, i₀, ix, iz)`! -/
private noncomputable def buildPoly4 (S : Finset (ℕ × ℕ × ℕ × ℕ)) (c : S → F) : Poly4 F :=
  ∑ t ∈ S.attach,
    C (C (C (monomial t.1.2.2.2 (c t)) * X ^ t.1.2.2.1) * X ^ t.1.2.1) * X ^ t.1.1

omit [DecidableEq F] in
private lemma coeff_monomial4 (c : F) (a b d e i₁ i₀ ix iz : ℕ) :
    ((((C (C (C (monomial e c) * X ^ d) * X ^ b) * X ^ a : Poly4 F).coeff i₁).coeff
      i₀).coeff ix).coeff iz =
      if i₁ = a ∧ i₀ = b ∧ ix = d ∧ iz = e then c else 0 := by
  by_cases h1 : i₁ = a
  · subst h1
    rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    by_cases h0 : i₀ = b
    · subst h0
      rw [coeff_C_mul_X_pow, ite_eq_left rfl]
      by_cases hx : ix = d
      · subst hx
        rw [coeff_C_mul_X_pow, ite_eq_left rfl, coeff_monomial]
        by_cases hz : iz = e
        · subst hz; simp
        · simp [hz]
      · rw [coeff_C_mul_X_pow, ite_eq_right hx, coeff_zero, ite_eq_right (fun h => hx h.2.2.1)]
    · rw [coeff_C_mul_X_pow, ite_eq_right h0, coeff_zero, coeff_zero,
      ite_eq_right (fun h => h0 h.2.1)]
  · rw [coeff_C_mul_X_pow, ite_eq_right h1, coeff_zero, coeff_zero, coeff_zero,
        ite_eq_right (fun h => h1 h.1)]

omit [DecidableEq F] in
private lemma buildPoly4_coeff (S : Finset (ℕ × ℕ × ℕ × ℕ)) (c : S → F)
    (i₁ i₀ ix iz : ℕ) :
    ((((buildPoly4 S c).coeff i₁).coeff i₀).coeff ix).coeff iz =
      if h : (i₁, i₀, ix, iz) ∈ S then c ⟨(i₁, i₀, ix, iz), h⟩ else 0 := by
  unfold buildPoly4
  simp only [finsetSum_coeff, coeff_monomial4]
  by_cases h : (i₁, i₀, ix, iz) ∈ S
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨(i₁, i₀, ix, iz), h⟩]
    · simp
    · intro t _ hne
      rw [ite_eq_right]
      rintro ⟨h1, h0, hx, hz⟩
      apply hne; apply Subtype.ext
      rcases t with ⟨⟨a, b, d, e⟩, _⟩
      dsimp at h1 h0 hx hz
      simp [h1, h0, hx, hz]
    · intro hnot; exfalso; exact hnot (Finset.mem_attach _ _)
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro t _
    rw [ite_eq_right]
    rintro ⟨h1, h0, hx, hz⟩
    apply h
    rcases t with ⟨⟨a, b, d, e⟩, ht⟩
    dsimp at h1 h0 hx hz
    simpa [h1, h0, hx, hz] using ht

omit [DecidableEq F] in
private lemma buildPoly4_ne_zero {S : Finset (ℕ × ℕ × ℕ × ℕ)} {c : S → F} (hc : c ≠ 0) :
    buildPoly4 S c ≠ 0 := by
  intro h0
  apply hc
  funext t
  have h := buildPoly4_coeff S c t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2
  rw [h0] at h
  simp only [coeff_zero, dite_eq_left t.2] at h
  exact h.symm

omit [DecidableEq F] in
private lemma buildPoly4_add (S : Finset (ℕ × ℕ × ℕ × ℕ)) (c₁ c₂ : S → F) :
    buildPoly4 S (c₁ + c₂) = buildPoly4 S c₁ + buildPoly4 S c₂ := by
  unfold buildPoly4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.add_apply, map_add, add_mul]

omit [DecidableEq F] in
private lemma buildPoly4_smul (S : Finset (ℕ × ℕ × ℕ × ℕ)) (a : F) (c : S → F) :
    buildPoly4 S (a • c) = C (C (C (C a))) * buildPoly4 S c := by
  unfold buildPoly4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hm : monomial t.1.2.2.2 (a * c t) = C a * monomial t.1.2.2.2 (c t) := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, mul_assoc]
  simp only [Pi.smul_apply, smul_eq_mul, hm, map_mul, mul_assoc]

omit [DecidableEq F] in
private lemma exists_ne_zero_mem_ker_of_finrank_lt {V W : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (Φ : V →ₗ[F] W) (hlt : Module.finrank F W < Module.finrank F V) :
    ∃ v ∈ LinearMap.ker Φ, v ≠ 0 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker Φ
  have hrng : Module.finrank F (LinearMap.range Φ) ≤ Module.finrank F W :=
    Submodule.finrank_le _
  have hker_pos : 0 < Module.finrank F (LinearMap.ker Φ) := by omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hker_ne

/-- Index set of local vanishing equations across all `x ∈ D`, `(i₁, i₀)` with `d < m - ord`,
and `z`-powers `0 .. dzCap`. -/
private def eqIndexSet (D : Finset F) (K T m B₁ dzCap : ℕ) :
    Finset (F × ℕ × ℕ × ℕ × ℕ) :=
  D.biUnion fun x =>
    (Finset.range (B₁ + 1)).biUnion fun i₁ =>
      if (K - 2) * i₁ ≤ m * T - 1 then
        (Finset.range (gu1I0Max K T m i₁ + 1)).biUnion fun i₀ =>
          (Finset.range (m - gu1Ord B₁ i₀ i₁)).biUnion fun d =>
            (Finset.range (dzCap + 1)).image fun kz => (x, i₁, i₀, d, kz)
      else ∅

omit [Field F] in
private lemma eqIndexSet_card (D : Finset F) (K T m B₁ dzCap : ℕ) :
    (eqIndexSet D K T m B₁ dzCap).card = (dzCap + 1) * D.card * gu1LocalRank K T m B₁ := by
  unfold eqIndexSet gu1LocalRank
  rw [Finset.card_biUnion]
  · have hinner : ∀ x ∈ D,
        ((Finset.range (B₁ + 1)).biUnion fun i₁ =>
          if (K - 2) * i₁ ≤ m * T - 1 then
            (Finset.range (gu1I0Max K T m i₁ + 1)).biUnion fun i₀ =>
              (Finset.range (m - gu1Ord B₁ i₀ i₁)).biUnion fun d =>
                (Finset.range (dzCap + 1)).image fun kz => (x, i₁, i₀, d, kz)
          else ∅).card =
        (dzCap + 1) * ∑ i₁ ∈ Finset.range (B₁ + 1),
          if (K - 2) * i₁ ≤ m * T - 1 then
            ∑ i₀ ∈ Finset.range (gu1I0Max K T m i₁ + 1), (m - gu1Ord B₁ i₀ i₁)
          else 0 := by
      intro x _
      rw [Finset.card_biUnion]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        split_ifs with hle
        · rw [Finset.card_biUnion]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₀ _ => ?_
            rw [Finset.card_biUnion]
            · have hci : ∀ d ∈ Finset.range (m - gu1Ord B₁ i₀ i₁),
                  ((Finset.range (dzCap + 1)).image fun kz => (x, i₁, i₀, d, kz)).card =
                    dzCap + 1 := by
                intro d _
                rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
                  Finset.card_range]
              rw [Finset.sum_congr rfl hci, Finset.sum_const, Finset.card_range, smul_eq_mul,
                mul_comm]
            · intro a _ b _ hab
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
              simp only [Finset.mem_image] at hza hzb
              rcases hza with ⟨_, _, rfl⟩; rcases hzb with ⟨_, _, h⟩
              simp only [Prod.mk.injEq] at h; exact hab h.2.2.2.1.symm
          · intro a _ b _ hab
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
            simp only [Finset.mem_biUnion, Finset.mem_image] at hza hzb
            rcases hza with ⟨_, _, _, _, rfl⟩; rcases hzb with ⟨_, _, _, _, h⟩
            simp only [Prod.mk.injEq] at h; exact hab h.2.2.1.symm
        · simp
      · intro a _ b _ hab
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
        split_ifs at hza <;> split_ifs at hzb <;> try (simp at hza hzb; done)
        simp only [Finset.mem_biUnion, Finset.mem_image] at hza hzb
        rcases hza with ⟨_, _, _, _, _, _, rfl⟩; rcases hzb with ⟨_, _, _, _, _, _, h⟩
        simp only [Prod.mk.injEq] at h; exact hab h.2.1.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    ring
  · intro a _ b _ hab
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
    simp only [Finset.mem_biUnion] at hza hzb
    rcases hza with ⟨_, _, hza⟩; rcases hzb with ⟨_, _, hzb⟩
    split_ifs at hza <;> split_ifs at hzb <;> try (simp at hza hzb; done)
    simp only [Finset.mem_biUnion, Finset.mem_image] at hza hzb
    rcases hza with ⟨_, _, _, _, _, _, rfl⟩; rcases hzb with ⟨_, _, _, _, _, _, h⟩
    simp only [Prod.mk.injEq] at h; exact hab h.1.symm

/-- General parametric interpolation lemma over any monomial box `S_box` with `z`-degree budget
`dzCap` after shifting `Y₀ ↦ u₀(x) + z u₁(x) + w₀` (where `deg_z(u₀(x) + z u₁(x)) ≤ dy`). -/
private lemma exists_interp_poly_of_card_gt
    (D : Finset F) (K T m B₁ dy dzCap : ℕ) (hK : 2 ≤ K) (hmT : 1 ≤ m * T)
    (u₀ u₁ : F → F) (hy_deg : ∀ x ∈ D, (C (u₀ x) + C (u₁ x) * X : Poly1 F).natDegree ≤ dy)
    (S_box : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS_sub : ∀ t ∈ S_box, (t.1, t.2.1, t.2.2.1) ∈ gu1Monomials K T m B₁)
    (hS_dz : ∀ t ∈ S_box, t.2.2.2 + dy * t.2.1 ≤ dzCap)
    (hcard : (dzCap + 1) * D.card * gu1LocalRank K T m B₁ < S_box.card) :
    ∃ G : Poly4 F, G ≠ 0 ∧
      (∀ i₁ i₀ ix iz, ((((G.coeff i₁).coeff i₀).coeff ix).coeff iz) ≠ 0 →
        (i₁, i₀, ix, iz) ∈ S_box) ∧
      ∀ z₀ : F, ∀ f : F[X], f.natDegree < K → T ≤ (agreeSet D (fun x => u₀ x + z₀ * u₁ x) f).card →
        evalJet4 z₀ f G = 0 := by
  let E := eqIndexSet D K T m B₁ dzCap
  let yPoly (x : F) : Poly1 F := C (u₀ x) + C (u₁ x) * X
  let Φ : (S_box → F) →ₗ[F] (E → F) :=
    { toFun := fun c e =>
        let G := buildPoly4 S_box c
        let x := e.1.1; let i₁ := e.1.2.1; let i₀ := e.1.2.2.1
        let d := e.1.2.2.2.1; let kz := e.1.2.2.2.2
        ((triBasisCoeff B₁ (shiftPoly4 x (yPoly x) G) i₁ i₀).coeff d).coeff kz
      map_add' := fun c₁ c₂ => by
        funext e
        dsimp only [Pi.add_apply]
        rw [buildPoly4_add, map_add, triBasisCoeff, triRemainder_add, coeff_add, coeff_add,
          coeff_add, coeff_add]
        rfl
      map_smul' := fun a c => by
        funext e
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [buildPoly4_smul, map_mul]
        have hC : shiftPoly4 e.1.1 (yPoly e.1.1) (C (C (C (C a)))) = C (C (C (C a))) := by
          simp [shiftPoly4]
        rw [hC, triBasisCoeff, triRemainder_smul]
        simp only [coeff_C_mul]
        rfl }
  have hlt : Module.finrank F (E → F) < Module.finrank F (S_box → F) := by
    simp only [Module.finrank_pi, Fintype.card_coe, E, eqIndexSet_card]
    exact hcard
  obtain ⟨c, hc_ker, hc_ne⟩ := exists_ne_zero_mem_ker_of_finrank_lt Φ hlt
  let G := buildPoly4 S_box c
  have hGne : G ≠ 0 := buildPoly4_ne_zero hc_ne
  have hGsupp : ∀ i₁ i₀ ix iz, ((((G.coeff i₁).coeff i₀).coeff ix).coeff iz) ≠ 0 →
      (i₁, i₀, ix, iz) ∈ S_box := by
    intro i₁ i₀ ix iz hne
    rw [buildPoly4_coeff] at hne
    by_contra hnot
    rw [dite_eq_right hnot] at hne
    exact hne rfl
  have hG_mon : ∀ i₁ i₀ ix, (((G.coeff i₁).coeff i₀).coeff ix) ≠ 0 →
      i₁ ≤ B₁ ∧ ix + (K - 1) * i₀ + (K - 2) * i₁ ≤ m * T - 1 := by
    intro i₁ i₀ ix hne
    obtain ⟨iz, hiz⟩ := support_nonempty.mpr hne
    have ht := hGsupp i₁ i₀ ix iz (mem_support_iff.mp hiz)
    exact (mem_gu1Monomials hK hmT).mp (hS_sub _ ht)
  have hG_wdeg : wdeg4 (K - 1) G ≤ m * T - 1 := by
    rw [wdeg4_le_iff]
    intro i₁ i₀ ix hne
    have h := (hG_mon i₁ i₀ ix hne).2
    have hstep : (K - 1) - 1 = K - 2 := by omega
    rw [hstep]; exact h
  have hG_dz : ∀ i₁ i₀ ix, (((G.coeff i₁).coeff i₀).coeff ix) ≠ 0 →
      (((G.coeff i₁).coeff i₀).coeff ix).natDegree + dy * i₀ ≤ dzCap := by
    intro i₁ i₀ ix hne
    have hlc : ((((G.coeff i₁).coeff i₀).coeff ix).coeff
        (((G.coeff i₁).coeff i₀).coeff ix).natDegree) ≠ 0 := leadingCoeff_ne_zero.mpr hne
    exact hS_dz _ (hGsupp _ _ _ _ hlc)
  refine ⟨G, hGne, hGsupp, ?_⟩
  intro z₀ f hf hag
  apply eq_zero_of_pow_dvd_finset (S := agreeSet D (fun x => u₀ x + z₀ * u₁ x) f) (m := m)
  · intro x hx
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hfx : f.eval x = (yPoly x).eval z₀ := by
      have h := (Finset.mem_filter.mp hx).2
      rw [h]
      simp only [yPoly, eval_add, eval_mul, eval_C, eval_X, mul_comm]
    apply dvd_evalJet4_of_triBasis_vanish hK x z₀ (yPoly x) f hfx G hG_mon
    intro i₁ hi₁ i₀ hle_i1 hi₀ d hd
    have hdz_tri :
        ((triBasisCoeff B₁ (shiftPoly4 x (yPoly x) G) i₁ i₀).coeff d).natDegree ≤ dzCap :=
      triRemainder_degZ_le B₁ dzCap (shiftPoly4 x (yPoly x) G)
        (shiftPoly4_degZ_le x (yPoly x) (hy_deg x hxD) dzCap G hG_dz) i₁ i₁ i₀ d
    rw [eval_eq_sum_range]
    apply Finset.sum_eq_zero
    intro kz hkz
    have hkz_le : kz ≤ dzCap := by
      have := Finset.mem_range.mp hkz; omega
    have hmemE : (x, i₁, i₀, d, kz) ∈ E := by
      unfold E eqIndexSet
      simp only [Finset.mem_biUnion, Finset.mem_range]
      refine ⟨x, hxD, i₁, by omega, ?_⟩
      rw [ite_eq_left hle_i1]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      exact ⟨i₀, by omega, d, hd, kz, by omega, trivial, trivial, rfl, rfl, rfl⟩
    have hzero := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨(x, i₁, i₀, d, kz), hmemE⟩
    dsimp [Φ, G] at hzero
    rw [hzero, zero_mul]
  · have hdeg := natDegree_evalJet4_le hK z₀ f (by omega) G
    have hle : (evalJet4 z₀ f G).natDegree ≤ m * T - 1 := le_trans hdeg hG_wdeg
    have hmul : m * T ≤ m * (agreeSet D (fun x => u₀ x + z₀ * u₁ x) f).card :=
      Nat.mul_le_mul_left m hag
    omega

omit [DecidableEq F] in
private lemma degree_bounds_of_supp {K T m B₁ A : ℕ} (hK : 2 ≤ K) (hmT : 1 ≤ m * T)
    {S_box : Finset (ℕ × ℕ × ℕ × ℕ)} {G : Poly4 F}
    (hS_sub : ∀ t ∈ S_box, (t.1, t.2.1, t.2.2.1) ∈ gu1Monomials K T m B₁)
    (hS_z : ∀ t ∈ S_box, t.2.2.2 ≤ A)
    (hGsupp : ∀ i₁ i₀ ix iz, ((((G.coeff i₁).coeff i₀).coeff ix).coeff iz) ≠ 0 →
      (i₁, i₀, ix, iz) ∈ S_box) :
    degZ4 G ≤ A ∧ degTot4 G ≤ gu1L0 K T m B₁ ∧ degY1P4 G ≤ B₁ ∧ wdeg4 (K - 1) G ≤ m * T - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [degZ4_le_iff]
    intro i₁ i₀ ix
    by_cases hne : (((G.coeff i₁).coeff i₀).coeff ix) = 0
    · simp [hne]
    · exact hS_z _ (hGsupp _ _ _ _ (leadingCoeff_ne_zero.mpr hne))
  · rw [degTot4_le_iff]
    intro i₁ i₀ hne
    obtain ⟨ix, hix⟩ := support_nonempty.mpr hne
    obtain ⟨iz, hiz⟩ := support_nonempty.mpr (mem_support_iff.mp hix)
    exact gu1Monomials_tot_le_L0 hK hmT (hS_sub _ (hGsupp _ _ _ _ (mem_support_iff.mp hiz)))
  · by_cases hG : G = 0
    · simp [hG, degY1P4]
    · obtain ⟨i₀, hi₀⟩ := support_nonempty.mpr (leadingCoeff_ne_zero.mpr hG)
      obtain ⟨ix, hix⟩ := support_nonempty.mpr (mem_support_iff.mp hi₀)
      obtain ⟨iz, hiz⟩ := support_nonempty.mpr (mem_support_iff.mp hix)
      exact ((mem_gu1Monomials hK hmT).mp (hS_sub _ (hGsupp _ _ _ _ (mem_support_iff.mp hiz)))).1
  · rw [wdeg4_le_iff]
    intro i₁ i₀ ix hne
    obtain ⟨iz, hiz⟩ := support_nonempty.mpr hne
    have h := ((mem_gu1Monomials hK hmT).mp (hS_sub _ (hGsupp _ _ _ _ (mem_support_iff.mp hiz)))).2
    have hstep : (K - 1) - 1 = K - 2 := by omega
    rw [hstep]; exact h

/-- **Lemma 3.1 (Scalar `GU_1` Interpolation):**
Whenever `N > n * C(m, B₁)` (`2 ≤ K`, `1 ≤ m * T`), for every `u : F → F` there exists a nonzero
`Q ∈ Poly4 F` with `degZ4 Q = 0`, `degTot4 Q ≤ L₀`, `degY1P4 Q ≤ B₁`, `wdeg4 (K - 1) Q ≤ m * T - 1`
such that every `f ∈ rsList D K T u` satisfies `evalJet4 0 f Q = 0`. -/
theorem exists_gu1_scalar_interpolant
    (D : Finset F) (K T m B₁ : ℕ) (hK : 2 ≤ K) (hmT : 1 ≤ m * T)
    (hsurplus : D.card * gu1LocalRank K T m B₁ < gu1Dim K T m B₁)
    (u : F → F) :
    ∃ Q : Poly4 F, Q ≠ 0 ∧ degZ4 Q = 0 ∧ degTot4 Q ≤ gu1L0 K T m B₁ ∧
      degY1P4 Q ≤ B₁ ∧ wdeg4 (K - 1) Q ≤ m * T - 1 ∧
      ∀ f : F[X], f.natDegree < K → T ≤ (agreeSet D u f).card → evalJet4 0 f Q = 0 := by
  let S_box : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (gu1Monomials K T m B₁).image fun t => (t.1, t.2.1, t.2.2, 0)
  have hcard : S_box.card = gu1Dim K T m B₁ := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; simp at h; simp [h])]
    exact gu1Monomials_card hK hmT
  have hS_sub : ∀ t ∈ S_box, (t.1, t.2.1, t.2.2.1) ∈ gu1Monomials K T m B₁ := by
    intro t ht; rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩; exact hs
  have hS_z : ∀ t ∈ S_box, t.2.2.2 ≤ 0 := by
    intro t ht; rcases Finset.mem_image.mp ht with ⟨s, _, rfl⟩; exact le_rfl
  obtain ⟨Q, hQne, hQsupp, hQvan⟩ :=
    exists_interp_poly_of_card_gt D K T m B₁ 0 0 hK hmT u (fun _ => 0)
      (fun x _ => by simp) S_box hS_sub (fun t ht => by simpa using hS_z t ht)
      (by simpa [hcard] using hsurplus)
  obtain ⟨hz, htot, hy1, hw⟩ := degree_bounds_of_supp hK hmT hS_sub hS_z hQsupp
  refine ⟨Q, hQne, Nat.eq_zero_of_le_zero hz, htot, hy1, hw, ?_⟩
  intro f hf hag
  have hag' : T ≤ (agreeSet D (fun x => u x + 0 * (0 : F)) f).card := by simpa using hag
  exact hQvan 0 f hf hag'

/-- Exact triangular `z`-degree threshold `gu1ATriExact` ensuring
`(gu1ATriExact + 1) * margin > S_{i₀}` as in Lemma 3.1. -/
@[expose] def gu1ATriExact (n K T m B₁ : ℕ) : ℕ :=
  let margin := gu1Dim K T m B₁ - n * gu1LocalRank K T m B₁
  max (gu1MaxI0 K T m B₁) (gu1Si0 K T m B₁ / margin)

/-- Exact parametric `z`-degree bound `A = min(A_rect, A_tri)` of Lemma 3.1. -/
@[expose] def gu1ParamAExact (n K T m B₁ : ℕ) : ℕ :=
  min (gu1ARect n K T m B₁) (gu1ATriExact n K T m B₁)

/-- **Lemma 3.1 (Parametric Affine-Line `GU_1` Interpolation):**
Whenever `N > n * C(m, B₁)` (`2 ≤ K`, `1 ≤ m * T`), for every affine line `(u₀, u₁)` there exists
a nonzero `Q ∈ Poly4 F` with `degZ4 Q ≤ gu1ParamAExact D.card K T m B₁`, `degTot4 Q ≤ L₀`,
`degY1P4 Q ≤ B₁`, `wdeg4 (K - 1) Q ≤ m * T - 1` such that for every `z₀ ∈ F` and every
`f ∈ rsList D K T (u₀ + z₀ u₁)`, `evalJet4 z₀ f Q = 0`. -/
theorem exists_gu1_param_interpolant
    (D : Finset F) (K T m B₁ : ℕ) (hK : 2 ≤ K) (hmT : 1 ≤ m * T)
    (hsurplus : D.card * gu1LocalRank K T m B₁ < gu1Dim K T m B₁)
    (u₀ u₁ : F → F) :
    ∃ Q : Poly4 F, Q ≠ 0 ∧
      degZ4 Q ≤ gu1ParamAExact D.card K T m B₁ ∧
      degTot4 Q ≤ gu1L0 K T m B₁ ∧
      degY1P4 Q ≤ B₁ ∧
      wdeg4 (K - 1) Q ≤ m * T - 1 ∧
      ∀ z₀ : F, ∀ f : F[X], f.natDegree < K →
        T ≤ (agreeSet D (fun x => u₀ x + z₀ * u₁ x) f).card → evalJet4 z₀ f Q = 0 := by
  set n := D.card
  set N := gu1Dim K T m B₁
  set rk := gu1LocalRank K T m B₁
  set margin := N - n * rk
  have hmargin_pos : 0 < margin := by omega
  have hy1_deg : ∀ x ∈ D, (C (u₀ x) + C (u₁ x) * X : Poly1 F).natDegree ≤ 1 := by
    intro x _
    exact le_trans (natDegree_add_le _ _)
      (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp)))
  by_cases hle : gu1ARect n K T m B₁ ≤ gu1ATriExact n K T m B₁
  · set A := gu1ARect n K T m B₁
    have hA_eq : gu1ParamAExact n K T m B₁ = A := min_eq_left hle
    rw [hA_eq]
    let S_box : Finset (ℕ × ℕ × ℕ × ℕ) :=
      (gu1Monomials K T m B₁).biUnion fun t =>
        (Finset.range (A + 1)).image fun iz => (t.1, t.2.1, t.2.2, iz)
    have hcard : S_box.card = (A + 1) * N := by
      rw [Finset.card_biUnion]
      · have hci : ∀ t ∈ gu1Monomials K T m B₁,
            ((Finset.range (A + 1)).image fun iz => (t.1, t.2.1, t.2.2, iz)).card = A + 1 := by
          intro t _
          rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]
        rw [Finset.sum_congr rfl hci, Finset.sum_const, smul_eq_mul,
            gu1Monomials_card hK hmT, mul_comm]
      · intro a _ b _ hab
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
        simp only [Finset.mem_image] at hza hzb
        rcases hza with ⟨_, _, rfl⟩; rcases hzb with ⟨_, _, h⟩
        rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
        simp only [Prod.mk.injEq] at h; exact hab (by simp [h])
    have hS_sub : ∀ t ∈ S_box, (t.1, t.2.1, t.2.2.1) ∈ gu1Monomials K T m B₁ := by
      intro t ht
      simp only [S_box, Finset.mem_biUnion, Finset.mem_image] at ht
      rcases ht with ⟨s, hs, _, _, rfl⟩; exact hs
    have hS_z : ∀ t ∈ S_box, t.2.2.2 ≤ A := by
      intro t ht
      simp only [S_box, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at ht
      rcases ht with ⟨_, _, iz, hiz, rfl⟩
      exact Nat.lt_succ_iff.mp hiz
    have hS_dz : ∀ t ∈ S_box, t.2.2.2 + 1 * t.2.1 ≤ A + gu1MaxI0 K T m B₁ := by
      intro t ht
      have h1 := hS_z t ht
      have h2 := gu1Monomials_i0_le_maxI0 hK hmT (hS_sub t ht)
      dsimp only at h2
      omega
    have hstrict : (A + gu1MaxI0 K T m B₁ + 1) * n * rk < S_box.card := by
      rw [hcard]
      have hdiv : gu1MaxI0 K T m B₁ * n * rk < A * margin := by
        have hA_def : A = (gu1MaxI0 K T m B₁ * n * rk) / margin + 1 := rfl
        rw [hA_def, mul_comm ((gu1MaxI0 K T m B₁ * n * rk) / margin + 1) margin]
        exact Nat.lt_mul_div_succ (gu1MaxI0 K T m B₁ * n * rk) hmargin_pos
      have hNm : N = n * rk + margin := by omega
      have hA_mul : (A + 1) * N = (A + 1) * (n * rk) + (A + 1) * margin := by
        rw [hNm, mul_add]
      have hL : (A + gu1MaxI0 K T m B₁ + 1) * n * rk =
          (A + 1) * (n * rk) + gu1MaxI0 K T m B₁ * n * rk := by ring
      rw [hA_mul, hL]
      have : A * margin < (A + 1) * margin := by nlinarith
      omega
    obtain ⟨Q, hQne, hQsupp, hQvan⟩ :=
      exists_interp_poly_of_card_gt D K T m B₁ 1 (A + gu1MaxI0 K T m B₁) hK hmT u₀ u₁ hy1_deg
        S_box hS_sub hS_dz hstrict
    obtain ⟨hz, htot, hy1, hw⟩ := degree_bounds_of_supp hK hmT hS_sub hS_z hQsupp
    exact ⟨Q, hQne, hz, htot, hy1, hw, hQvan⟩
  · set A := gu1ATriExact n K T m B₁
    have hA_eq : gu1ParamAExact n K T m B₁ = A := min_eq_right (le_of_not_ge hle)
    rw [hA_eq]
    have hA_ge_max : gu1MaxI0 K T m B₁ ≤ A := le_max_left _ _
    let S_box : Finset (ℕ × ℕ × ℕ × ℕ) :=
      (gu1Monomials K T m B₁).biUnion fun t =>
        (Finset.range (A + 1 - t.2.1)).image fun iz => (t.1, t.2.1, t.2.2, iz)
    have hcard : S_box.card + gu1Si0 K T m B₁ = (A + 1) * N := by
      rw [Finset.card_biUnion]
      · have hci : ∀ t ∈ gu1Monomials K T m B₁,
            ((Finset.range (A + 1 - t.2.1)).image fun iz => (t.1, t.2.1, t.2.2, iz)).card =
              A + 1 - t.2.1 := by
          intro t _
          rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]
        rw [Finset.sum_congr rfl hci, ← gu1Monomials_sum_i0 hK hmT, ← Finset.sum_add_distrib]
        have hsum : ∑ t ∈ gu1Monomials K T m B₁, ((A + 1 - t.2.1) + t.2.1) =
            ∑ _t ∈ gu1Monomials K T m B₁, (A + 1) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hle_t := le_trans (gu1Monomials_i0_le_maxI0 hK hmT ht) hA_ge_max
          omega
        rw [hsum, Finset.sum_const, smul_eq_mul, gu1Monomials_card hK hmT, mul_comm]
      · intro a _ b _ hab
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
        simp only [Finset.mem_image] at hza hzb
        rcases hza with ⟨_, _, rfl⟩; rcases hzb with ⟨_, _, h⟩
        rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
        simp only [Prod.mk.injEq] at h; exact hab (by simp [h])
    have hS_sub : ∀ t ∈ S_box, (t.1, t.2.1, t.2.2.1) ∈ gu1Monomials K T m B₁ := by
      intro t ht
      simp only [S_box, Finset.mem_biUnion, Finset.mem_image] at ht
      rcases ht with ⟨s, hs, _, _, rfl⟩; exact hs
    have hS_dz : ∀ t ∈ S_box, t.2.2.2 + 1 * t.2.1 ≤ A := by
      intro t ht
      simp only [S_box, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at ht
      rcases ht with ⟨s, hs, iz, hiz, rfl⟩
      have hs_le := le_trans (gu1Monomials_i0_le_maxI0 hK hmT hs) hA_ge_max
      dsimp only
      omega
    have hS_z : ∀ t ∈ S_box, t.2.2.2 ≤ A := fun t ht => by have := hS_dz t ht; omega
    have hstrict : (A + 1) * n * rk < S_box.card := by
      have hdiv : gu1Si0 K T m B₁ < (A + 1) * margin := by
        have h1 : gu1Si0 K T m B₁ / margin ≤ A := le_max_right _ _
        have h2 := Nat.lt_mul_div_succ (gu1Si0 K T m B₁) hmargin_pos
        have h3 : (gu1Si0 K T m B₁ / margin + 1) * margin ≤ (A + 1) * margin :=
          Nat.mul_le_mul_right margin (by omega)
        rw [mul_comm] at h2
        exact lt_of_lt_of_le h2 h3
      have hNm : N = n * rk + margin := by omega
      have hA_mul : (A + 1) * N = (A + 1) * n * rk + (A + 1) * margin := by
        rw [hNm, mul_add, mul_assoc]
      omega
    obtain ⟨Q, hQne, hQsupp, hQvan⟩ :=
      exists_interp_poly_of_card_gt D K T m B₁ 1 A hK hmT u₀ u₁ hy1_deg
        S_box hS_sub hS_dz hstrict
    obtain ⟨hz, htot, hy1, hw⟩ := degree_bounds_of_supp hK hmT hS_sub hS_z hQsupp
    exact ⟨Q, hQne, hz, htot, hy1, hw, hQvan⟩

/-- Monotonicity under domain puncturing `n₁ ≤ n₂`:
the surplus, `L₀`, `B₁`, and `C` are preserved or improved, while `A` is non-decreasing in `n`! -/
lemma gu1ParamAExact_mono_n {n₁ n₂ K T m B₁ : ℕ} (hn : n₁ ≤ n₂)
    (hsurp₂ : n₂ * gu1LocalRank K T m B₁ < gu1Dim K T m B₁) :
    n₁ * gu1LocalRank K T m B₁ < gu1Dim K T m B₁ ∧
    gu1ParamAExact n₁ K T m B₁ ≤ gu1ParamAExact n₂ K T m B₁ := by
  set N := gu1Dim K T m B₁
  set rk := gu1LocalRank K T m B₁
  have hsurp₁ : n₁ * rk < N := lt_of_le_of_lt (Nat.mul_le_mul_right rk hn) hsurp₂
  refine ⟨hsurp₁, ?_⟩
  have hm_le : N - n₂ * rk ≤ N - n₁ * rk := Nat.sub_le_sub_left (Nat.mul_le_mul_right rk hn) N
  have hm₂_pos : 0 < N - n₂ * rk := by omega
  have hrect : gu1ARect n₁ K T m B₁ ≤ gu1ARect n₂ K T m B₁ := by
    unfold gu1ARect
    dsimp only
    have hnum : gu1MaxI0 K T m B₁ * n₁ * rk ≤ gu1MaxI0 K T m B₁ * n₂ * rk :=
      Nat.mul_le_mul_right rk (Nat.mul_le_mul_left _ hn)
    have hq1 : (gu1MaxI0 K T m B₁ * n₁ * rk) / (N - n₁ * rk) ≤
        (gu1MaxI0 K T m B₁ * n₂ * rk) / (N - n₁ * rk) := Nat.div_le_div_right hnum
    have hq2 : (gu1MaxI0 K T m B₁ * n₂ * rk) / (N - n₁ * rk) ≤
        (gu1MaxI0 K T m B₁ * n₂ * rk) / (N - n₂ * rk) :=
      Nat.div_le_div_left hm_le hm₂_pos
    exact Nat.add_le_add_right (le_trans hq1 hq2) 1
  have htri : gu1ATriExact n₁ K T m B₁ ≤ gu1ATriExact n₂ K T m B₁ := by
    unfold gu1ATriExact
    dsimp only
    exact max_le_max le_rfl (Nat.div_le_div_left hm_le hm₂_pos)
  exact min_le_min hrect htri

end Lemma1

/-! ## Section 6: Bilateral Triangular Interpolation (`gu1ParamAStar`) -/

/-- Exact `(i₀ + i₁)`-weighted monomial moment `S_N = ∑_{(i₁, i₀, ix) ∈ V₁} (i₀ + i₁)`. -/
@[expose] def gu1SN (K T m B₁ : ℕ) : ℕ :=
  ∑ i₁ ∈ Finset.range (B₁ + 1),
    if (K - 2) * i₁ ≤ m * T - 1 then
      let i0m := (m * T - 1 - (K - 2) * i₁) / (K - 1)
      let base := m * T - (K - 2) * i₁
      (base * (i0m * (i0m + 1) / 2) - (K - 1) * (i0m * (i0m + 1) * (2 * i0m + 1) / 6)) +
        i₁ * ((i0m + 1) * base - (K - 1) * (i0m * (i0m + 1) / 2))
    else 0

/-- Exact `(i₀ + i₁)`-weighted local-equation moment
`S_C = ∑_{(i₁, i₀)} (i₀ + i₁) * (m - ord(i₀, i₁))`. -/
@[expose] def gu1SC (K T m B₁ : ℕ) : ℕ :=
  ∑ i₁ ∈ Finset.range (B₁ + 1),
    if (K - 2) * i₁ ≤ m * T - 1 then
      ∑ i₀ ∈ Finset.range (gu1I0Max K T m i₁ + 1), (i₀ + i₁) * (m - gu1Ord B₁ i₀ i₁)
    else 0

/-- Bilateral triangular parametric `z`-degree cap `A_*`. -/
@[expose] def gu1ParamAStar (n K T m B₁ : ℕ) : ℕ :=
  let margin := gu1Dim K T m B₁ - n * gu1LocalRank K T m B₁
  max (gu1L0 K T m B₁) ((gu1SN K T m B₁ - n * gu1SC K T m B₁) / margin)

lemma gu1SN_eq_sum_gu1Monomials {K T m B₁ : ℕ} (hK : 2 ≤ K) (hmT : 1 ≤ m * T) :
    ∑ t ∈ gu1Monomials K T m B₁, (t.2.1 + t.1) = gu1SN K T m B₁ := by
  have hsplit : ∑ t ∈ gu1Monomials K T m B₁, (t.2.1 + t.1) =
      (∑ t ∈ gu1Monomials K T m B₁, t.2.1) + ∑ t ∈ gu1Monomials K T m B₁, t.1 :=
    Finset.sum_add_distrib
  rw [hsplit, gu1Monomials_sum_i0 hK hmT]
  have hsi1 : ∑ t ∈ gu1Monomials K T m B₁, t.1 =
      ∑ i₁ ∈ Finset.range (B₁ + 1),
        if (K - 2) * i₁ ≤ m * T - 1 then
          let i0m := (m * T - 1 - (K - 2) * i₁) / (K - 1)
          let base := m * T - (K - 2) * i₁
          i₁ * ((i0m + 1) * base - (K - 1) * (i0m * (i0m + 1) / 2))
        else 0 := by
    unfold gu1Monomials
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i₁ _ => ?_
      split_ifs with hle
      · rw [Finset.sum_biUnion]
        · have hinner : ∀ i₀ ∈ Finset.range (gu1I0Max K T m i₁ + 1),
              ∑ t ∈ (Finset.range (m * T - (K - 1) * i₀ - (K - 2) * i₁)).image
                (fun ix => (i₁, i₀, ix)), t.1 =
                i₁ * (m * T - (K - 1) * i₀ - (K - 2) * i₁) := by
            intro i₀ _
            rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h), Finset.sum_const,
                Finset.card_range, smul_eq_mul, mul_comm]
          rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
          congr 1
          set i0m := (m * T - 1 - (K - 2) * i₁) / (K - 1)
          set base := m * T - (K - 2) * i₁
          have hi0m_eq : gu1I0Max K T m i₁ = i0m := by unfold gu1I0Max; rw [ite_eq_left hle]
          rw [hi0m_eq]
          have hterm : ∀ i₀ ∈ Finset.range (i0m + 1),
              m * T - (K - 1) * i₀ - (K - 2) * i₁ = base - (K - 1) * i₀ := by
            intro i₀ _; omega
          rw [Finset.sum_congr rfl hterm]
          have hle_i : ∀ i₀ ∈ Finset.range (i0m + 1), (K - 1) * i₀ ≤ base := by
            intro i₀ hi₀
            have hi₀' : i₀ ≤ i0m := by simpa [Finset.mem_range] using hi₀
            have hmul : (K - 1) * i0m ≤ m * T - 1 - (K - 2) * i₁ := Nat.mul_div_le _ _
            have := Nat.mul_le_mul_left (K - 1) hi₀'
            omega
          have hsum_add :
              (∑ i₀ ∈ Finset.range (i0m + 1), (base - (K - 1) * i₀)) +
              (∑ i₀ ∈ Finset.range (i0m + 1), (K - 1) * i₀) =
              ∑ i₀ ∈ Finset.range (i0m + 1), base := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i₀ hi₀ => Nat.sub_add_cancel (hle_i i₀ hi₀)
          rw [← Finset.mul_sum, sum_range_id_eq, Finset.sum_const, Finset.card_range,
              smul_eq_mul] at hsum_add
          omega
        · intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hxa hxb
          simp only [Finset.mem_image] at hxa hxb
          rcases hxa with ⟨_, _, rfl⟩; rcases hxb with ⟨_, _, h⟩
          simp only [Prod.mk.injEq] at h
          exact hab h.2.1.symm
      · simp
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      split_ifs at hxa <;> split_ifs at hxb <;> try (simp at hxa hxb; done)
      simp only [Finset.mem_biUnion, Finset.mem_image] at hxa hxb
      rcases hxa with ⟨_, _, _, _, rfl⟩; rcases hxb with ⟨_, _, _, _, h⟩
      simp only [Prod.mk.injEq] at h
      exact hab h.1.symm
  rw [hsi1]
  unfold gu1Si0 gu1SN
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  split_ifs <;> simp

noncomputable section BilateralLemma1

variable {F : Type*} [Field F] [DecidableEq F]

/-- Bilateral `z`-degree preservation of `triStepPoly`: because `k + i₁ + (i₀ - k) = i₀ + i₁`,
every slice shift preserves the per-`(j₁, j₀)` degree cap `A - (j₀ + j₁)`. -/
lemma triStepPoly_degZ_bilateral_le {R : Type*} [CommRing R] (B₁ i₁ A : ℕ)
    (H : (((R[X])[X])[X])[X])
    (hH : ∀ j₁ j₀ jt, ((((H.coeff j₁).coeff j₀).coeff jt).natDegree) ≤ A - (j₀ + j₁)) :
    ∀ j₁ j₀ jt, ((((triStepPoly B₁ i₁ H).coeff j₁).coeff j₀).coeff jt).natDegree ≤
      A - (j₀ + j₁) := by
  intro j₁ j₀ jt
  unfold triStepPoly
  rw [coeff_sub, coeff_sub, coeff_sub]
  refine le_trans (natDegree_sub_le _ _) (max_le (hH j₁ j₀ jt) ?_)
  rw [finsetSum_coeff, finsetSum_coeff, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro i₀ _
  dsimp only [Function.comp_apply]
  set s := min i₀ (B₁ - i₁)
  rw [tri_binomial_expand (A := R[X]) s, Finset.mul_sum, Finset.sum_mul,
      finsetSum_coeff, finsetSum_coeff, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro k hk
  dsimp only [Function.comp_apply]
  have hk_le : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_i0 : k ≤ i₀ := le_trans hk_le (Nat.min_le_left _ _)
  rw [tri_binomial_term_mul (A :=
    R[X]) ((H.coeff i₁).coeff i₀) i₀ i₁ s k hk_le (Nat.min_le_left _ _)]
  by_cases hj1 : j₁ = k + i₁
  · subst hj1
    rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    by_cases hj0 : j₀ = i₀ - k
    · subst hj0
      rw [coeff_C_mul_X_pow, ite_eq_left rfl]
      have hscal : ((s.choose k : R[X]) • (-Polynomial.X : (R[X])[X]) ^ k) =
          C ((s.choose k : R[X]) * (-1) ^ k) * Polynomial.X ^ k := by
        rw [Algebra.smul_def, neg_pow]
        simp only [algebraMap_eq, map_mul, map_pow, map_neg, map_one]
        ring
      rw [hscal, ← mul_assoc, mul_comm ((H.coeff i₁).coeff i₀), mul_assoc,
          coeff_C_mul, coeff_mul_X_pow']
      split_ifs with htk
      · refine le_trans natDegree_mul_le ?_
        have hc0 : ((s.choose k : R[X]) * (-1) ^ k).natDegree = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine le_trans natDegree_mul_le ?_
          have h1 : (s.choose k : R[X]).natDegree = 0 := by simp
          have h2 : ((-1 : R[X]) ^ k).natDegree = 0 := by
            apply Nat.eq_zero_of_le_zero
            exact le_trans natDegree_pow_le (by simp)
          omega
        rw [hc0, zero_add]
        have hsum_eq : i₀ - k + (k + i₁) = i₀ + i₁ := by omega
        rw [hsum_eq]
        exact hH i₁ i₀ (jt - k)
      · simp
    · rw [coeff_C_mul_X_pow, ite_eq_right hj0]; simp
  · rw [coeff_C_mul_X_pow, ite_eq_right hj1]; simp

lemma triRemainder_degZ_bilateral_le {R : Type*} [CommRing R] (B₁ A : ℕ)
    (H : (((R[X])[X])[X])[X])
    (hH : ∀ j₁ j₀ jt, ((((H.coeff j₁).coeff j₀).coeff jt).natDegree) ≤ A - (j₀ + j₁)) (k : ℕ) :
    ∀ j₁ j₀ jt, ((((triRemainder B₁ H k).coeff j₁).coeff j₀).coeff jt).natDegree ≤
      A - (j₀ + j₁) := by
  induction k with
  | zero => exact hH
  | succ k ih => exact triStepPoly_degZ_bilateral_le B₁ k A _ ih

/-- Bilateral `z`-degree bound after shifting `Y₀ ↦ w₀ + y` (`deg_z(y) ≤ 1`):
if each monomial `(i₁, i₀, ix)` has `deg_z(coeff) + i₀ + i₁ ≤ A`, then every shifted
coefficient at `(j₁, j₀, jt)` has `deg_z ≤ A - (j₀ + j₁)`. -/
lemma shiftPoly4_degZ_bilateral_le {R : Type*} [CommRing R] (x : R) (y : Poly1 R)
    (hy : y.natDegree ≤ 1) (A : ℕ) (G : Poly4 R)
    (hG : ∀ i₁ i₀ ix, (((G.coeff i₁).coeff i₀).coeff ix) ≠ 0 →
      (((G.coeff i₁).coeff i₀).coeff ix).natDegree + i₀ + i₁ ≤ A) :
    ∀ j₁ j₀ jt, ((((shiftPoly4 x y G).coeff j₁).coeff j₀).coeff jt).natDegree ≤ A - (j₀ + j₁) := by
  intro j₁ j₀ jt
  have h1 : (shiftPoly4 x y G).coeff j₁ =
      eval₂RingHom (C.comp (eval₂RingHom C (Polynomial.X + C (C x)))) (Polynomial.X + C (C y))
        (G.coeff j₁) := by
    simp [shiftPoly4, coeff_map]
  rw [h1, coe_eval₂RingHom, eval₂_eq_sum_range, finsetSum_coeff, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro i₀ _
  dsimp only [Function.comp_apply]
  by_cases h0 : (G.coeff j₁).coeff i₀ = 0
  · simp [h0]
  · rw [Polynomial.as_sum_range_C_mul_X_pow ((G.coeff j₁).coeff i₀), map_sum,
        Finset.sum_mul, finsetSum_coeff, finsetSum_coeff]
    refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
    intro ix _
    dsimp only [Function.comp_apply]
    by_cases hx : ((G.coeff j₁).coeff i₀).coeff ix = 0
    · simp [hx]
    · have hd := hG j₁ i₀ ix hx
      rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
      rw [add_pow (Polynomial.X : ((R[X])[X])[X]) (C (C y)) i₀, Finset.mul_sum,
          finsetSum_coeff, finsetSum_coeff]
      refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
      intro k hk
      dsimp only [Function.comp_apply]
      have hk_le : k ≤ i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hterm :
          C (C (((G.coeff j₁).coeff i₀).coeff ix) * (Polynomial.X + C (C x)) ^ ix) *
            (Polynomial.X ^ k * C (C y) ^ (i₀ - k) * ((i₀.choose k : ℕ) : ((R[X])[X])[X])) =
          C (C ((((G.coeff j₁).coeff i₀).coeff ix) * y ^ (i₀ - k) * (i₀.choose k : R[X])) *
            (Polynomial.X + C (C x)) ^ ix) * Polynomial.X ^ k := by
        rw [← C_pow, ← C_pow]
        have hnat : ((i₀.choose k : ℕ) : ((R[X])[X])[X]) = C (C (i₀.choose k : R[X])) := by simp
        rw [hnat]
        simp only [C_mul]
        ring
      rw [hterm, coeff_C_mul_X_pow]
      split_ifs with hjk
      · rw [coeff_C_mul]
        refine le_trans natDegree_mul_le ?_
        have htx : (((Polynomial.X + C (C x) : (R[X])[X]) ^ ix).coeff jt).natDegree = 0 := by
          apply Nat.eq_zero_of_le_zero
          rw [add_pow, finsetSum_coeff]
          refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
          intro r _
          dsimp only [Function.comp_apply]
          have hterm2 : (Polynomial.X : (R[X])[X]) ^ r * C (C x) ^ (ix - r) *
              ((ix.choose r : ℕ) : (R[X])[X]) =
              C (C (x ^ (ix - r)) * (ix.choose r : R[X])) * Polynomial.X ^ r := by
            rw [← C_pow, ← C_pow]
            have hnat : ((ix.choose r : ℕ) : (R[X])[X]) = C (ix.choose r : R[X]) := by simp
            rw [hnat, C_mul]; ring
          rw [hterm2, coeff_C_mul_X_pow]
          split_ifs
          · refine le_trans natDegree_mul_le ?_
            rw [natDegree_C, natDegree_natCast, add_zero]
          · simp
        rw [htx, add_zero]
        refine le_trans natDegree_mul_le ?_
        have hch : (i₀.choose k : R[X]).natDegree = 0 := by simp
        rw [hch, add_zero]
        refine le_trans natDegree_mul_le ?_
        have hyp : (y ^ (i₀ - k)).natDegree ≤ i₀ - k := by
          refine le_trans natDegree_pow_le ?_
          have hmul := Nat.mul_le_mul_left (i₀ - k) hy
          omega
        omega
      · simp

/-- Bilateral triangular equation index set: each local equation at `(i₁, i₀)` has
`z`-degree `≤ A - (i₀ + i₁)`, costing `A + 1 - (i₀ + i₁)` scalar `F`-equations. -/
private def eqIndexSetStar (D : Finset F) (K T m B₁ A : ℕ) :
    Finset (F × ℕ × ℕ × ℕ × ℕ) :=
  D.biUnion fun x =>
    (Finset.range (B₁ + 1)).biUnion fun i₁ =>
      if (K - 2) * i₁ ≤ m * T - 1 then
        (Finset.range (gu1I0Max K T m i₁ + 1)).biUnion fun i₀ =>
          (Finset.range (m - gu1Ord B₁ i₀ i₁)).biUnion fun d =>
            (Finset.range (A + 1 - (i₀ + i₁))).image fun kz => (x, i₁, i₀, d, kz)
      else ∅

omit [Field F] in
private lemma eqIndexSetStar_card (D : Finset F) (K T m B₁ A : ℕ)
    (hA : gu1L0 K T m B₁ ≤ A) :
    (eqIndexSetStar D K T m B₁ A).card =
      D.card * ((A + 1) * gu1LocalRank K T m B₁ - gu1SC K T m B₁) ∧
    gu1SC K T m B₁ ≤ (A + 1) * gu1LocalRank K T m B₁ := by
  have hSC_le : gu1SC K T m B₁ ≤ (A + 1) * gu1LocalRank K T m B₁ := by
    unfold gu1SC gu1LocalRank
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i₁ hi₁ => ?_
    split_ifs with hle
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i₀ hi₀ => ?_
      have hi₀_le : i₀ ≤ gu1I0Max K T m i₁ := by simpa [Finset.mem_range] using hi₀
      have hsup : gu1I0Max K T m i₁ + i₁ ≤ gu1L0 K T m B₁ := by
        have h := Finset.le_sup (f := fun j =>
          if (K - 2) * j ≤ m * T - 1 then gu1I0Max K T m j + j else 0) hi₁
        simpa [gu1L0, hle] using h
      exact Nat.mul_le_mul_right _ (by omega)
    · simp
  refine ⟨?_, hSC_le⟩
  unfold eqIndexSetStar
  rw [Finset.card_biUnion]
  · have hinner : ∀ x ∈ D,
        ((Finset.range (B₁ + 1)).biUnion fun i₁ =>
          if (K - 2) * i₁ ≤ m * T - 1 then
            (Finset.range (gu1I0Max K T m i₁ + 1)).biUnion fun i₀ =>
              (Finset.range (m - gu1Ord B₁ i₀ i₁)).biUnion fun d =>
                (Finset.range (A + 1 - (i₀ + i₁))).image fun kz => (x, i₁, i₀, d, kz)
          else ∅).card =
        (A + 1) * gu1LocalRank K T m B₁ - gu1SC K T m B₁ := by
      intro x _
      rw [Finset.card_biUnion]
      · have hadd :
            (∑ i₁ ∈ Finset.range (B₁ + 1),
              (if (K - 2) * i₁ ≤ m * T - 1 then
                (Finset.range (gu1I0Max K T m i₁ + 1)).biUnion fun i₀ =>
                  (Finset.range (m - gu1Ord B₁ i₀ i₁)).biUnion fun d =>
                    (Finset.range (A + 1 - (i₀ + i₁))).image fun kz => (x, i₁, i₀, d, kz)
              else ∅).card) + gu1SC K T m B₁ =
            (A + 1) * gu1LocalRank K T m B₁ := by
          unfold gu1SC gu1LocalRank
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
          split_ifs with hle
          · rw [Finset.card_biUnion]
            · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
              have hi₀_le : i₀ ≤ gu1I0Max K T m i₁ := by simpa [Finset.mem_range] using hi₀
              have hsup : gu1I0Max K T m i₁ + i₁ ≤ gu1L0 K T m B₁ := by
                have h := Finset.le_sup (f := fun j =>
                  if (K - 2) * j ≤ m * T - 1 then gu1I0Max K T m j + j else 0) hi₁
                simpa [gu1L0, hle] using h
              rw [Finset.card_biUnion]
              · have hci : ∀ d ∈ Finset.range (m - gu1Ord B₁ i₀ i₁),
                    ((Finset.range (A + 1 - (i₀ + i₁))).image fun kz => (x, i₁, i₀, d, kz)).card =
                    A + 1 - (i₀ + i₁) := by
                  intro d _
                  rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
                      Finset.card_range]
                rw [Finset.sum_congr rfl hci, Finset.sum_const, Finset.card_range, smul_eq_mul,
                    mul_comm, ← add_mul, Nat.sub_add_cancel (by omega)]
              · intro a _ b _ hab
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
                simp only [Finset.mem_image] at hza hzb
                rcases hza with ⟨_, _, rfl⟩; rcases hzb with ⟨_, _, h⟩
                simp only [Prod.mk.injEq] at h; exact hab h.2.2.2.1.symm
            · intro a _ b _ hab
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
              simp only [Finset.mem_biUnion, Finset.mem_image] at hza hzb
              rcases hza with ⟨_, _, _, _, rfl⟩; rcases hzb with ⟨_, _, _, _, h⟩
              simp only [Prod.mk.injEq] at h; exact hab h.2.2.1.symm
          · simp
        omega
      · intro a _ b _ hab
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
        split_ifs at hza <;> split_ifs at hzb <;> try (simp at hza hzb; done)
        simp only [Finset.mem_biUnion, Finset.mem_image] at hza hzb
        rcases hza with ⟨_, _, _, _, _, _, rfl⟩; rcases hzb with ⟨_, _, _, _, _, _, h⟩
        simp only [Prod.mk.injEq] at h; exact hab h.2.1.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  · intro a _ b _ hab
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
    simp only [Finset.mem_biUnion] at hza hzb
    rcases hza with ⟨_, _, hza⟩; rcases hzb with ⟨_, _, hzb⟩
    split_ifs at hza <;> split_ifs at hzb <;> try (simp at hza hzb; done)
    simp only [Finset.mem_biUnion, Finset.mem_image] at hza hzb
    rcases hza with ⟨_, _, _, _, _, _, rfl⟩; rcases hzb with ⟨_, _, _, _, _, _, h⟩
    simp only [Prod.mk.injEq] at h; exact hab h.1.symm

/-- **Bilateral Triangular Parametric `GU_1` Interpolation (`exists_gu1_param_poly_star`):**
For ANY domain `D : Finset F` with `D.card ≤ n`, `2 ≤ K`, `1 ≤ m * T`,
`n * gu1LocalRank K T m B₁ < gu1Dim K T m B₁`, and ANY `(u₀, u₁)`:
at the uniform bilateral degree cap `A := gu1ParamAStar n K T m B₁`, there exists a nonzero
`Q ∈ Poly4 F` with `degZ4 Q ≤ A`, `degTot4 Q ≤ gu1L0 K T m B₁`, `degY1P4 Q ≤ B₁`,
`wdeg4 (K - 1) Q ≤ m * T - 1` vanishing on every `z₀ ∈ F` and every `f ∈ rsList D K T (u₀ + z₀ •
u₁)`.
Notice that this gives automatic uniformity over all domain restrictions `D_F ⊆ D` (`D_F.card ≤ n`)
at fixed `A = gu1ParamAStar n K T m B₁`! -/
theorem exists_gu1_param_poly_star
    (D : Finset F) (n K T m B₁ : ℕ) (hDn : D.card ≤ n) (hK : 2 ≤ K) (hmT : 1 ≤ m * T)
    (hsurplus : n * gu1LocalRank K T m B₁ < gu1Dim K T m B₁)
    (u₀ u₁ : F → F) :
    ∃ Q : Poly4 F, Q ≠ 0 ∧ degZ4 Q ≤ gu1ParamAStar n K T m B₁ ∧
      degTot4 Q ≤ gu1L0 K T m B₁ ∧ degY1P4 Q ≤ B₁ ∧ wdeg4 (K - 1) Q ≤ m * T - 1 ∧
      ∀ z₀ : F, ∀ f : F[X], f.natDegree < K → T ≤ (agreeSet D (fun x => u₀ x + z₀ * u₁ x) f).card →
        evalJet4 z₀ f Q = 0 := by
  set N := gu1Dim K T m B₁
  set rk := gu1LocalRank K T m B₁
  set SN := gu1SN K T m B₁
  set SC := gu1SC K T m B₁
  set margin := N - n * rk
  set A := gu1ParamAStar n K T m B₁
  have hmargin_pos : 0 < margin := by omega
  have hA_ge_L0 : gu1L0 K T m B₁ ≤ A := le_max_left _ _
  -- Monomial box capping `deg_z(q_{i₁, i₀, ix}) ≤ A - (i₀ + i₁)`.
  let S_box : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (gu1Monomials K T m B₁).biUnion fun t =>
      (Finset.range (A + 1 - (t.2.1 + t.1))).image fun iz => (t.1, t.2.1, t.2.2, iz)
  have hSN_le : SN ≤ (A + 1) * N := by
    dsimp only [SN, N]
    rw [← gu1SN_eq_sum_gu1Monomials hK hmT, ← gu1Monomials_card hK hmT]
    have hsum : ∑ t ∈ gu1Monomials K T m B₁, (t.2.1 + t.1) ≤
        ∑ _t ∈ gu1Monomials K T m B₁, (A + 1) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have := gu1Monomials_tot_le_L0 hK hmT ht
      omega
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
  have hS_card : S_box.card = (A + 1) * N - SN := by
    unfold S_box
    rw [Finset.card_biUnion]
    · have hinner : ∀ t ∈ gu1Monomials K T m B₁,
          ((Finset.range (A + 1 - (t.2.1 + t.1))).image fun iz => (t.1, t.2.1, t.2.2, iz)).card =
            A + 1 - (t.2.1 + t.1) := by
        intro t _
        rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]
      rw [Finset.sum_congr rfl hinner]
      have hadd : (∑ t ∈ gu1Monomials K T m B₁, (A + 1 - (t.2.1 + t.1))) +
          (∑ t ∈ gu1Monomials K T m B₁, (t.2.1 + t.1)) =
          ∑ _t ∈ gu1Monomials K T m B₁, (A + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have := gu1Monomials_tot_le_L0 hK hmT ht
        omega
      rw [gu1SN_eq_sum_gu1Monomials hK hmT, Finset.sum_const, smul_eq_mul,
          gu1Monomials_card hK hmT, mul_comm] at hadd
      dsimp only [SN, N]
      omega
    · intro a _ b _ hab
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hza hzb
      simp only [Finset.mem_image] at hza hzb
      rcases hza with ⟨_, _, rfl⟩; rcases hzb with ⟨_, _, h⟩
      simp only [Prod.mk.injEq] at h
      exact hab (Prod.ext h.1.symm (Prod.ext h.2.1.symm h.2.2.1.symm))
  have hS_sub : ∀ t ∈ S_box, (t.1, t.2.1, t.2.2.1) ∈ gu1Monomials K T m B₁ := by
    intro t ht
    simp only [S_box, Finset.mem_biUnion, Finset.mem_image] at ht
    rcases ht with ⟨s, hs, _, _, rfl⟩; exact hs
  have hS_bilat : ∀ t ∈ S_box, t.2.2.2 + t.2.1 + t.1 ≤ A := by
    intro t ht
    simp only [S_box, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at ht
    rcases ht with ⟨s, hs, iz, hiz, rfl⟩
    have hs_le := le_trans (gu1Monomials_tot_le_L0 hK hmT hs) hA_ge_L0
    dsimp only; omega
  have hS_z : ∀ t ∈ S_box, t.2.2.2 ≤ A := fun t ht => by have := hS_bilat t ht; omega
  -- Equation index set with per-`(i₁, i₀)` bilateral degree cap `A - (i₀ + i₁)`.
  let E := eqIndexSetStar D K T m B₁ A
  obtain ⟨hE_card, hSC_le⟩ := eqIndexSetStar_card D K T m B₁ A hA_ge_L0
  have hE_lt_S : E.card < S_box.card := by
    have hD_le : E.card ≤ n * ((A + 1) * rk - SC) := by
      rw [hE_card]
      exact Nat.mul_le_mul_right _ hDn
    have hn_sub : n * ((A + 1) * rk - SC) = (A + 1) * (n * rk) - n * SC := by
      rw [Nat.mul_sub_left_distrib]
      congr 1; ring
    have hnSC_le : n * SC ≤ (A + 1) * (n * rk) := by
      have h1 : n * SC ≤ n * ((A + 1) * rk) := Nat.mul_le_mul_left n hSC_le
      have h2 : n * ((A + 1) * rk) = (A + 1) * (n * rk) := by ring
      omega
    have hSN_lt : SN < (A + 1) * margin + n * SC := by
      by_cases hle : SN ≤ n * SC
      · have hpos : 0 < (A + 1) * margin := Nat.mul_pos (Nat.succ_pos A) hmargin_pos
        omega
      · have hdiv_le : (SN - n * SC) / margin ≤ A := le_max_right _ _
        have hlt1 : SN - n * SC < margin * ((SN - n * SC) / margin + 1) :=
          Nat.lt_mul_div_succ (SN - n * SC) hmargin_pos
        have hlt2 : margin * ((SN - n * SC) / margin + 1) ≤ margin * (A + 1) :=
          Nat.mul_le_mul_left margin (by omega)
        have hcomm : margin * (A + 1) = (A + 1) * margin := mul_comm _ _
        omega
    have hNm : (A + 1) * N = (A + 1) * (n * rk) + (A + 1) * margin := by
      have : N = n * rk + margin := by omega
      rw [this, mul_add]
    omega
  -- Linear evaluation map on the bilateral box `S_box → E`.
  let yPoly (x : F) : Poly1 F := C (u₀ x) + C (u₁ x) * X
  have hy1_deg : ∀ x : F, (yPoly x).natDegree ≤ 1 := fun x =>
    le_trans (natDegree_add_le _ _)
      (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) natDegree_X_le))
  let Φ : (S_box → F) →ₗ[F] (E → F) :=
    { toFun := fun c e =>
        let G := buildPoly4 S_box c
        let x := e.1.1; let i₁ := e.1.2.1; let i₀ := e.1.2.2.1
        let d := e.1.2.2.2.1; let kz := e.1.2.2.2.2
        ((triBasisCoeff B₁ (shiftPoly4 x (yPoly x) G) i₁ i₀).coeff d).coeff kz
      map_add' := fun c₁ c₂ => by
        funext e
        dsimp only [Pi.add_apply]
        rw [buildPoly4_add, map_add, triBasisCoeff, triRemainder_add, coeff_add, coeff_add,
          coeff_add, coeff_add]
        rfl
      map_smul' := fun a c => by
        funext e
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [buildPoly4_smul, map_mul]
        have hC : shiftPoly4 e.1.1 (yPoly e.1.1) (C (C (C (C a)))) = C (C (C (C a))) := by
          simp [shiftPoly4]
        rw [hC, triBasisCoeff, triRemainder_smul]
        simp only [coeff_C_mul]
        rfl }
  have hlt : Module.finrank F (E → F) < Module.finrank F (S_box → F) := by
    simp only [Module.finrank_pi, Fintype.card_coe]
    exact hE_lt_S
  obtain ⟨c, hc_ker, hc_ne⟩ := exists_ne_zero_mem_ker_of_finrank_lt Φ hlt
  let G := buildPoly4 S_box c
  have hGne : G ≠ 0 := buildPoly4_ne_zero hc_ne
  have hGsupp : ∀ i₁ i₀ ix iz, ((((G.coeff i₁).coeff i₀).coeff ix).coeff iz) ≠ 0 →
      (i₁, i₀, ix, iz) ∈ S_box := by
    intro i₁ i₀ ix iz hne
    rw [buildPoly4_coeff] at hne
    by_contra hnot
    rw [dite_eq_right hnot] at hne
    exact hne rfl
  have hG_mon : ∀ i₁ i₀ ix, (((G.coeff i₁).coeff i₀).coeff ix) ≠ 0 →
      i₁ ≤ B₁ ∧ ix + (K - 1) * i₀ + (K - 2) * i₁ ≤ m * T - 1 := by
    intro i₁ i₀ ix hne
    obtain ⟨iz, hiz⟩ := support_nonempty.mpr hne
    exact (mem_gu1Monomials hK hmT).mp (hS_sub _ (hGsupp i₁ i₀ ix iz (mem_support_iff.mp hiz)))
  have hG_bilat : ∀ i₁ i₀ ix, (((G.coeff i₁).coeff i₀).coeff ix) ≠ 0 →
      (((G.coeff i₁).coeff i₀).coeff ix).natDegree + i₀ + i₁ ≤ A := by
    intro i₁ i₀ ix hne
    have hlc : ((((G.coeff i₁).coeff i₀).coeff ix).coeff
        (((G.coeff i₁).coeff i₀).coeff ix).natDegree) ≠ 0 := leadingCoeff_ne_zero.mpr hne
    exact hS_bilat _ (hGsupp _ _ _ _ hlc)
  obtain ⟨hz, htot, hy1, hw⟩ := degree_bounds_of_supp hK hmT hS_sub hS_z hGsupp
  refine ⟨G, hGne, hz, htot, hy1, hw, ?_⟩
  intro z₀ f hf hag
  apply eq_zero_of_pow_dvd_finset (S := agreeSet D (fun x => u₀ x + z₀ * u₁ x) f) (m := m)
  · intro x hx
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hfx : f.eval x = (yPoly x).eval z₀ := by
      have h := (Finset.mem_filter.mp hx).2
      rw [h]
      simp only [yPoly, eval_add, eval_mul, eval_C, eval_X, mul_comm]
    apply dvd_evalJet4_of_triBasis_vanish hK x z₀ (yPoly x) f hfx G hG_mon
    intro i₁ hi₁ i₀ hle_i1 hi₀ d hd
    have hdz_tri :
        ((triBasisCoeff B₁ (shiftPoly4 x (yPoly x) G) i₁ i₀).coeff d).natDegree ≤ A - (i₀ + i₁) :=
      triRemainder_degZ_bilateral_le B₁ A (shiftPoly4 x (yPoly x) G)
        (shiftPoly4_degZ_bilateral_le x (yPoly x) (hy1_deg x) A G hG_bilat) i₁ i₁ i₀ d
    have hi_le_A : i₀ + i₁ ≤ A := by
      have hmem : i₁ ∈ Finset.range (B₁ + 1) := Finset.mem_range.mpr (by omega)
      have hsup : gu1I0Max K T m i₁ + i₁ ≤ gu1L0 K T m B₁ := by
        have h := Finset.le_sup (f := fun j =>
          if (K - 2) * j ≤ m * T - 1 then gu1I0Max K T m j + j else 0) hmem
        simpa [gu1L0, hle_i1] using h
      omega
    rw [eval_eq_sum_range]
    apply Finset.sum_eq_zero
    intro kz hkz
    have hkz_lt : kz < A + 1 - (i₀ + i₁) := by
      have := Finset.mem_range.mp hkz; omega
    have hmemE : (x, i₁, i₀, d, kz) ∈ E := by
      unfold E eqIndexSetStar
      simp only [Finset.mem_biUnion, Finset.mem_range]
      refine ⟨x, hxD, i₁, by omega, ?_⟩
      rw [ite_eq_left hle_i1]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      exact ⟨i₀, by omega, d, hd, kz, hkz_lt, trivial, trivial, rfl, rfl, rfl⟩
    have hzero := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨(x, i₁, i₀, d, kz), hmemE⟩
    dsimp [Φ, G] at hzero
    rw [hzero, zero_mul]
  · have hdeg := natDegree_evalJet4_le hK z₀ f (by omega) G
    have hle : (evalJet4 z₀ f G).natDegree ≤ m * T - 1 := le_trans hdeg hw
    have hmul : m * T ≤ m * (agreeSet D (fun x => u₀ x + z₀ * u₁ x) f).card :=
      Nat.mul_le_mul_left m hag
    omega

end BilateralLemma1

end Papers.grand_capacity_rs
