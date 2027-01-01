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

public import Papers.bell_setting_bound.StrengtheningVisibilityDualMulti

/-!
# StrengtheningVisibilityPrimal1

Part of the Lean 4 formalization of `other/bell-setting-bound` (Hexagon `2612.03323v1`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! ### Section 5: Explicit Closed-Form Primal LHV Models (Theorems 13, 14 & 16) -/

/-- Point-mass weight on deterministic strategy `(α₀, g₀)`. -/
def pointMass {X A K B : ℕ} {S : Finset (Fin K)}
    (α₀ : Fin X → Fin A) (g₀ : S → Fin B) (c : ℝ) :
    (Fin X → Fin A) → (S → Fin B) → ℝ :=
  fun α g => if α = α₀ ∧ g = g₀ then c else 0

lemma pointMass_nonneg {X A K B : ℕ} {S : Finset (Fin K)}
    {α₀ : Fin X → Fin A} {g₀ : S → Fin B} {c : ℝ} (hc : 0 ≤ c) (α : Fin X → Fin A) (g : S → Fin B) :
    0 ≤ pointMass α₀ g₀ c α g := by
  unfold pointMass
  split_ifs
  · exact hc
  · exact le_rfl

lemma sum_pointMass {X A K B : ℕ} {S : Finset (Fin K)}
    (α₀ : Fin X → Fin A) (g₀ : S → Fin B) (c : ℝ) :
    ∑ α : Fin X → Fin A, ∑ g : S → Fin B, pointMass α₀ g₀ c α g = c := by
  rw [Finset.sum_eq_single α₀]
  · rw [Finset.sum_eq_single g₀]
    · simp [pointMass]
    · intro g _ hg; simp [pointMass, hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro α _ hα
    exact Finset.sum_eq_zero fun g _ => by simp [pointMass, hα]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma eval_pointMass {X A K B : ℕ} {S : Finset (Fin K)}
    (α₀ : Fin X → Fin A) (g₀ : S → Fin B) (c : ℝ)
    (a : Fin A) (b : Fin B) (x : Fin X) (y : S) :
    (∑ α : Fin X → Fin A, ∑ g : S → Fin B,
      pointMass α₀ g₀ c α g * (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
    c * (if α₀ x = a then (1 : ℝ) else 0) * (if g₀ y = b then (1 : ℝ) else 0) := by
  rw [Finset.sum_eq_single α₀]
  · rw [Finset.sum_eq_single g₀]
    · simp [pointMass]
    · intro g _ hg; simp [pointMass, hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro α _ hα
    exact Finset.sum_eq_zero fun g _ => by simp [pointMass, hα]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Convex combinations preserve `IsLocalOn S`. -/
lemma isLocalOn_mixBehavior {X A K B : ℕ} {S : Finset (Fin K)}
    {p₁ p₂ : Behavior X A K B} (hp₁ : IsLocalOn S p₁) (hp₂ : IsLocalOn S p₂)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsLocalOn S (mixBehavior p₁ p₂ lam) := by
  rcases hp₁ with ⟨w₁, hw₁0, hw₁s, hp₁eq⟩
  rcases hp₂ with ⟨w₂, hw₂0, hw₂s, hp₂eq⟩
  refine ⟨fun α g => (1 - lam) * w₁ α g + lam * w₂ α g, ?_, ?_, ?_⟩
  · intro α g; exact add_nonneg (mul_nonneg (by linarith) (hw₁0 α g)) (mul_nonneg h0 (hw₂0 α g))
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁s, hw₂s]; ring
  · intro a b x y
    unfold mixBehavior
    rw [hp₁eq a b x y, hp₂eq a b x y]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-- Every generalized diagonal centroid `pDiagSupport Ω R` is local on every subset `S`
via product weights (independent of any coupling). -/
lemma isLocalOn_pDiagSupport {X A K B : ℕ} {S : Finset (Fin K)}
    {Ω : Finset (Fin X → Fin A)} (hΩ : Ω.Nonempty)
    {R : Fin K → (Fin X → Fin A) → Fin B → ℝ}
    (hR0 : ∀ y α b, 0 ≤ R y α b) (hR1 : ∀ y α, ∑ b : Fin B, R y α b = 1) :
    IsLocalOn S (pDiagSupport Ω R) := by
  let w : (Fin X → Fin A) → (S → Fin B) → ℝ := fun α g =>
    if α ∈ Ω then (Ω.card : ℝ)⁻¹ * ∏ y : S, R y.val α (g y) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro α g
    dsimp only [w]
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.prod_nonneg fun y _ => hR0 y.val
      α (g y))
    · exact le_rfl
  · have hinner : ∀ α : Fin X → Fin A,
        (∑ g : S → Fin B, w α g) = if α ∈ Ω then (Ω.card : ℝ)⁻¹ else 0 := by
      intro α
      dsimp only [w]
      split_ifs with hα
      · rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (y : S) (b : Fin B) => R y.val α b)]
        have hp1 : (∏ y : S, ∑ b : Fin B, R y.val α b) = 1 :=
          Finset.prod_eq_one fun y _ => hR1 y.val α
        rw [hp1, mul_one]
      · exact Finset.sum_const_zero
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun α => α ∈ Ω) = Ω := by ext α; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hne : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hΩ)
    exact mul_inv_cancel₀ hne
  · intro a b x y
    unfold pDiagSupport
    rw [Finset.mul_sum]
    have hsub :
        (∑ α : Fin X → Fin A, ∑ g : S → Fin B,
          w α g * (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
        ∑ α ∈ Ω, ∑ g : S → Fin B,
          (Ω.card : ℝ)⁻¹ * (∏ y' : S, R y'.val α (g y')) *
            (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0) := by
      symm
      calc
        ∑ α ∈ Ω, ∑ g : S → Fin B,
            (Ω.card : ℝ)⁻¹ * (∏ y' : S, R y'.val α (g y')) *
              (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)
          = ∑ α ∈ Ω, ∑ g : S → Fin B,
              w α g * (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun g _ => by simp [w, hα]
        _ = ∑ α : Fin X → Fin A, ∑ g : S → Fin B,
              w α g * (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0) :=
            Finset.sum_subset (Finset.subset_univ Ω) fun α _ hα =>
              Finset.sum_eq_zero fun g _ => by simp [w, hα]
    rw [hsub]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hfactor :
        (∑ g : S → Fin B,
          (Ω.card : ℝ)⁻¹ * (∏ y' : S, R y'.val α (g y')) *
            (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
        (Ω.card : ℝ)⁻¹ * (if α x = a then (1 : ℝ) else 0) *
          ∑ g : S → Fin B, ∏ y' : S,
            (if y' = y then R y'.val α (g y') *
              (if g y' = b then (1 : ℝ) else 0) else R y'.val α (g y')) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hprod :
          (∏ y' : S, if y' = y then R y'.val α (g y') * (if g y' = b then (1 : ℝ) else 0)
                     else R y'.val α (g y')) =
          (∏ y' : S, R y'.val α (g y')) * (if g y = b then (1 : ℝ) else 0) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y),
            ← Finset.mul_prod_erase Finset.univ (fun y' : S => R y'.val α (g y'))
              (Finset.mem_univ y)]
        simp only [↓reduceIte]
        have hrest :
            (∏ y' ∈ Finset.univ.erase y,
              if y' = y then R y'.val α (g y') * (if g y' = b then (1 : ℝ) else 0)
              else R y'.val α (g y')) =
            ∏ y' ∈ Finset.univ.erase y, R y'.val α (g y') :=
          Finset.prod_congr rfl fun y' hy' => ite_eq_right (Finset.ne_of_mem_erase hy')
        rw [hrest]; ring
      rw [hprod]; ring
    rw [hfactor, ← Fintype.prod_sum (fun (y' : S) (b' : Fin B) =>
      if y' = y then R y'.val α b' * (if b' = b then (1 : ℝ) else 0) else R y'.val α b'),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ y)]
    have hy_sum :
        (∑ b' : Fin B,
          if y = y then R y.val α b' * (if b' = b then (1 : ℝ) else 0) else R y.val α b') =
        R y.val α b := by simp
    have hrest_prod :
        (∏ y' ∈ Finset.univ.erase y,
          ∑ b' : Fin B, if y' = y then R y'.val α b' * (if b' = b then (1 : ℝ) else 0)
                        else R y'.val α b') = 1 :=
      Finset.prod_eq_one fun y' hy' => by simp [Finset.ne_of_mem_erase hy', hR1 y'.val α]
    rw [hy_sum, hrest_prod, mul_one]; ring

/-! #### Additional exact Born probabilities for the `(3, 4, 5)` CHSH strategy -/

lemma bornQ_pAr0_pB1_0 : bornQ (pAr 0) (pB1 0) = 9 / 20 := by
  rw [pAr_zero, pB1_zero, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAr0_pB1_1 : bornQ (pAr 0) (pB1 1) = 1 / 20 := by
  rw [pAr_zero, pB1_one, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAr1_pB1_0 : bornQ (pAr 1) (pB1 0) = 1 / 20 := by
  rw [pAr_one, pB1_zero, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAc0_pB1_0 : bornQ (pAc 0) (pB1 0) = 1 / 10 := by
  rw [pAc_zero, pB1_zero, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAc1_pB1_0 : bornQ (pAc 1) (pB1 0) = 2 / 5 := by
  rw [pAc_one, pB1_zero, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAr0_pB2_0 : bornQ (pAr 0) (pB2 0) = 1 / 10 := by
  rw [pAr_zero, pB2_zero, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAr1_pB2_0 : bornQ (pAr 1) (pB2 0) = 2 / 5 := by
  rw [pAr_one, pB2_zero, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAc0_pB2_0 : bornQ (pAc 0) (pB2 0) = 1 / 20 := by
  rw [pAc_zero, pB2_zero, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAc1_pB2_0 : bornQ (pAc 1) (pB2 0) = 9 / 20 := by
  rw [pAc_one, pB2_zero, bornQ_rank1Proj_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAr0_I : bornQ (pAr 0) 1 = 1 / 2 := by
  rw [pAr_zero, bornQ_rank1Proj_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_pAc0_I : bornQ (pAc 0) 1 = 1 / 2 := by
  rw [pAc_zero, bornQ_rank1Proj_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_I_pB1_0 : bornQ 1 (pB1 0) = 1 / 2 := by
  rw [pB1_zero, bornQ_one_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma bornQ_I_pB2_0 : bornQ 1 (pB2 0) = 1 / 2 := by
  rw [pB2_zero, bornQ_one_rank1Proj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

lemma sum_swap_2_3 {ι₁ ι₂ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₂] [Fintype κ₃]
    (s₁ : Finset κ₁) (φ : ι₁ → ι₂ → κ₁ → κ₂ → κ₃ → ℝ) :
    (∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ k₁ ∈ s₁, ∑ k₂ : κ₂, ∑ k₃ : κ₃, φ i₁ i₂ k₁ k₂ k₃) =
    ∑ k₁ ∈ s₁, ∑ k₂ : κ₂, ∑ k₃ : κ₃, ∑ i₁ : ι₁, ∑ i₂ : ι₂, φ i₁ i₂ k₁ k₂ k₃ := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ i₂ : ι₂, ∑ k₁ ∈ s₁, ∑ i₁ : ι₁, ∑ k₂ : κ₂, ∑ k₃ : κ₃, φ i₁ i₂ k₁ k₂ k₃ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k₁ ∈ s₁, ∑ i₂ : ι₂, ∑ i₁ : ι₁, ∑ k₂ : κ₂, ∑ k₃ : κ₃, φ i₁ i₂ k₁ k₂ k₃ :=
        Finset.sum_comm
    _ = ∑ k₁ ∈ s₁, ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ k₂ : κ₂, ∑ k₃ : κ₃, φ i₁ i₂ k₁ k₂ k₃ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k₁ ∈ s₁, ∑ k₂ : κ₂, ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ k₃ : κ₃, φ i₁ i₂ k₁ k₂ k₃ :=
        Finset.sum_congr rfl fun k₁ _ => by
          rw [Finset.sum_comm]
          calc
            _ = ∑ i₂ : ι₂, ∑ k₂ : κ₂, ∑ i₁ : ι₁, ∑ k₃ : κ₃, φ i₁ i₂ k₁ k₂ k₃ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k₂ : κ₂, ∑ i₂ : ι₂, ∑ i₁ : ι₁, ∑ k₃ : κ₃, φ i₁ i₂ k₁ k₂ k₃ := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
          rw [Finset.sum_comm]
          calc
            _ = ∑ i₂ : ι₂, ∑ k₃ : κ₃, ∑ i₁ : ι₁, φ i₁ i₂ k₁ k₂ k₃ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k₃ : κ₃, ∑ i₂ : ι₂, ∑ i₁ : ι₁, φ i₁ i₂ k₁ k₂ k₃ := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum_swap_2_1 {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (φ : ι₁ → ι₂ → κ → ℝ) :
    (∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ k : κ, φ i₁ i₂ k) = ∑ k : κ, ∑ i₁ : ι₁, ∑ i₂ : ι₂, φ i₁ i₂ k := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ i₂ : ι₂, ∑ k : κ, ∑ i₁ : ι₁, φ i₁ i₂ k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : κ, ∑ i₂ : ι₂, ∑ i₁ : ι₁, φ i₁ i₂ k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma singleActive_qwt_sum_one
    (P0 P1 Qact : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP0_sum : ∀ bAct : Fin 2, ∑ a0 : Fin 2, bornQ (P0 a0) (Qact bAct) = 1 / 2)
    (hP1_sum : ∀ bAct : Fin 2, ∑ a1 : Fin 2, bornQ (P1 a1) (Qact bAct) = 1 / 2) :
    ∑ a0 : Fin 2, ∑ a1 : Fin 2, ∑ bAct : Fin 2,
      2 * bornQ (P0 a0) (Qact bAct) * bornQ (P1 a1) (Qact bAct) = 1 := by
  calc
    ∑ a0 : Fin 2, ∑ a1 : Fin 2, ∑ bAct : Fin 2,
        2 * bornQ (P0 a0) (Qact bAct) * bornQ (P1 a1) (Qact bAct)
      = ∑ bAct : Fin 2, 2 * (∑ a0 : Fin 2, bornQ (P0 a0) (Qact bAct)) *
          (∑ a1 : Fin 2, bornQ (P1 a1) (Qact bAct)) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        calc
          _ = ∑ a1 : Fin 2, ∑ bAct : Fin 2, ∑ a0 : Fin 2,
                2 * bornQ (P0 a0) (Qact bAct) * bornQ (P1 a1) (Qact bAct) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ bAct : Fin 2, ∑ a1 : Fin 2, ∑ a0 : Fin 2,
                2 * bornQ (P0 a0) (Qact bAct) * bornQ (P1 a1) (Qact bAct) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ _bAct : Fin 2, (1 : ℝ) / 2 :=
        Finset.sum_congr rfl fun bAct _ => by rw [hP0_sum bAct, hP1_sum bAct]; norm_num
    _ = 1 := by rw [Fin.sum_univ_two]; norm_num

private lemma det_b_eq (q b' : Fin 2) :
    (if q = 0 then pDet0 b' else pDet1 b') = if q = b' then 1 else 0 := by
  revert q b'
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by simp [pDet0_zero], by simp [pDet0_one]⟩,
     Fin.forall_fin_two.mpr
      ⟨by simp [pDet1_zero], by simp [pDet1_one]⟩⟩

private lemma singleActive_det_y {X : ℕ}
    (P0 P1 Qact : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP0_sum : ∀ bAct : Fin 2, ∑ a0 : Fin 2, bornQ (P0 a0) (Qact bAct) = 1 / 2)
    (hP1_sum : ∀ bAct : Fin 2, ∑ a1 : Fin 2, bornQ (P1 a1) (Qact bAct) = 1 / 2)
    (hQ_sum_P0 : ∀ a0 : Fin 2, ∑ bAct : Fin 2, bornQ (P0 a0) (Qact bAct) = bornQ (P0 a0) 1)
    (hQ_sum_P1 : ∀ a1 : Fin 2, ∑ bAct : Fin 2, bornQ (P1 a1) (Qact bAct) = bornQ (P1 a1) 1)
    (x : Fin X) (a' : Fin 2) :
    bornQ (if x.val = 0 then P0 a' else if x.val = 1 then P1 a' else pDet0 a') 1 =
      ∑ a0 : Fin 2, ∑ a1 : Fin 2, ∑ bAct : Fin 2,
        2 * bornQ (P0 a0) (Qact bAct) * bornQ (P1 a1) (Qact bAct) *
          (if (if x.val = 0 then a0 = a' else if x.val = 1 then a1 = a' else (0 : Fin 2) = a')
           then (1 : ℝ) else 0) := by
  by_cases hx0 : x.val = 0
  · simp only [hx0, ↓reduceIte]
    rw [Finset.sum_eq_single a']
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_comm]
      have hinner : ∀ bAct : Fin 2,
          (∑ a1 : Fin 2, 2 * bornQ (P0 a') (Qact bAct) * bornQ (P1 a1) (Qact bAct)) =
          bornQ (P0 a') (Qact bAct) := fun bAct => by
        rw [← Finset.mul_sum, hP1_sum bAct]; ring
      simp_rw [hinner, hQ_sum_P0 a']
    · intro a0 _ hne; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hx1 : x.val = 1
    · simp only [hx1, Nat.one_ne_zero, ↓reduceIte]
      rw [Finset.sum_comm, Finset.sum_eq_single a']
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_comm]
        have hinner : ∀ bAct : Fin 2,
            (∑ a0 : Fin 2, 2 * bornQ (P0 a0) (Qact bAct) * bornQ (P1 a') (Qact bAct)) =
            bornQ (P1 a') (Qact bAct) := fun bAct => by
          have hfac : (∑ a0 : Fin 2, 2 * bornQ (P0 a0) (Qact bAct) * bornQ (P1 a') (Qact bAct)) =
              2 * (∑ a0 : Fin 2, bornQ (P0 a0) (Qact bAct)) * bornQ (P1 a') (Qact bAct) := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hfac, hP0_sum bAct]; ring
        simp_rw [hinner, hQ_sum_P1 a']
      · intro a1 _ hne; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hx0, hx1, ↓reduceIte]
      by_cases ha0 : (0 : Fin 2) = a'
      · rw [← ha0, pDet0_zero, bornQ_I_I]
        simp only [↓reduceIte, mul_one]
        exact (singleActive_qwt_sum_one P0 P1 Qact hP0_sum hP1_sum).symm
      · have ha1 : a' = 1 := by
          have hlt := a'.isLt; have hne : a'.val ≠ 0 := fun hv => ha0 (Fin.ext hv.symm)
          exact Fin.ext (show a'.val = 1 by omega)
        rw [ha1, pDet0_one, bornQ_zero_left]
        simp

/-- Helper: general single-nondeterministic-setting local model (Case 1 of Theorem 13).
If on `S`, Alice uses `P_0, P_1` on `x = 0, 1` and `pDet0` on `x ≥ 2`, while Bob uses `Q_act`
at one active setting `yAct ∈ S` (with `bornQ 1 (Q_act 0) = 1/2` and `bornQ 1 (Q_act 1) = 1/2`)
and deterministic `bQ y ∈ {0, 1}` at all other `y ∈ S \ {yAct}`, then `p` is local on `S`. -/
lemma isLocalOn_singleActive_twoQubit {X A K B : ℕ}
    (_hX : 2 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (S : Finset (Fin K)) (yAct : S)
    (P0 P1 Qact : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP0 : IsPOVM P0) (hP1 : IsPOVM P1) (hQ : IsPOVM Qact)
    (hQ0 : bornQ 1 (Qact 0) = 1 / 2) (hQ1 : bornQ 1 (Qact 1) = 1 / 2)
    (hP0_pos : ∀ a b : Fin 2, 0 ≤ bornQ (P0 a) (Qact b))
    (hP1_pos : ∀ a b : Fin 2, 0 ≤ bornQ (P1 a) (Qact b))
    (bQ : S → Fin 2)
    (p : Behavior X A K B)
    (hp : ∀ a b x (y : S), p a b x y.val =
      bornQ
        (if x.val = 0 then padPOVM hA P0 a else if x.val =
          1 then padPOVM hA P1 a else padPOVM hA pDet0 a)
        (if y = yAct then padPOVM hB Qact b
         else if bQ y = 0 then padPOVM hB pDet0 b else padPOVM hB pDet1 b)) :
    IsLocalOn S p := by
  let mkAl : Fin 2 → Fin 2 → (Fin X → Fin A) := fun a0 a1 x =>
    if x.val = 0 then ⟨a0.val, by omega⟩
    else if x.val = 1 then ⟨a1.val, by omega⟩
    else ⟨0, by omega⟩
  let mkG : Fin 2 → (S → Fin B) := fun bAct y =>
    if y = yAct then ⟨bAct.val, by omega⟩ else ⟨(bQ y).val, by omega⟩
  let qwt : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a0 a1 bAct =>
    2 * bornQ (P0 a0) (Qact bAct) * bornQ (P1 a1) (Qact bAct)
  let w : (Fin X → Fin A) → (S → Fin B) → ℝ := fun α g =>
    ∑ a0 : Fin 2, ∑ a1 : Fin 2, ∑ bAct : Fin 2,
      pointMass (mkAl a0 a1) (mkG bAct) (qwt a0 a1 bAct) α g
  have hQ_marg : ∀ bAct : Fin 2, bornQ 1 (Qact bAct) = 1 / 2 :=
    Fin.forall_fin_two.mpr ⟨hQ0, hQ1⟩
  have hP0_sum : ∀ bAct : Fin 2, ∑ a0 : Fin 2, bornQ (P0 a0) (Qact bAct) = 1 / 2 := fun bAct => by
    rw [bornQ_sum_left hP0.2, hQ_marg bAct]
  have hP1_sum : ∀ bAct : Fin 2, ∑ a1 : Fin 2, bornQ (P1 a1) (Qact bAct) = 1 / 2 := fun bAct => by
    rw [bornQ_sum_left hP1.2, hQ_marg bAct]
  have hQ_sum_P0 : ∀ a0 : Fin 2, ∑ bAct : Fin 2, bornQ (P0 a0) (Qact bAct) = bornQ (P0 a0) 1 :=
    fun a0 => bornQ_sum_right (P0 a0) hQ.2
  have hQ_sum_P1 : ∀ a1 : Fin 2, ∑ bAct : Fin 2, bornQ (P1 a1) (Qact bAct) = bornQ (P1 a1) 1 :=
    fun a1 => bornQ_sum_right (P1 a1) hQ.2
  refine ⟨w, ?_, ?_, ?_⟩
  · intro α g
    refine Finset.sum_nonneg fun a0 _ => Finset.sum_nonneg fun a1 _ =>
      Finset.sum_nonneg fun bAct _ => pointMass_nonneg ?_ α g
    exact mul_nonneg (mul_nonneg (by norm_num) (hP0_pos a0 bAct)) (hP1_pos a1 bAct)
  · dsimp only [w]
    rw [sum_swap_2_3 (Finset.univ : Finset (Fin 2))]
    simp_rw [sum_pointMass]
    exact singleActive_qwt_sum_one P0 P1 Qact hP0_sum hP1_sum
  · intro a b x y
    rw [hp a b x y]
    have hsum_eval :
        (∑ α : Fin X → Fin A, ∑ g : S → Fin B,
          w α g * (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
        ∑ a0 : Fin 2, ∑ a1 : Fin 2, ∑ bAct : Fin 2,
          qwt a0 a1 bAct * (if mkAl a0 a1 x = a then (1 : ℝ) else 0) *
            (if mkG bAct y = b then (1 : ℝ) else 0) := by
      dsimp only [w]
      simp_rw [Finset.sum_mul]
      rw [sum_swap_2_3 (Finset.univ : Finset (Fin 2))]
      simp_rw [eval_pointMass]
    rw [hsum_eval]
    by_cases ha : a.val < 2
    · by_cases hb : b.val < 2
      · let a' : Fin 2 := ⟨a.val, ha⟩
        let b' : Fin 2 := ⟨b.val, hb⟩
        have hpad_a' : ∀ P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, padPOVM hA P a = P a' := fun P => by
          simp [padPOVM, ha, a']
        have hpad_b' : ∀ Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, padPOVM hB Q b = Q b' := fun Q => by
          simp [padPOVM, hb, b']
        have hmkAl_eq : ∀ a0 a1 : Fin 2,
            (mkAl a0 a1 x = a) ↔
              (if x.val = 0 then a0 = a' else if x.val = 1 then a1 = a' else (0 : Fin 2) = a') := by
          intro a0 a1; dsimp only [mkAl]; split_ifs <;> simp [Fin.ext_iff, a']
        have hmkG_eq : ∀ bAct : Fin 2,
            (mkG bAct y = b) ↔ (if y = yAct then bAct = b' else bQ y = b') := by
          intro bAct; dsimp only [mkG]; split_ifs <;> simp [Fin.ext_iff, b']
        simp_rw [hmkAl_eq, hmkG_eq, hpad_a', hpad_b']
        by_cases hy : y = yAct
        · simp only [hy, ↓reduceIte]
          by_cases hx0 : x.val = 0
          · simp only [hx0, ↓reduceIte]
            rw [Finset.sum_eq_single a']
            · simp only [↓reduceIte, mul_one]
              rw [Finset.sum_comm, Finset.sum_eq_single b']
              · simp only [↓reduceIte, mul_one, qwt]
                rw [← Finset.mul_sum, hP1_sum b']; ring
              · intro bAct _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a0 _ hne; exact Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases hx1 : x.val = 1
            · simp only [hx1, Nat.one_ne_zero, ↓reduceIte]
              rw [Finset.sum_comm, Finset.sum_eq_single a']
              · simp only [↓reduceIte, mul_one]
                rw [Finset.sum_comm, Finset.sum_eq_single b']
                · simp only [↓reduceIte, mul_one, qwt]
                  have hfac : (∑ a0 : Fin 2, 2 * bornQ (P0 a0) (Qact b') *
                    bornQ (P1 a') (Qact b')) =
                      2 * (∑ a0 : Fin 2, bornQ (P0 a0) (Qact b')) * bornQ (P1 a') (Qact b') := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                  rw [hfac, hP0_sum b']; ring
                · intro bAct _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro a1 _ hne; exact Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hx0, hx1, ↓reduceIte]
              by_cases ha0 : (0 : Fin 2) = a'
              · rw [← ha0, pDet0_zero, hQ_marg b']
                simp only [↓reduceIte, mul_one]
                have hsum_b : (∑ a0 : Fin 2, ∑ a1 : Fin 2, ∑ bAct : Fin 2,
                    qwt a0 a1 bAct * (if bAct = b' then (1 : ℝ) else 0)) =
                    ∑ a0 : Fin 2, ∑ a1 : Fin 2, qwt a0 a1 b' :=
                  Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => by simp
                rw [hsum_b]
                have hfac : (∑ a0 : Fin 2, ∑ a1 : Fin 2, qwt a0 a1 b') =
                    2 * (∑ a0 : Fin 2, bornQ (P0 a0) (Qact b')) *
                      (∑ a1 : Fin 2, bornQ (P1 a1) (Qact b')) := by
                  simp_rw [qwt, Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                rw [hfac, hP0_sum b', hP1_sum b']; norm_num
              · have ha1 : a' = 1 := by
                  have hlt := a'.isLt; have hne : a'.val ≠ 0 := fun hv => ha0 (Fin.ext hv.symm)
                  exact Fin.ext (show a'.val = 1 by omega)
                rw [ha1, pDet0_one, bornQ_zero_left]
                simp
        · simp only [hy, ↓reduceIte, det_b_eq]
          by_cases hbq : bQ y = b'
          · simp only [hbq, ↓reduceIte, mul_one]
            exact singleActive_det_y P0 P1 Qact hP0_sum hP1_sum hQ_sum_P0 hQ_sum_P1 x a'
          · simp only [hbq, ↓reduceIte, bornQ_zero_right, mul_zero, Finset.sum_const_zero]
      · have hN0 : (if y = yAct then padPOVM hB Qact b
            else if bQ y = 0 then padPOVM hB pDet0 b else padPOVM hB pDet1 b) = 0 := by
          split_ifs <;> simp [padPOVM, hb]
        rw [hN0, bornQ_zero_right]
        symm
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ =>
          Finset.sum_eq_zero fun bAct _ => ?_
        have hne : mkG bAct y ≠ b := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only [mkG] at hv
          have := bAct.isLt; have := (bQ y).isLt
          split_ifs at hv <;> dsimp only at hv <;> omega
        simp [hne]
    · have hM0 : (if x.val = 0 then padPOVM hA P0 a
          else if x.val = 1 then padPOVM hA P1 a else padPOVM hA pDet0 a) = 0 := by
        split_ifs <;> simp [padPOVM, ha]
      rw [hM0, bornQ_zero_left]
      symm
      refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ =>
        Finset.sum_eq_zero fun bAct _ => ?_
      have hne : mkAl a0 a1 x ≠ a := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [mkAl] at hv
        have := a0.isLt; have := a1.isLt
        split_ifs at hv <;> dsimp only at hv <;> omega
      simp [hne]

/-- **Case 1 of Theorem 13 (`X = 2`):** Whenever one of the two active CHSH settings
`(1, 1)` or `*` is omitted, `pQTwo` itself is local on `S = univ.erase y₀`. -/
lemma isLocalOn_pQTwo_of_mem_active {A B : ℕ} [NeZero A] (hA : 2 ≤ A) (hB : 2 ≤ B)
    {y₀ : Fin (settingBound 2 A)}
    (hy₀ : y₀ =
      equivTwo A hA (Sum.inl (⟨⟨1, by omega⟩,
      by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩,
                                         ⟨⟨1, by omega⟩,
                                           by intro h; exact absurd (congrArg Fin.val h) (by
                                           simp)⟩)) ∨
           y₀ = equivTwo A hA (Sum.inr ())) :
    IsLocalOn (Finset.univ.erase y₀) (pQTwo A B hA hB) := by
  let e := equivTwo A hA
  let a1 : PosFin A := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  let y1 : Fin (settingBound 2 A) := e (Sum.inl (a1, a1))
  let y2 : Fin (settingBound 2 A) := e (Sum.inr ())
  have hy12 : y1 ≠ y2 := by intro h; cases e.injective h
  let bQ : (Finset.univ.erase y₀) → Fin 2 := fun y =>
    match e.symm y.val with
    | Sum.inl (i, j) => if i.val.val = 1 ∧ j.val.val ≠ 1 then 1 else 0
    | Sum.inr () => 0
  have hP0_pos_B1 : ∀ a b : Fin 2, 0 ≤ bornQ (pAr a) (pB1 b) :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAr0_pB1_0]; norm_num,
        by rw [bornQ_pAr0_pB1_1]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAr1_pB1_0]; norm_num,
         by rw [bornQ_pAr1_pB1_1]; norm_num⟩⟩
  have hP1_pos_B1 : ∀ a b : Fin 2, 0 ≤ bornQ (pAc a) (pB1 b) :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAc0_pB1_0]; norm_num,
        by rw [bornQ_pAc0_pB1_1]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAc1_pB1_0]; norm_num,
         by rw [bornQ_pAc1_pB1_1]; norm_num⟩⟩
  have hP0_pos_B2 : ∀ a b : Fin 2, 0 ≤ bornQ (pAr a) (pB2 b) :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAr0_pB2_0]; norm_num,
        by rw [bornQ_pAr0_pB2_1]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAr1_pB2_0]; norm_num,
         by rw [bornQ_pAr1_pB2_1]; norm_num⟩⟩
  have hP1_pos_B2 : ∀ a b : Fin 2, 0 ≤ bornQ (pAc a) (pB2 b) :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAc0_pB2_0]; norm_num,
        by rw [bornQ_pAc0_pB2_1]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAc1_pB2_0]; norm_num,
         by rw [bornQ_pAc1_pB2_1]; norm_num⟩⟩
  rcases hy₀ with rfl | rfl
  · -- `y₀ = y1`, active setting is `y2 = *` (`pB2`)
    let yAct : Finset.univ.erase y1 := ⟨y2, Finset.mem_erase.mpr ⟨hy12.symm, Finset.mem_univ _⟩⟩
    refine isLocalOn_singleActive_twoQubit le_rfl hA hB (Finset.univ.erase y1) yAct
      pAr pAc pB2 isPOVM_pAr isPOVM_pAc isPOVM_pB2 bornQ_I_pB2_0 bornQ_I_pB2_1
      hP0_pos_B2 hP1_pos_B2 bQ (pQTwo A B hA hB) ?_
    intro a b x y
    unfold pQTwo
    congr 1
    · fin_cases x
      · simp [aliceTwo_zero]
      · simp [aliceTwo_one]
    · unfold bobTwo
      rcases (⟨(equivTwo A hA).symm y.val, rfl⟩ : ∃ s, (equivTwo A hA).symm y.val = s) with ⟨s, hs⟩
      simp only [bQ, e, hs]
      rcases s with ⟨i, j⟩ | ⟨⟩
      · have hy_ne : y ≠ yAct := fun h => by
          have : (equivTwo A hA).symm y.val = Sum.inr () :=
            by rw [congrArg Subtype.val h]; simp [yAct, y2, e]
          rw [hs] at this; cases this
        have hnot11 : ¬(i.val.val = 1 ∧ j.val.val = 1) := by
          rintro ⟨hi1, hj1⟩
          have heq : y.val = y1 := by
            have hij : (i, j) = (a1, a1) :=
              Prod.ext (Subtype.ext (Fin.ext hi1)) (Subtype.ext (Fin.ext hj1))
            rw [← e.apply_symm_apply y.val, hs, hij]
          exact (Finset.ne_of_mem_erase y.property) heq
        simp only [hy_ne, ↓reduceIte]
        by_cases hi1 : i.val.val = 1
        · have hj1 : j.val.val ≠ 1 := fun h => hnot11 ⟨hi1, h⟩
          simp [hi1, hj1, show (1 : Fin 2) ≠ 0 by decide]
        · simp [hi1]
      · have hy_eq : y = yAct := Subtype.ext (by
          have : y.val = e (Sum.inr ()) := by rw [← hs, e.apply_symm_apply]
          exact this)
        simp [hy_eq]
  · -- `y₀ = y2`, active setting is `y1 = (1, 1)` (`pB1`)
    let yAct : Finset.univ.erase y2 := ⟨y1, Finset.mem_erase.mpr ⟨hy12, Finset.mem_univ _⟩⟩
    refine isLocalOn_singleActive_twoQubit le_rfl hA hB (Finset.univ.erase y2) yAct
      pAr pAc pB1 isPOVM_pAr isPOVM_pAc isPOVM_pB1 bornQ_I_pB1_0 bornQ_I_pB1_1
      hP0_pos_B1 hP1_pos_B1 bQ (pQTwo A B hA hB) ?_
    intro a b x y
    unfold pQTwo
    congr 1
    · fin_cases x
      · simp [aliceTwo_zero]
      · simp [aliceTwo_one]
    · unfold bobTwo
      rcases (⟨(equivTwo A hA).symm y.val, rfl⟩ : ∃ s, (equivTwo A hA).symm y.val = s) with ⟨s, hs⟩
      simp only [bQ, e, hs]
      rcases s with ⟨i, j⟩ | ⟨⟩
      · by_cases h11 : i.val.val = 1 ∧ j.val.val = 1
        · have hy_eq : y = yAct := Subtype.ext (by
            have hij : (i, j) = (a1, a1) :=
              Prod.ext (Subtype.ext (Fin.ext h11.1)) (Subtype.ext (Fin.ext h11.2))
            rw [← e.apply_symm_apply y.val, hs, hij])
          simp [hy_eq, h11.1, h11.2]
        · have hy_ne : y ≠ yAct := fun h => by
            have : (equivTwo A hA).symm y.val = Sum.inl (a1, a1) :=
              by rw [congrArg Subtype.val h]; simp [yAct, y1, e]
            rw [hs] at this
            have hij := Sum.inl.inj this
            exact h11 ⟨congrArg (fun p : PosFin A × PosFin A => p.1.val.val) hij,
                       congrArg (fun p : PosFin A × PosFin A => p.2.val.val) hij⟩
          simp only [hy_ne, ↓reduceIte]
          by_cases hi1 : i.val.val = 1
          · have hj1 : j.val.val ≠ 1 := fun h => h11 ⟨hi1, h⟩
            simp [hi1, hj1, show (1 : Fin 2) ≠ 0 by decide]
          · simp [hi1]
      · exfalso
        exact (Finset.ne_of_mem_erase y.property) (by rw [← e.apply_symm_apply y.val, hs])

/-- **Theorem 13 & 14 (`K = 2` boundary) + Theorem 16(1) (`d = 2`):** For `(2, 2, B)` (`K = 2`),
`pQTwo` itself (`λ* = λ̃* = 1`, dimension `d = 2`) is local on every 1-setting subset. -/
theorem isLocalOn_pQTwo_two {B : ℕ} (hB : 2 ≤ B) (y₀ : Fin (settingBound 2 2)) :
    IsLocalOn (Finset.univ.erase y₀) (pQTwo 2 B le_rfl hB) := by
  let e := equivTwo 2 le_rfl
  apply isLocalOn_pQTwo_of_mem_active le_rfl hB
  cases hs : e.symm y₀ with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    left
    have hi1 : i.val.val = 1 := by
      have hlt := i.val.isLt; have hne : i.val.val ≠ 0 := fun hv => i.property (Fin.ext hv); omega
    have hj1 : j.val.val = 1 := by
      have hlt := j.val.isLt; have hne : j.val.val ≠ 0 := fun hv => j.property (Fin.ext hv); omega
    have hij : (i, j) = (⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩,
                         ⟨⟨1, by omega⟩,
                           by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩) :=
      Prod.ext (Subtype.ext (Fin.ext hi1)) (Subtype.ext (Fin.ext hj1))
    rw [← e.apply_symm_apply y₀, hs, hij]
  | inr u =>
    cases u
    right
    rw [← e.apply_symm_apply y₀, hs]

/-- **Case 1 of Theorem 13 (`X ≥ 3`):** Whenever one of the two active CHSH settings
`L₂` or `C₀` is omitted, `pQMulti` itself is local on `S = univ.erase y₀`. -/
lemma isLocalOn_pQMulti_of_mem_active {X A B : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B)
    {y₀ : Fin (settingBound X A)}
    (hy₀ : y₀ = equivMulti hX hA (Sum.inl ⟨2, by omega⟩) ∨
           y₀ = equivMulti hX hA (Sum.inr (zeroUncovered hX hA))) :
    IsLocalOn (Finset.univ.erase y₀) (pQMulti X A B hX hA hB) := by
  let e := equivMulti hX hA
  let y1 : Fin (settingBound X A) := e (Sum.inl ⟨2, by omega⟩)
  let y2 : Fin (settingBound X A) := e (Sum.inr (zeroUncovered hX hA))
  have hy12 : y1 ≠ y2 := by intro h; cases e.injective h
  let bQ : (Finset.univ.erase y₀) → Fin 2 := fun y =>
    match e.symm y.val with
    | Sum.inl i => if i.val = 1 then 1 else 0
    | Sum.inr _ => 0
  have hP0_pos_B1 : ∀ a b : Fin 2, 0 ≤ bornQ (pAc a) (pB1 b) :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAc0_pB1_0]; norm_num,
        by rw [bornQ_pAc0_pB1_1]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAc1_pB1_0]; norm_num,
         by rw [bornQ_pAc1_pB1_1]; norm_num⟩⟩
  have hP1_pos_B1 : ∀ a b : Fin 2, 0 ≤ bornQ (pAr a) (pB1 b) :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAr0_pB1_0]; norm_num,
        by rw [bornQ_pAr0_pB1_1]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAr1_pB1_0]; norm_num,
         by rw [bornQ_pAr1_pB1_1]; norm_num⟩⟩
  have hP0_pos_B2 : ∀ a b : Fin 2, 0 ≤ bornQ (pAc a) (pB2 b) :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAc0_pB2_0]; norm_num,
        by rw [bornQ_pAc0_pB2_1]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAc1_pB2_0]; norm_num,
         by rw [bornQ_pAc1_pB2_1]; norm_num⟩⟩
  have hP1_pos_B2 : ∀ a b : Fin 2, 0 ≤ bornQ (pAr a) (pB2 b) :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAr0_pB2_0]; norm_num,
        by rw [bornQ_pAr0_pB2_1]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by rw [bornQ_pAr1_pB2_0]; norm_num,
         by rw [bornQ_pAr1_pB2_1]; norm_num⟩⟩
  rcases hy₀ with rfl | rfl
  · let yAct : Finset.univ.erase y1 := ⟨y2, Finset.mem_erase.mpr ⟨hy12.symm, Finset.mem_univ _⟩⟩
    refine isLocalOn_singleActive_twoQubit (by omega) hA hB (Finset.univ.erase y1) yAct
      pAc pAr pB2 isPOVM_pAc isPOVM_pAr isPOVM_pB2 bornQ_I_pB2_0 bornQ_I_pB2_1
      hP0_pos_B2 hP1_pos_B2 bQ (pQMulti X A B hX hA hB) ?_
    intro a b x y
    unfold pQMulti
    congr 1
    · unfold aliceMulti; split_ifs <;> rfl
    · unfold bobMulti
      rcases (⟨(equivMulti hX hA).symm y.val, rfl⟩ : ∃ s, (equivMulti hX hA).symm y.val =
        s) with ⟨s, hs⟩
      simp only [bQ, e, hs]
      rcases s with i | u
      · have hy_ne : y ≠ yAct := fun h => by
          have : (equivMulti hX hA).symm y.val = Sum.inr (zeroUncovered hX hA) := by
            rw [congrArg Subtype.val h]; simp [yAct, y2, e]
          rw [hs] at this; cases this
        have hi2 : i.val ≠ 2 := fun hv => (Finset.ne_of_mem_erase y.property) (by
          have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hv
          rw [← e.apply_symm_apply y.val, hs, hi_eq])
        simp only [hy_ne, ↓reduceIte]
        by_cases hi1 : i.val = 1
        · simp [hi1, show (1 : Fin 2) ≠ 0 by decide]
        · simp [hi1, hi2]
      · by_cases hu : u.val = (zeroUncovered hX hA).val
        · have hy_eq : y = yAct := Subtype.ext (by
            rw [← e.apply_symm_apply y.val, hs, Subtype.ext hu])
          simp [hy_eq, hu]
        · have hy_ne : y ≠ yAct := fun h => by
            have : (equivMulti hX hA).symm y.val = Sum.inr (zeroUncovered hX hA) := by
              rw [congrArg Subtype.val h]; simp [yAct, y2, e]
            rw [hs] at this
            exact hu (congrArg Subtype.val (Sum.inr.inj this))
          simp [hy_ne, hu]
  · let yAct : Finset.univ.erase y2 := ⟨y1, Finset.mem_erase.mpr ⟨hy12, Finset.mem_univ _⟩⟩
    refine isLocalOn_singleActive_twoQubit (by omega) hA hB (Finset.univ.erase y2) yAct
      pAc pAr pB1 isPOVM_pAc isPOVM_pAr isPOVM_pB1 bornQ_I_pB1_0 bornQ_I_pB1_1
      hP0_pos_B1 hP1_pos_B1 bQ (pQMulti X A B hX hA hB) ?_
    intro a b x y
    unfold pQMulti
    congr 1
    · unfold aliceMulti; split_ifs <;> rfl
    · unfold bobMulti
      rcases (⟨(equivMulti hX hA).symm y.val, rfl⟩ : ∃ s, (equivMulti hX hA).symm y.val =
        s) with ⟨s, hs⟩
      simp only [bQ, e, hs]
      rcases s with i | u
      · by_cases hi2 : i.val = 2
        · have hy_eq : y = yAct := Subtype.ext (by
            have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hi2
            rw [← e.apply_symm_apply y.val, hs, hi_eq])
          simp [hy_eq, hi2, show (2 : ℕ) ≠ 1 by decide]
        · have hy_ne : y ≠ yAct := fun h => by
            have : (equivMulti hX hA).symm y.val = Sum.inl ⟨2, by omega⟩ := by
              rw [congrArg Subtype.val h]; simp [yAct, y1, e]
            rw [hs] at this
            exact hi2 (congrArg Fin.val (Sum.inl.inj this))
          simp only [hy_ne, ↓reduceIte]
          by_cases hi1 : i.val = 1
          · simp [hi1, show (1 : Fin 2) ≠ 0 by decide]
          · simp [hi1, hi2]
      · have hu : u.val ≠ (zeroUncovered hX hA).val := fun h =>
          (Finset.ne_of_mem_erase y.property)
            (by rw [← e.apply_symm_apply y.val, hs, Subtype.ext h])
        have hy_ne : y ≠ yAct := fun h => by
          have : (equivMulti hX hA).symm y.val = Sum.inl ⟨2, by omega⟩ := by
            rw [congrArg Subtype.val h]; simp [yAct, y1, e]
          rw [hs] at this; cases this
        simp [hy_ne, hu]

/-! #### Step 2a: Universal 8-Vertex CHSH Reduction (`eq:pQ-Delta`) -/

/-- Exact 8-vertex positive part `p_pos` of `π_S(p_Q)` given the two active CHSH settings
`y1 ≠ y2` in `S`, Alice's active strings `αRC r c`, and Bob's strategies `gQ b1 b2`. -/
noncomputable def pPosWeight {X A K B : ℕ} {S : Finset (Fin K)}
    (αRC : Fin 2 → Fin 2 → (Fin X → Fin A))
    (gQ : Fin 2 → Fin 2 → (S → Fin B)) :
    (Fin X → Fin A) → (S → Fin B) → ℝ :=
  fun α g =>
    pointMass (αRC 0 0) (gQ 1 1) (1 / 20) α g
    + pointMass (αRC 1 1) (gQ 0 0) (1 / 20) α g
    + pointMass (αRC 0 0) (gQ 0 1) (1 / 10) α g
    + pointMass (αRC 1 1) (gQ 1 0) (1 / 10) α g
    + pointMass (αRC 1 0) (gQ 1 1) (1 / 10) α g
    + pointMass (αRC 0 1) (gQ 0 0) (3 / 10) α g
    + pointMass (αRC 0 1) (gQ 0 1) (1 / 20) α g
    + pointMass (αRC 1 0) (gQ 1 0) (1 / 4) α g

lemma pPosWeight_nonneg {X A K B : ℕ} {S : Finset (Fin K)}
    (αRC : Fin 2 → Fin 2 → (Fin X → Fin A))
    (gQ : Fin 2 → Fin 2 → (S → Fin B)) (α : Fin X → Fin A) (g : S → Fin B) :
    0 ≤ pPosWeight αRC gQ α g := by
  unfold pPosWeight
  have h1 := pointMass_nonneg (α₀ := αRC 0 0) (g₀ := gQ 1 1) (c := 1 / 20) (by norm_num) α g
  have h2 := pointMass_nonneg (α₀ := αRC 1 1) (g₀ := gQ 0 0) (c := 1 / 20) (by norm_num) α g
  have h3 := pointMass_nonneg (α₀ := αRC 0 0) (g₀ := gQ 0 1) (c := 1 / 10) (by norm_num) α g
  have h4 := pointMass_nonneg (α₀ := αRC 1 1) (g₀ := gQ 1 0) (c := 1 / 10) (by norm_num) α g
  have h5 := pointMass_nonneg (α₀ := αRC 1 0) (g₀ := gQ 1 1) (c := 1 / 10) (by norm_num) α g
  have h6 := pointMass_nonneg (α₀ := αRC 0 1) (g₀ := gQ 0 0) (c := 3 / 10) (by norm_num) α g
  have h7 := pointMass_nonneg (α₀ := αRC 0 1) (g₀ := gQ 0 1) (c := 1 / 20) (by norm_num) α g
  have h8 := pointMass_nonneg (α₀ := αRC 1 0) (g₀ := gQ 1 0) (c := 1 / 4) (by norm_num) α g
  linarith

lemma sum_pPosWeight {X A K B : ℕ} {S : Finset (Fin K)}
    (αRC : Fin 2 → Fin 2 → (Fin X → Fin A))
    (gQ : Fin 2 → Fin 2 → (S → Fin B)) :
    ∑ α : Fin X → Fin A, ∑ g : S → Fin B, pPosWeight αRC gQ α g = 1 := by
  unfold pPosWeight
  simp_rw [Finset.sum_add_distrib, sum_pointMass]
  norm_num

lemma pQ_pPos_y1_r (a' b' : Fin 2) :
    bornQ (pAr a') (pB1 b') =
      (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (3 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 4 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0) :=
        by
  revert a' b'
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by rw [bornQ_pAr0_pB1_0]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [bornQ_pAr0_pB1_1]; simp only [show (0 : Fin 2) ≠ 1 by decide,
         show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num⟩,
     Fin.forall_fin_two.mpr
      ⟨by rw [bornQ_pAr1_pB1_0]; simp only [show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [bornQ_pAr1_pB1_1]; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; norm_num⟩⟩

lemma pQ_pPos_y1_c (a' b' : Fin 2) :
    bornQ (pAc a') (pB1 b') =
      (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (3 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 4 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0) :=
        by
  revert a' b'
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by rw [bornQ_pAc0_pB1_0]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [bornQ_pAc0_pB1_1]; simp only [show (0 : Fin 2) ≠ 1 by decide,
         show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num⟩,
     Fin.forall_fin_two.mpr
      ⟨by rw [bornQ_pAc1_pB1_0]; simp only [show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [bornQ_pAc1_pB1_1]; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; norm_num⟩⟩

lemma pQ_pPos_y1_d (a' b' : Fin 2) :
    bornQ (pDet0 a') (pB1 b') =
      (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (3 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 4 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0) :=
        by
  revert a' b'
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by rw [pDet0_zero, bornQ_I_pB1_0]; simp only [show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte]; norm_num,
       by rw [pDet0_zero, bornQ_I_pB1_1]; simp only [show (0 : Fin 2) ≠ 1 by decide,
         ↓reduceIte]; norm_num⟩,
     Fin.forall_fin_two.mpr
      ⟨by rw [pDet0_one, bornQ_zero_left]; simp only [show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [pDet0_one, bornQ_zero_left]; simp only [show (0 : Fin 2) ≠ 1 by decide,
         ↓reduceIte]; norm_num⟩⟩

lemma pQ_pPos_y2_r (a' b' : Fin 2) :
    bornQ (pAr a') (pB2 b') =
      ((1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (3 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 4 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)) -
      (1 / 5 : ℝ) *
        ((if (0 : Fin 2) = a' then (1 : ℝ) else 0) * (if (0 : Fin 2) = b' then (1 : ℝ) else 0) -
         (if (0 : Fin 2) = a' then (1 : ℝ) else 0) * (if (1 : Fin 2) = b' then (1 : ℝ) else 0)) :=
           by
  revert a' b'
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by rw [bornQ_pAr0_pB2_0]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [bornQ_pAr0_pB2_1]; simp only [show (0 : Fin 2) ≠ 1 by decide,
         show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num⟩,
     Fin.forall_fin_two.mpr
      ⟨by rw [bornQ_pAr1_pB2_0]; simp only [show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [bornQ_pAr1_pB2_1]; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; norm_num⟩⟩

lemma pQ_pPos_y2_c (a' b' : Fin 2) :
    bornQ (pAc a') (pB2 b') =
      ((1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (3 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 4 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)) -
      (1 / 5 : ℝ) *
        ((if (0 : Fin 2) = a' then (1 : ℝ) else 0) * (if (0 : Fin 2) = b' then (1 : ℝ) else 0) -
         (if (0 : Fin 2) = a' then (1 : ℝ) else 0) * (if (1 : Fin 2) = b' then (1 : ℝ) else 0)) :=
           by
  revert a' b'
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by rw [bornQ_pAc0_pB2_0]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [bornQ_pAc0_pB2_1]; simp only [show (0 : Fin 2) ≠ 1 by decide,
         show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num⟩,
     Fin.forall_fin_two.mpr
      ⟨by rw [bornQ_pAc1_pB2_0]; simp only [show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [bornQ_pAc1_pB2_1]; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; norm_num⟩⟩

lemma pQ_pPos_y2_d (a' b' : Fin 2) :
    bornQ (pDet0 a') (pB2 b') =
      ((1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (3 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)
      + (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (1 : Fin 2) = b' then 1 else 0)
      + (1 / 4 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) * (if (0 : Fin 2) = b' then 1 else 0)) -
      (1 / 5 : ℝ) *
        ((if (0 : Fin 2) = a' then (1 : ℝ) else 0) * (if (0 : Fin 2) = b' then (1 : ℝ) else 0) -
         (if (0 : Fin 2) = a' then (1 : ℝ) else 0) * (if (1 : Fin 2) = b' then (1 : ℝ) else 0)) :=
           by
  revert a' b'
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by rw [pDet0_zero, bornQ_I_pB2_0]; simp only [show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte]; norm_num,
       by rw [pDet0_zero, bornQ_I_pB2_1]; simp only [show (0 : Fin 2) ≠ 1 by decide,
         ↓reduceIte]; norm_num⟩,
     Fin.forall_fin_two.mpr
      ⟨by rw [pDet0_one, bornQ_zero_left]; simp only [show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
       by rw [pDet0_one, bornQ_zero_left]; simp only [show (0 : Fin 2) ≠ 1 by decide,
         ↓reduceIte]; norm_num⟩⟩

lemma pQ_pPos_det_r (a' : Fin 2) :
    bornQ (pAr a') 1 =
      (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 20 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0)
      + (1 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0)
      + (3 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 4 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0) := by
  revert a'
  exact Fin.forall_fin_two.mpr
    ⟨by rw [bornQ_pAr0_I]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
     by rw [bornQ_pAr1_I]; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; norm_num⟩

lemma pQ_pPos_det_c (a' : Fin 2) :
    bornQ (pAc a') 1 =
      (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 20 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (3 / 10 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0)
      + (1 / 20 : ℝ) * (if (1 : Fin 2) = a' then 1 else 0)
      + (1 / 4 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) := by
  revert a'
  exact Fin.forall_fin_two.mpr
    ⟨by rw [bornQ_pAc0_I]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num,
     by rw [bornQ_pAc1_I]; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; norm_num⟩

lemma pQ_pPos_det_d (a' : Fin 2) :
    bornQ (pDet0 a') 1 =
      (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (3 / 10 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 20 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0)
      + (1 / 4 : ℝ) * (if (0 : Fin 2) = a' then 1 else 0) := by
  revert a'
  exact Fin.forall_fin_two.mpr
    ⟨by rw [pDet0_zero, bornQ_I_I]; simp only [↓reduceIte]; norm_num,
     by rw [pDet0_one, bornQ_zero_left]; simp only [show (0 : Fin 2) ≠ 1 by decide,
       ↓reduceIte]; norm_num⟩

/-- **Step 2a (`eq:pQ-Delta`, universal):** Exact entrywise identity
`p_Q = p_pos - (1 / 5) * (δ(α₀₀, 0) - δ(α₀₀, 0^{y₂ ↦ 1}))` on `S`, valid for BOTH `pQTwo`
(`X = 2`) and `pQMulti` (`X ≥ 3`) simultaneously. -/
lemma pQ_eq_pPos_sub_delta {X A K B : ℕ} [NeZero A] [NeZero B]
    (hA : 2 ≤ A) (hB : 2 ≤ B) (S : Finset (Fin K))
    (xR xC : Fin X) (hxRC : xR ≠ xC)
    (y1 y2 : S) (hy12 : y1 ≠ y2)
    (bQ : S → Fin 2)
    (p : Behavior X A K B)
    (hp : ∀ a b x (y : S), p a b x y.val =
      bornQ
        (if x = xR then padPOVM hA pAr a else if x =
          xC then padPOVM hA pAc a else padPOVM hA pDet0 a)
        (if y = y1 then padPOVM hB pB1 b
         else if y = y2 then padPOVM hB pB2 b
         else if bQ y = 0 then padPOVM hB pDet0 b else padPOVM hB pDet1 b)) :
    let αRC : Fin 2 → Fin 2 → (Fin X → Fin A) := fun r c x =>
      if x = xR then ⟨r.val, by omega⟩ else if x = xC then ⟨c.val, by omega⟩ else 0
    let gQ : Fin 2 → Fin 2 → (S → Fin B) := fun b1 b2 y =>
      if y = y1 then ⟨b1.val, by omega⟩
      else if y = y2 then ⟨b2.val, by omega⟩
      else ⟨(bQ y).val, by omega⟩
    let gZero : S → Fin B := fun _ => 0
    let gY2One : S → Fin B := Function.update gZero y2 ⟨1, by omega⟩
    ∀ a b x (y : S),
      p a b x y.val =
        (∑ α : Fin X → Fin A, ∑ g : S → Fin B,
          pPosWeight αRC gQ α g * (if α x = a then (1 : ℝ) else 0) *
            (if g y = b then (1 : ℝ) else 0)) -
        (1 / 5 : ℝ) *
          ((if (0 : Fin A) = a then (1 : ℝ) else 0) * (if gZero y = b then (1 : ℝ) else 0) -
           (if (0 : Fin A) = a then (1 : ℝ) else 0) * (if gY2One y = b then (1 : ℝ) else 0)) := by
  intro αRC gQ gZero gY2One a b x y
  rw [hp a b x y]
  -- Expand the 8-term `pPosWeight` sum via `eval_pointMass`
  have hpos_eval :
      (∑ α : Fin X → Fin A, ∑ g : S → Fin B,
        pPosWeight αRC gQ α g * (if α x = a then (1 : ℝ) else 0) *
          (if g y = b then (1 : ℝ) else 0)) =
      (1 / 20 : ℝ) * (if αRC 0 0 x = a then 1 else 0) * (if gQ 1 1 y = b then 1 else 0)
      + (1 / 20 : ℝ) * (if αRC 1 1 x = a then 1 else 0) * (if gQ 0 0 y = b then 1 else 0)
      + (1 / 10 : ℝ) * (if αRC 0 0 x = a then 1 else 0) * (if gQ 0 1 y = b then 1 else 0)
      + (1 / 10 : ℝ) * (if αRC 1 1 x = a then 1 else 0) * (if gQ 1 0 y = b then 1 else 0)
      + (1 / 10 : ℝ) * (if αRC 1 0 x = a then 1 else 0) * (if gQ 1 1 y = b then 1 else 0)
      + (3 / 10 : ℝ) * (if αRC 0 1 x = a then 1 else 0) * (if gQ 0 0 y = b then 1 else 0)
      + (1 / 20 : ℝ) * (if αRC 0 1 x = a then 1 else 0) * (if gQ 0 1 y = b then 1 else 0)
      + (1 / 4 : ℝ) * (if αRC 1 0 x = a then 1 else 0) * (if gQ 1 0 y = b then 1 else 0) := by
    unfold pPosWeight
    simp_rw [add_mul, Finset.sum_add_distrib, eval_pointMass]
  rw [hpos_eval]
  by_cases ha : a.val < 2
  · by_cases hb : b.val < 2
    · let a' : Fin 2 := ⟨a.val, ha⟩
      let b' : Fin 2 := ⟨b.val, hb⟩
      have hpad_a' : ∀ P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, padPOVM hA P a = P a' := fun P => by
        simp [padPOVM, ha, a']
      have hpad_b' : ∀ Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, padPOVM hB Q b = Q b' := fun Q => by
        simp [padPOVM, hb, b']
      have ha0_iff : ((0 : Fin A) = a) ↔ (0 : Fin 2) = a' := by simp [Fin.ext_iff, a']
      have hb0_iff : ((0 : Fin B) = b) ↔ (0 : Fin 2) = b' := by simp [Fin.ext_iff, b']
      have hb1_iff : ((⟨1, by omega⟩ : Fin B) = b) ↔ (1 : Fin 2) = b' := by simp [Fin.ext_iff, b']
      have hα_iff : ∀ r c : Fin 2,
          (αRC r c x = a) ↔
            (if x = xR then r = a' else if x = xC then c = a' else (0 : Fin 2) = a') := by
        intro r c; dsimp only [αRC]; split_ifs <;> simp [Fin.ext_iff, a']
      have hg_iff : ∀ b1 b2 : Fin 2,
          (gQ b1 b2 y = b) ↔ (if y = y1 then b1 = b' else if y = y2 then b2 = b' else bQ y = b') :=
            by
        intro b1 b2; dsimp only [gQ]; split_ifs <;> simp [Fin.ext_iff, b']
      simp_rw [hpad_a', hpad_b', hα_iff, hg_iff, ha0_iff]
      -- Simplify `gZero y = b` and `gY2One y = b`
      have hg0_eq : (gZero y = b) ↔ (0 : Fin 2) = b' := hb0_iff
      have hg2_eq : (gY2One y = b) ↔ (if y = y2 then (1 : Fin 2) = b' else (0 : Fin 2) = b') := by
        dsimp only [gY2One]
        by_cases hy2 : y = y2
        · subst hy2; simp [hb1_iff]
        · simp [hy2, gZero, hb0_iff]
      simp_rw [hg0_eq, hg2_eq]
      -- Now split the 3 Bob setting types (`y1`, `y2`, deterministic `bQ y`) and 3 Alice setting
      -- types (`xR`, `xC`, `pDet0`)
      by_cases hy1 : y = y1
      · simp only [hy1, hy12, ↓reduceIte, sub_self, mul_zero, sub_zero]
        by_cases hxR : x = xR
        · simp only [hxR, ↓reduceIte]
          exact pQ_pPos_y1_r a' b'
        · by_cases hxC : x = xC
          · simp only [hxC, hxRC.symm, ↓reduceIte]
            exact pQ_pPos_y1_c a' b'
          · simp only [hxR, hxC, ↓reduceIte]
            exact pQ_pPos_y1_d a' b'
      · by_cases hy2 : y = y2
        · simp only [hy2, hy12.symm, ↓reduceIte]
          by_cases hxR : x = xR
          · simp only [hxR, ↓reduceIte]
            exact pQ_pPos_y2_r a' b'
          · by_cases hxC : x = xC
            · simp only [hxC, hxRC.symm, ↓reduceIte]
              exact pQ_pPos_y2_c a' b'
            · simp only [hxR, hxC, ↓reduceIte]
              exact pQ_pPos_y2_d a' b'
        · -- Deterministic Bob setting `y ∉ {y1, y2}`
          simp only [hy1, hy2, ↓reduceIte, sub_self, mul_zero, sub_zero, det_b_eq]
          by_cases hbq : bQ y = b'
          · simp only [hbq, ↓reduceIte, mul_one]
            by_cases hxR : x = xR
            · simp only [hxR, ↓reduceIte]
              exact pQ_pPos_det_r a'
            · by_cases hxC : x = xC
              · simp only [hxC, hxRC.symm, ↓reduceIte]
                exact pQ_pPos_det_c a'
              · simp only [hxR, hxC, ↓reduceIte]
                exact pQ_pPos_det_d a'
          · simp only [hbq, ↓reduceIte, bornQ_zero_right, mul_zero, add_zero]
    · -- `b.1 ≥ 2`: both sides vanish
      have hN0 : (if y = y1 then padPOVM hB pB1 b
          else if y = y2 then padPOVM hB pB2 b
          else if bQ y = 0 then padPOVM hB pDet0 b else padPOVM hB pDet1 b) = 0 := by
        split_ifs <;> simp [padPOVM, hb]
      rw [hN0, bornQ_zero_right]
      have hg_ne : ∀ b1 b2 : Fin 2, gQ b1 b2 y ≠ b := fun b1 b2 h => by
        have hv := congrArg Fin.val h; dsimp only [gQ] at hv
        have := b1.isLt; have := b2.isLt; have := (bQ y).isLt
        split_ifs at hv <;> dsimp only at hv <;> omega
      have hg0_ne : gZero y ≠ b := fun h => by
        have hv := congrArg Fin.val h; simp only [gZero, Fin.val_zero] at hv; omega
      have hg2_ne : gY2One y ≠ b := fun h => by
        by_cases hy2 : y = y2
        · subst hy2
          simp only [gY2One, Function.update_self] at h
          have hv : 1 = b.val := congrArg Fin.val h; omega
        · simp only [gY2One, Function.update_of_ne hy2, gZero] at h
          have hv := congrArg Fin.val h; rw [Fin.val_zero] at hv; omega
      simp [hg_ne, hg0_ne, hg2_ne]
  · -- `a.1 ≥ 2`: both sides vanish
    have hM0 : (if x = xR then padPOVM hA pAr a
        else if x = xC then padPOVM hA pAc a else padPOVM hA pDet0 a) = 0 := by
      split_ifs <;> simp [padPOVM, ha]
    rw [hM0, bornQ_zero_left]
    have hα_ne : ∀ r c : Fin 2, αRC r c x ≠ a := fun r c h => by
      have hv := congrArg Fin.val h; dsimp only [αRC] at hv
      have := r.isLt; have := c.isLt
      split_ifs at hv
      · dsimp only at hv; omega
      · dsimp only at hv; omega
      · rw [Fin.val_zero] at hv; omega
    have h0_ne : (0 : Fin A) ≠ a := fun h => by
      have hv := congrArg Fin.val h; rw [Fin.val_zero] at hv; omega
    simp [hα_ne, h0_ne]


end SharpBell

end

end Papers.bell_setting_bound
