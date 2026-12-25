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

public import Papers.bell_setting_bound.Main

/-!
# StrengtheningVisibility1

Part of the Lean 4 formalization of `other/bell-setting-bound` (Hexagon `2612.03323v1`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! ### Section 1: Completion of Lemma 3 (`K = 2` iff `X = A = 2`, else `K ≥ 5`) -/

lemma mul_sub_one_add_five_le_pow_of_three_le {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    X * (A - 1) + 5 ≤ A ^ X := by
  induction X, hX using Nat.le_induction with
  | base =>
    have h1 : 1 ≤ A := by omega
    have h2 : 2 ≤ A := hA
    have hid : (A - 2) * (A ^ 2 + 2 * A + 1) + 3 * (A - 1) + 5 = A ^ 3 := by
      zify [h1, h2]
      ring
    omega
  | succ k hk ih =>
    rw [pow_succ']
    have hstep1 : A * (k * (A - 1) + 5) ≤ A * A ^ k := Nat.mul_le_mul_left A ih
    have hmul : 2 * (k * (A - 1) + 5) ≤ A * (k * (A - 1) + 5) :=
      Nat.mul_le_mul_right _ hA
    have hk1 : (k + 1) * (A - 1) + 5 ≤ 2 * (k * (A - 1) + 5) := by
      have h3 : 3 * (A - 1) ≤ k * (A - 1) := Nat.mul_le_mul_right (A - 1) hk
      rw [add_mul, one_mul]
      omega
    exact le_trans (le_trans hk1 hmul) hstep1

/-- **Lemma 3 (second part):** Whenever `X, A ≥ 2` and `(X, A) ≠ (2, 2)`, we have `K(X, A) ≥ 5`. -/
theorem settingBound_ge_five {X A : ℕ} (hX : 2 ≤ X) (hA : 2 ≤ A) (hne : ¬(X = 2 ∧ A = 2)) :
    5 ≤ settingBound X A := by
  unfold settingBound
  by_cases hX2 : X = 2
  · subst hX2
    have hA3 : 3 ≤ A := by omega
    have h1 : 1 ≤ A := by omega
    have hid : (A - 1) * (A - 1) + 2 * (A - 1) + 1 = A ^ 2 := by
      zify [h1]
      ring
    have hsq : 4 ≤ (A - 1) * (A - 1) := by
      have h2 : 2 ≤ A - 1 := by omega
      exact Nat.mul_le_mul h2 h2
    omega
  · have hX3 : 3 ≤ X := by omega
    have h := mul_sub_one_add_five_le_pow_of_three_le hX3 hA
    omega

/-- **Lemma 3 (iff):** For `X, A ≥ 2`, `settingBound X A = 2` iff `X = 2 ∧ A = 2`. -/
theorem settingBound_eq_two_iff {X A : ℕ} (hX : 2 ≤ X) (hA : 2 ≤ A) :
    settingBound X A = 2 ↔ X = 2 ∧ A = 2 := by
  constructor
  · intro h
    by_contra hne
    have h5 := settingBound_ge_five hX hA hne
    omega
  · rintro ⟨rfl, rfl⟩
    decide

/-! ### Section 2: Closed-Form Optimal Visibilities, Monotonicity, and Table 1 Benchmarks -/

/-- Exact closed-form optimal visibility `λ*(X, A, B)` along `(1 - λ) p° + λ p_Q` (Theorem 13). -/
noncomputable def optVis (X A B : ℕ) : ℝ :=
  if X = 2 ∧ A = 2 then 1 else 5 / (5 + ((A ^ X * B : ℕ) : ℝ))

/-- Exact closed-form `B`-independent optimal visibility `λ̃*(X, A)` along
`(1 - λ) p̃° + λ p_Q` (Theorem 14). -/
noncomputable def optVisBalanced (X A : ℕ) : ℝ :=
  if X = 2 ∧ A = 2 then 1 else 5 / (5 + 2 * ((A ^ X : ℕ) : ℝ))

/-- Convex mixture `(1 - λ) p₁ + λ p₂` of two behaviors. -/
def mixBehavior {X A Y B : ℕ} (p₁ p₂ : Behavior X A Y B) (lam : ℝ) : Behavior X A Y B :=
  fun a b x y => (1 - lam) * p₁ a b x y + lam * p₂ a b x y

lemma optVis_of_ne {X A B : ℕ} (hne : ¬(X = 2 ∧ A = 2)) :
    optVis X A B = 5 / (5 + ((A ^ X * B : ℕ) : ℝ)) := by
  simp only [optVis, hne, ↓reduceIte]

lemma optVisBalanced_of_ne {X A : ℕ} (hne : ¬(X = 2 ∧ A = 2)) :
    optVisBalanced X A = 5 / (5 + 2 * ((A ^ X : ℕ) : ℝ)) := by
  simp only [optVisBalanced, hne, ↓reduceIte]

lemma optVis_pos (X A B : ℕ) : 0 < optVis X A B := by
  unfold optVis
  split_ifs
  · norm_num
  · apply div_pos (by norm_num)
    have hnn : (0 : ℝ) ≤ ((A ^ X * B : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

lemma optVis_le_one (X A B : ℕ) : optVis X A B ≤ 1 := by
  unfold optVis
  split_ifs
  · exact le_rfl
  · have hnn : (0 : ℝ) ≤ ((A ^ X * B : ℕ) : ℝ) := Nat.cast_nonneg _
    have hden : 0 < 5 + ((A ^ X * B : ℕ) : ℝ) := by linarith
    rw [div_le_one₀ hden]
    linarith

lemma optVisBalanced_pos (X A : ℕ) : 0 < optVisBalanced X A := by
  unfold optVisBalanced
  split_ifs
  · norm_num
  · apply div_pos (by norm_num)
    have hnn : (0 : ℝ) ≤ ((A ^ X : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

lemma optVisBalanced_le_one (X A : ℕ) : optVisBalanced X A ≤ 1 := by
  unfold optVisBalanced
  split_ifs
  · exact le_rfl
  · have hnn : (0 : ℝ) ≤ ((A ^ X : ℕ) : ℝ) := Nat.cast_nonneg _
    have hden : 0 < 5 + 2 * ((A ^ X : ℕ) : ℝ) := by linarith
    rw [div_le_one₀ hden]
    linarith

lemma optVis_eq_optVisBalanced_of_B_two (X A : ℕ) :
    optVis X A 2 = optVisBalanced X A := by
  unfold optVis optVisBalanced
  split_ifs
  · rfl
  · push_cast
    ring

lemma optVis_le_optVisBalanced {X A B : ℕ} (hB : 2 ≤ B) :
    optVis X A B ≤ optVisBalanced X A := by
  unfold optVis optVisBalanced
  split_ifs
  · exact le_rfl
  · have hnn : (0 : ℝ) ≤ ((A ^ X : ℕ) : ℝ) := Nat.cast_nonneg _
    have hden : 0 < 5 + 2 * ((A ^ X : ℕ) : ℝ) := by linarith
    have hle_nat : 2 * A ^ X ≤ A ^ X * B := by
      rw [mul_comm 2 (A ^ X)]
      exact Nat.mul_le_mul_left (A ^ X) hB
    have hle_real : 5 + 2 * ((A ^ X : ℕ) : ℝ) ≤ 5 + ((A ^ X * B : ℕ) : ℝ) := by
      have hcast : ((2 * A ^ X : ℕ) : ℝ) ≤ ((A ^ X * B : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      push_cast at hcast ⊢
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) hden hle_real

lemma optVis_lt_optVisBalanced_of_three_le_B {X A B : ℕ}
    (hA : 2 ≤ A) (hB : 3 ≤ B) (hne : ¬(X = 2 ∧ A = 2)) :
    optVis X A B < optVisBalanced X A := by
  rw [optVis_of_ne hne, optVisBalanced_of_ne hne]
  have hAX_pos : 0 < A ^ X := Nat.pow_pos (by omega)
  have hnn : (0 : ℝ) ≤ ((A ^ X : ℕ) : ℝ) := Nat.cast_nonneg _
  have hden : 0 < 5 + 2 * ((A ^ X : ℕ) : ℝ) := by linarith
  have hlt_nat : 2 * A ^ X < A ^ X * B := by
    rw [mul_comm 2 (A ^ X)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hAX_pos
  have hlt_real : 5 + 2 * ((A ^ X : ℕ) : ℝ) < 5 + ((A ^ X * B : ℕ) : ℝ) := by
    have hcast : ((2 * A ^ X : ℕ) : ℝ) < ((A ^ X * B : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_nat
    push_cast at hcast ⊢
    linarith
  exact div_lt_div_of_pos_left (by norm_num) hden hlt_real

lemma optVis_antitone_B {X A B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    optVis X A B₂ ≤ optVis X A B₁ := by
  unfold optVis
  split_ifs
  · exact le_rfl
  · have hden : 0 < 5 + ((A ^ X * B₁ : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((A ^ X * B₁ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hle : 5 + ((A ^ X * B₁ : ℕ) : ℝ) ≤ 5 + ((A ^ X * B₂ : ℕ) : ℝ) := by
      have : ((A ^ X * B₁ : ℕ) : ℝ) ≤ ((A ^ X * B₂ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_left (A ^ X) hB)
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) hden hle

/-- Antitonicity of `optVis` in `A` on the Bell-scenario domain `2 ≤ A₁ ≤ A₂`. -/
lemma optVis_antitone_A_of_two_le {X A₁ A₂ B : ℕ} (hA₁ : 2 ≤ A₁) (hA : A₁ ≤ A₂) :
    optVis X A₂ B ≤ optVis X A₁ B := by
  by_cases h1 : X = 2 ∧ A₁ = 2
  · rw [show optVis X A₁ B = 1 by simp only [optVis, h1, and_self, ↓reduceIte]]
    exact optVis_le_one X A₂ B
  · have h2 : ¬(X = 2 ∧ A₂ = 2) := by
      rintro ⟨hX2, hA2⟩
      exact h1 ⟨hX2, by omega⟩
    rw [optVis_of_ne h1, optVis_of_ne h2]
    have hden : 0 < 5 + ((A₁ ^ X * B : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((A₁ ^ X * B : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow : A₁ ^ X ≤ A₂ ^ X := pow_le_pow_left hA X
    have hle : 5 + ((A₁ ^ X * B : ℕ) : ℝ) ≤ 5 + ((A₂ ^ X * B : ℕ) : ℝ) := by
      have : ((A₁ ^ X * B : ℕ) : ℝ) ≤ ((A₂ ^ X * B : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_right B hpow)
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) hden hle

/-- Antitonicity of `optVis` in `X` on the Bell-scenario domain `2 ≤ X₁ ≤ X₂`, `2 ≤ A`. -/
lemma optVis_antitone_X_of_two_le {X₁ X₂ A B : ℕ} (hX₁ : 2 ≤ X₁) (hX : X₁ ≤ X₂) (hA : 2 ≤ A) :
    optVis X₂ A B ≤ optVis X₁ A B := by
  by_cases h1 : X₁ = 2 ∧ A = 2
  · rw [show optVis X₁ A B = 1 by simp only [optVis, h1, and_self, ↓reduceIte]]
    exact optVis_le_one X₂ A B
  · have h2 : ¬(X₂ = 2 ∧ A = 2) := by
      rintro ⟨hX2, hA2⟩
      exact h1 ⟨by omega, hA2⟩
    rw [optVis_of_ne h1, optVis_of_ne h2]
    have hden : 0 < 5 + ((A ^ X₁ * B : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((A ^ X₁ * B : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow : A ^ X₁ ≤ A ^ X₂ := pow_le_pow_right (by omega) hX
    have hle : 5 + ((A ^ X₁ * B : ℕ) : ℝ) ≤ 5 + ((A ^ X₂ * B : ℕ) : ℝ) := by
      have : ((A ^ X₁ * B : ℕ) : ℝ) ≤ ((A ^ X₂ * B : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_right B hpow)
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) hden hle

/-- Antitonicity of `optVisBalanced` in `A` on `2 ≤ A₁ ≤ A₂`. -/
lemma optVisBalanced_antitone_A_of_two_le {X A₁ A₂ : ℕ} (hA₁ : 2 ≤ A₁) (hA : A₁ ≤ A₂) :
    optVisBalanced X A₂ ≤ optVisBalanced X A₁ := by
  rw [← optVis_eq_optVisBalanced_of_B_two, ← optVis_eq_optVisBalanced_of_B_two]
  exact optVis_antitone_A_of_two_le hA₁ hA

/-- Antitonicity of `optVisBalanced` in `X` on `2 ≤ X₁ ≤ X₂`, `2 ≤ A`. -/
lemma optVisBalanced_antitone_X_of_two_le {X₁ X₂ A : ℕ} (hX₁ : 2 ≤ X₁) (hX : X₁ ≤ X₂) (hA : 2 ≤ A) :
    optVisBalanced X₂ A ≤ optVisBalanced X₁ A := by
  rw [← optVis_eq_optVisBalanced_of_B_two, ← optVis_eq_optVisBalanced_of_B_two]
  exact optVis_antitone_X_of_two_le hX₁ hX hA

/-! #### Exact Table-1 Benchmark Evaluations (the paper, Table 1) -/

lemma optVis_2_2_2 : optVis 2 2 2 = 1 := by simp only [optVis, and_self, ↓reduceIte]
lemma optVis_2_2_3 : optVis 2 2 3 = 1 := by simp only [optVis, and_self, ↓reduceIte]
lemma optVis_2_3_2 : optVis 2 3 2 = 5 / 23 := by simp only [optVis]; norm_num
lemma optVis_2_3_3 : optVis 2 3 3 = 5 / 32 := by simp only [optVis]; norm_num
lemma optVis_2_4_2 : optVis 2 4 2 = 5 / 37 := by simp only [optVis]; norm_num
lemma optVis_3_2_2 : optVis 3 2 2 = 5 / 21 := by simp only [optVis]; norm_num
lemma optVis_3_2_3 : optVis 3 2 3 = 5 / 29 := by simp only [optVis]; norm_num
lemma optVis_3_3_2 : optVis 3 3 2 = 5 / 59 := by simp only [optVis]; norm_num
lemma optVis_4_2_2 : optVis 4 2 2 = 5 / 37 := by simp only [optVis]; norm_num

lemma optVisBalanced_2_2 : optVisBalanced 2 2 = 1 := by
  simp only [optVisBalanced, and_self, ↓reduceIte]
lemma optVisBalanced_2_3 : optVisBalanced 2 3 = 5 / 23 := by simp only [optVisBalanced]; norm_num
lemma optVisBalanced_2_4 : optVisBalanced 2 4 = 5 / 37 := by simp only [optVisBalanced]; norm_num
lemma optVisBalanced_3_2 : optVisBalanced 3 2 = 5 / 21 := by simp only [optVisBalanced]; norm_num
lemma optVisBalanced_3_3 : optVisBalanced 3 3 = 5 / 59 := by simp only [optVisBalanced]; norm_num
lemma optVisBalanced_4_2 : optVisBalanced 4 2 = 5 / 37 := by simp only [optVisBalanced]; norm_num

/-- Exact Bell value along any facet-to-CHSH segment: `F̃((1 - λ) p₀ + λ p_Q) = -λ / 5`. -/
lemma evalBell_mixBehavior_of_facet_and_chsh {X A K B : ℕ}
    [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) {p₀ pQ : Behavior X A K B}
    (hp₀ : evalBell F p₀ = 0) (hpQ : evalBell F pQ = -(1 : ℝ) / 5) (lam : ℝ) :
    evalBell F (mixBehavior p₀ pQ lam) = -lam / 5 := by
  unfold mixBehavior
  rw [evalBell_convexComb, hp₀, hpQ]
  ring

/-! ### Section 3: Generalized Support Centroid & Binary-Balanced Centroid (Theorem 14) -/

/-- Generalized diagonal centroid supported uniformly on a finite set `Ω ⊆ (Fin X → Fin A)`
with conditional Bob response `R : Fin K → (Fin X → Fin A) → Fin B → ℝ`. -/
noncomputable def pDiagSupport {X A K B : ℕ}
    (Ω : Finset (Fin X → Fin A))
    (R : Fin K → (Fin X → Fin A) → Fin B → ℝ) : Behavior X A K B :=
  fun a b x y =>
    (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, (if α x = a then (1 : ℝ) else 0) * R y α b

/-- `pCirc` coincides with `pDiagSupport Finset.univ (respR F)`. -/
lemma pCirc_eq_pDiagSupport {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) :
    pCirc (B := B) F = pDiagSupport Finset.univ (respR (B := B) F) := by
  ext a b x y
  simp only [pCirc, pDiagSupport, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Binary-balanced minimizing response `R̃_y(b | α)` (Theorem 14). -/
noncomputable def respRBalanced {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (y : Fin K) (α : Fin X → Fin A) (b : Fin B) : ℝ :=
  if 0 < F.ell y α then (if b = 0 then 1 else 0)
  else if F.ell y α < 0 then (if b ≠ 0 then ((B - 1 : ℕ) : ℝ)⁻¹ else 0)
  else (if b = 0 then (1 : ℝ) / 2 else (2 * ((B - 1 : ℕ) : ℝ))⁻¹)

/-- Binary-balanced relative-interior facet centroid `p̃°` (Theorem 14). -/
noncomputable def pCircBalanced {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) : Behavior X A K B :=
  pDiagSupport Finset.univ (respRBalanced (B := B) F)

lemma respRBalanced_nonneg {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (y : Fin K) (α : Fin X → Fin A) (b : Fin B) :
    0 ≤ respRBalanced (B := B) F y α b := by
  unfold respRBalanced
  split_ifs
  · norm_num
  · exact le_rfl
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl
  · norm_num
  · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

lemma sum_respRBalanced {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) (y : Fin K) (α : Fin X → Fin A) :
    ∑ b : Fin B, respRBalanced (B := B) F y α b = 1 := by
  have hB1_ne : ((B - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_fin_eq_zero_add_pos]
  unfold respRBalanced
  by_cases hpos : 0 < F.ell y α
  · simp only [hpos, ↓reduceIte]
    have hrest : (∑ b : PosFin B, if b.val = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => ite_eq_right b.property
    rw [hrest, add_zero]
  · by_cases hneg : F.ell y α < 0
    · simp only [hpos, hneg, ↓reduceIte, ne_eq, not_true_eq_false, zero_add]
      have hrest : (∑ b : PosFin B, if b.val ≠ 0 then ((B - 1 : ℕ) : ℝ)⁻¹ else 0) =
          ((B - 1 : ℕ) : ℝ) * ((B - 1 : ℕ) : ℝ)⁻¹ := by
        have hall : ∀ b : PosFin B,
            (if b.val ≠ 0 then ((B - 1 : ℕ) : ℝ)⁻¹ else 0) = ((B - 1 : ℕ) : ℝ)⁻¹ :=
          fun b => ite_eq_left b.property
        rw [Finset.sum_congr rfl fun b _ => hall b, Finset.sum_const, Finset.card_univ,
            card_posFin, nsmul_eq_mul]
      rw [hrest, mul_inv_cancel₀ hB1_ne]
    · simp only [hpos, hneg, ↓reduceIte]
      have hrest : (∑ b : PosFin B,
          if b.val = 0 then (1 : ℝ) / 2 else (2 * ((B - 1 : ℕ) : ℝ))⁻¹) =
          ((B - 1 : ℕ) : ℝ) * (2 * ((B - 1 : ℕ) : ℝ))⁻¹ := by
        have hall : ∀ b : PosFin B,
            (if b.val = 0 then (1 : ℝ) / 2 else (2 * ((B - 1 : ℕ) : ℝ))⁻¹) =
            (2 * ((B - 1 : ℕ) : ℝ))⁻¹ :=
          fun b => ite_eq_right b.property
        rw [Finset.sum_congr rfl fun b _ => hall b, Finset.sum_const, Finset.card_univ,
            card_posFin, nsmul_eq_mul]
      rw [hrest, mul_inv]
      have hcalc : ((B - 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ * ((B - 1 : ℕ) : ℝ)⁻¹) = (1 : ℝ) / 2 := by
        rw [mul_left_comm, mul_inv_cancel₀ hB1_ne, mul_one]
        norm_num
      rw [hcalc]
      norm_num

lemma sum_pos_respRBalanced_mul_ell {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) (y : Fin K) (α : Fin X → Fin A) :
    (∑ b : PosFin B, respRBalanced (B := B) F y α b.val) * F.ell y α = min 0 (F.ell y α) := by
  have hB1_ne : ((B - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold respRBalanced
  by_cases hpos : 0 < F.ell y α
  · simp only [hpos, ↓reduceIte]
    have h0 : (∑ b : PosFin B, if b.val = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => ite_eq_right b.property
    rw [h0, zero_mul, min_eq_left (le_of_lt hpos)]
  · by_cases hneg : F.ell y α < 0
    · simp only [hpos, hneg, ↓reduceIte]
      have h1 : (∑ b : PosFin B, if b.val ≠ 0 then ((B - 1 : ℕ) : ℝ)⁻¹ else 0) = 1 := by
        have hall : ∀ b : PosFin B,
            (if b.val ≠ 0 then ((B - 1 : ℕ) : ℝ)⁻¹ else 0) = ((B - 1 : ℕ) : ℝ)⁻¹ :=
          fun b => ite_eq_left b.property
        rw [Finset.sum_congr rfl fun b _ => hall b, Finset.sum_const, Finset.card_univ,
            card_posFin, nsmul_eq_mul, mul_inv_cancel₀ hB1_ne]
      rw [h1, one_mul, min_eq_right (le_of_lt hneg)]
    · have hzero : F.ell y α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      rw [hzero, mul_zero, min_self]

lemma respR_zero_of_ell_eq_zero {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (y : Fin K) (α : Fin X → Fin A) (h0 : F.ell y α = 0) :
    respR (B := B) F y α 0 = (B : ℝ)⁻¹ := by
  classical
  have hmin : minSet (B := B) F y α = Finset.univ := by
    ext b
    simp [mem_minSet_iff, h0]
  unfold respR
  rw [hmin]
  simp [Finset.card_univ, Fintype.card_fin]

lemma respRBalanced_zero_of_ell_eq_zero {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (y : Fin K) (α : Fin X → Fin A) (h0 : F.ell y α = 0) :
    respRBalanced (B := B) F y α 0 = (1 : ℝ) / 2 := by
  unfold respRBalanced
  rw [h0]
  simp

/-- Any generalized diagonal centroid `pDiagSupport Ω R` with nonempty `Ω` and normalized
nonnegative response `R` is finite-dimensional quantum in dimension `d_A = d_B = Ω.card`. -/
lemma isQuantum_pDiagSupport {X A K B : ℕ}
    {Ω : Finset (Fin X → Fin A)} (hΩ : Ω.Nonempty)
    {R : Fin K → (Fin X → Fin A) → Fin B → ℝ}
    (hR0 : ∀ y α b, 0 ≤ R y α b) (hR1 : ∀ y α, ∑ b : Fin B, R y α b = 1) :
    IsQuantum (pDiagSupport Ω R) := by
  have hd : 0 < Ω.card := Finset.card_pos.mpr hΩ
  refine ⟨Ω.card, Ω.card, hd, hd, ?_⟩
  let e : {α // α ∈ Ω} ≃ Fin Ω.card := Fintype.equivFinOfCardEq (Fintype.card_coe Ω)
  let ρ₀ : Matrix (Fin Ω.card × Fin Ω.card) (Fin Ω.card × Fin Ω.card) ℂ :=
    Matrix.diagonal fun p => if p.1 = p.2 then ((Ω.card : ℝ)⁻¹ : ℂ) else 0
  let M₀ : Fin X → Fin A → Matrix (Fin Ω.card) (Fin Ω.card) ℂ :=
    fun x a => Matrix.diagonal fun i => if (e.symm i).val x = a then 1 else 0
  let N₀ : Fin K → Fin B → Matrix (Fin Ω.card) (Fin Ω.card) ℂ :=
    fun y b => Matrix.diagonal fun j => ((R y (e.symm j).val b : ℝ) : ℂ)
  refine ⟨ρ₀, M₀, N₀, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hdiag : ρ₀ = Matrix.diagonal fun p : Fin Ω.card × Fin Ω.card =>
          ((if p.1 = p.2 then (Ω.card : ℝ)⁻¹ else 0 : ℝ) : ℂ) := by
        ext p q; simp only [ρ₀, Matrix.diagonal_apply]; split_ifs <;> simp
      rw [hdiag]
      exact posSemidef_diagonal_ofReal fun p => by
        split_ifs
        · exact inv_nonneg.mpr (Nat.cast_nonneg _)
        · exact le_rfl
    · simp only [ρ₀, Matrix.trace_diagonal]
      have hsum : (∑ p : Fin Ω.card × Fin Ω.card,
            if p.1 = p.2 then ((Ω.card : ℝ)⁻¹ : ℂ) else 0) =
          ∑ _i : Fin Ω.card, ((Ω.card : ℝ)⁻¹ : ℂ) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => by simp
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne : (Ω.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
      have hcast : ((Ω.card : ℝ)⁻¹ : ℂ) = (Ω.card : ℂ)⁻¹ := by simp
      rw [hcast, mul_inv_cancel₀ hne]
  · intro x
    refine ⟨fun a => ?_, ?_⟩
    · have hdiag : M₀ x a = Matrix.diagonal fun i : Fin Ω.card =>
          ((if (e.symm i).val x = a then (1 : ℝ) else 0 : ℝ) : ℂ) := by
        ext i j; simp only [M₀, Matrix.diagonal_apply]; split_ifs <;> simp
      rw [hdiag]
      exact posSemidef_diagonal_ofReal fun i => by split_ifs <;> norm_num
    · ext i j
      simp only [M₀, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  · intro y
    refine ⟨fun b => posSemidef_diagonal_ofReal fun j => hR0 y (e.symm j).val b, ?_⟩
    ext i j
    simp only [N₀, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.ofReal_sum, hR1 y (e.symm i).val, Complex.ofReal_one]
    · simp [hij]
  · intro a b x y
    have htr : (ρ₀ * (M₀ x a ⊗ₖ N₀ y b)).trace =
        ((Ω.card : ℝ)⁻¹ : ℂ) *
          ∑ i : Fin Ω.card,
            (if (e.symm i).val x = a then (1 : ℂ) else 0) * ((R y (e.symm i).val b : ℝ) : ℂ) := by
      simp only [ρ₀, M₀, N₀, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.kroneckerMap_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (i, i)]
        · simp
        · intro q _ hq
          have hne : (i, i) ≠ q := fun h => hq h.symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hij
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : (i, j) = q
        · subst hq; simp [hij.symm]
        · simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr]
    unfold pDiagSupport
    push_cast
    congr 1
    rw [Equiv.sum_comp e.symm (fun α : {α // α ∈ Ω} =>
      (if α.val x = a then (1 : ℂ) else 0) * ((R y α.val b : ℝ) : ℂ)),
      Finset.sum_coe_sort Ω (fun α =>
      (if α x = a then (1 : ℂ) else 0) * ((R y α b : ℝ) : ℂ))]
    refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp

/-- Any generalized diagonal centroid `pDiagSupport Ω R` built from a minimizing response `R`
lies on the facet `evalBell F (pDiagSupport Ω R) = 0`. -/
lemma evalBell_pDiagSupport_eq_zero {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) {Ω : Finset (Fin X → Fin A)} (hΩ : Ω.Nonempty)
    {R : Fin K → (Fin X → Fin A) → Fin B → ℝ}
    (hR1 : ∀ y α, ∑ b : Fin B, R y α b = 1)
    (hRmin : ∀ y α, (∑ b : PosFin B, R y α b.val) * F.ell y α = min 0 (F.ell y α)) :
    evalBell F (pDiagSupport Ω R) = 0 := by
  have h1 :
      (∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val * ∑ b : Fin B, pDiagSupport Ω R a.val b x 0) =
      (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ x : Fin X, F.gx x (α x) := by
    simp only [pDiagSupport]
    have hstep : ∀ x : Fin X, ∀ a : PosFin A,
        (∑ b : Fin B, (Ω.card : ℝ)⁻¹ *
          ∑ α ∈ Ω, (if α x = a.val then (1 : ℝ) else 0) * R 0 α b) =
        (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, (if α x = a.val then (1 : ℝ) else 0) := by
      intro x a
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.mul_sum, hR1 0 α, mul_one]
    simp_rw [hstep]
    calc
      ∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val *
          ((Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, if α x = a.val then (1 : ℝ) else 0)
        = (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ x : Fin X,
            ∑ a : PosFin A, F.gx x a.val * (if α x = a.val then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          calc
            _ = ∑ x : Fin X, ∑ α ∈ Ω, ∑ a : PosFin A,
                  F.gx x a.val * ((Ω.card : ℝ)⁻¹ * (if α x = a.val then (1 : ℝ) else 0)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α ∈ Ω, ∑ x : Fin X, ∑ a : PosFin A,
                  (Ω.card : ℝ)⁻¹ * (F.gx x a.val * (if α x = a.val then (1 : ℝ) else 0)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun α _ =>
                  Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
      _ = (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ x : Fin X, F.gx x (α x) := by
          congr 1
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases h0 : α x = 0
          · rw [h0, F.gx_zero]
            exact Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
          · rw [Finset.sum_eq_single ⟨α x, h0⟩]
            · simp
            · intro a _ ha
              have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ y : Fin K, F.c y * ∑ a : Fin A, ∑ b : PosFin B, pDiagSupport Ω R a b.val 0 y) =
      (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ y : Fin K,
        (∑ b : PosFin B, R y α b.val) * F.c y := by
    simp only [pDiagSupport]
    have hstep : ∀ y : Fin K,
        (∑ a : Fin A, ∑ b : PosFin B, (Ω.card : ℝ)⁻¹ *
          ∑ α ∈ Ω, (if α 0 = a then (1 : ℝ) else 0) * R y α b.val) =
        (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ b : PosFin B, R y α b.val := by
      intro y
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      calc
        ∑ b : PosFin B, ∑ a : Fin A, ∑ α ∈ Ω,
            (if α 0 = a then (1 : ℝ) else 0) * R y α b.val
          = ∑ b : PosFin B, ∑ α ∈ Ω,
              (∑ a : Fin A, if α 0 = a then (1 : ℝ) else 0) * R y α b.val := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun α _ => by rw [Finset.sum_mul]
        _ = ∑ α ∈ Ω, ∑ b : PosFin B, R y α b.val := by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul]
            exact Finset.sum_comm
    simp_rw [hstep, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have h3 : (∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
        F.u y x a.val * pDiagSupport Ω R a.val b.val x y) =
      (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ y : Fin K,
        (∑ b : PosFin B, R y α b.val) * ∑ x : Fin X, F.u y x (α x) := by
    simp only [pDiagSupport]
    calc
      ∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
          F.u y x a.val * ((Ω.card : ℝ)⁻¹ *
            ∑ α ∈ Ω, (if α x = a.val then (1 : ℝ) else 0) * R y α b.val)
        = (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ y : Fin K, ∑ x : Fin X,
            (∑ a : PosFin A, F.u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) *
            (∑ b : PosFin B, R y α b.val) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          calc
            _ = ∑ y : Fin K, ∑ x : Fin X, ∑ a : PosFin A, ∑ α ∈ Ω, ∑ b : PosFin B,
                  F.u y x a.val * ((Ω.card : ℝ)⁻¹ *
                    ((if α x = a.val then (1 : ℝ) else 0) * R y α b.val)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ y : Fin K, ∑ x : Fin X, ∑ α ∈ Ω, ∑ a : PosFin A, ∑ b : PosFin B,
                  F.u y x a.val * ((Ω.card : ℝ)⁻¹ *
                    ((if α x = a.val then (1 : ℝ) else 0) * R y α b.val)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ y : Fin K, ∑ α ∈ Ω, ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
                  F.u y x a.val * ((Ω.card : ℝ)⁻¹ *
                    ((if α x = a.val then (1 : ℝ) else 0) * R y α b.val)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α ∈ Ω, ∑ y : Fin K, ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
                  (Ω.card : ℝ)⁻¹ *
                    (F.u y x a.val * (if α x = a.val then (1 : ℝ) else 0) * R y α b.val) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ =>
                    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
                      Finset.sum_congr rfl fun b _ => by ring
      _ = (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ y : Fin K,
            (∑ b : PosFin B, R y α b.val) * ∑ x : Fin X, F.u y x (α x) := by
          congr 1
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hA : (∑ a : PosFin A, F.u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) =
              F.u y x (α x) := by
            by_cases h0 : α x = 0
            · rw [h0, F.u_zero]
              exact Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
            · rw [Finset.sum_eq_single ⟨α x, h0⟩]
              · simp
              · intro a _ ha
                have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          rw [hA]; ring
  rw [evalBell, h1, h2, h3]
  have hcard_ne : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hΩ)
  have hconst : (Ω.card : ℝ)⁻¹ * ∑ _α ∈ Ω, F.g₀ = F.g₀ := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  rw [← hconst]
  simp only [← mul_add, ← Finset.sum_add_distrib]
  have hall : (∑ α ∈ Ω,
      (F.g₀ + ∑ x : Fin X, F.gx x (α x) +
        (∑ y : Fin K, (∑ b : PosFin B, R y α b.val) * F.c y) +
        (∑ y : Fin K, (∑ b : PosFin B, R y α b.val) * ∑ x : Fin X, F.u y x (α x)))) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have hsum :
        (∑ y : Fin K, (∑ b : PosFin B, R y α b.val) * F.c y) +
        (∑ y : Fin K, (∑ b : PosFin B, R y α b.val) * ∑ x : Fin X, F.u y x (α x)) =
        ∑ y : Fin K, min 0 (F.ell y α) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_add, ← F.ell_eq y α, hRmin y α]
    have hg := F.g_eq α
    linarith
  rw [hall, mul_zero]

/-- **Theorem 14 (centroid realizability):** `pCircBalanced F` is finite-dimensional quantum
in dimension `d_A = d_B = A ^ X`. -/
lemma isQuantum_pCircBalanced {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) :
    IsQuantum (pCircBalanced (B := B) F) :=
  isQuantum_pDiagSupport ⟨fun _ => 0, Finset.mem_univ _⟩
    (respRBalanced_nonneg F) (sum_respRBalanced F hB)

/-- **Theorem 14 (facet membership):** `evalBell F (pCircBalanced F) = 0`. -/
lemma evalBell_pCircBalanced_eq_zero {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) :
    evalBell F (pCircBalanced (B := B) F) = 0 :=
  evalBell_pDiagSupport_eq_zero F ⟨fun _ => 0, Finset.mem_univ _⟩
    (sum_respRBalanced F hB) (sum_pos_respRBalanced_mul_ell F hB)

/-! ### Section 4: General Deleted-Setting Bell Functional & Universal Dual Optimality -/

/-- Outcome-lifted Bell functional evaluated on a nonempty subset `S ⊆ Fin K` of Bob's settings. -/
def evalSubBell {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (S : Finset (Fin K)) (yStar : S)
    (h₀ : ℝ) (hx : Fin X → Fin A → ℝ)
    (c : S → ℝ) (u : S → Fin X → Fin A → ℝ)
    (p : Behavior X A K B) : ℝ :=
  h₀
    + ∑ x : Fin X, ∑ a : PosFin A, hx x a.val * ∑ b : Fin B, p a.val b x yStar.val
    + ∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B, p a b.val 0 y.val
    + ∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B, u y x a.val * p a.val b.val x y.val

lemma sum_comm_pair_sub {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    (∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, f i j k) = ∑ j : ι₂, ∑ k : ι₃, ∑ i : ι₁, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma evalSubBell_convexComb {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (S : Finset (Fin K)) (yStar : S)
    (h₀ : ℝ) (hx : Fin X → Fin A → ℝ) (c : S → ℝ) (u : S → Fin X → Fin A → ℝ)
    (p₁ p₂ : Behavior X A K B) (lam : ℝ) :
    evalSubBell S yStar h₀ hx c u (mixBehavior p₁ p₂ lam) =
      (1 - lam) * evalSubBell S yStar h₀ hx c u p₁ + lam * evalSubBell S yStar h₀ hx c u p₂ := by
  have h1 :
      (∑ x : Fin X, ∑ a : PosFin A, hx x a.val *
        ∑ b : Fin B, mixBehavior p₁ p₂ lam a.val b x yStar.val) =
      (1 - lam) * (∑ x : Fin X, ∑ a : PosFin A, hx x a.val * ∑ b : Fin B, p₁ a.val b x yStar.val) +
      lam * (∑ x : Fin X, ∑ a : PosFin A, hx x a.val * ∑ b : Fin B, p₂ a.val b x yStar.val) := by
    simp only [mixBehavior]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have h2 :
      (∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B, mixBehavior p₁ p₂ lam a b.val 0 y.val) =
      (1 - lam) * (∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B, p₁ a b.val 0 y.val) +
      lam * (∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B, p₂ a b.val 0 y.val) := by
    simp only [mixBehavior]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have h3 :
      (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
        u y x a.val * mixBehavior p₁ p₂ lam a.val b.val x y.val) =
      (1 - lam) * (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
        u y x a.val * p₁ a.val b.val x y.val) +
      lam * (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
        u y x a.val * p₂ a.val b.val x y.val) := by
    simp only [mixBehavior]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [evalSubBell]
  rw [h1, h2, h3]
  ring

lemma evalSubBell_det {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (S : Finset (Fin K)) (yStar : S)
    (h₀ : ℝ) (hx : Fin X → Fin A → ℝ) (hhx0 : ∀ x, hx x 0 = 0)
    (c : S → ℝ) (u : S → Fin X → Fin A → ℝ) (hu0 : ∀ y x, u y x 0 = 0)
    (α : Fin X → Fin A) (β : S → Fin B) :
    evalSubBell S yStar h₀ hx c u (detBehaviorOn S α β) =
      (h₀ + ∑ x : Fin X, hx x (α x)) +
        ∑ y : S, (if β y ≠ 0 then (1 : ℝ) else 0) * (c y + ∑ x : Fin X, u y x (α x)) := by
  have hterm1 :
      (∑ x : Fin X, ∑ a : PosFin A, hx x a.val *
          ∑ b : Fin B, detBehaviorOn S α β a.val b x yStar.val) =
      ∑ x : Fin X, hx x (α x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : ∀ a : PosFin A,
        (∑ b : Fin B, detBehaviorOn S α β a.val b x yStar.val) =
          if α x = a.val then (1 : ℝ) else 0 := by
      intro a
      simp only [detBehaviorOn, yStar.property, dite_true, ← Finset.mul_sum]
      simp
    simp_rw [hinner]
    by_cases h0 : α x = 0
    · rw [h0, hhx0]
      exact Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
    · rw [Finset.sum_eq_single ⟨α x, h0⟩]
      · simp
      · intro a _ ha
        have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hterm2 :
      (∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B, detBehaviorOn S α β a b.val 0 y.val) =
      ∑ y : S, (if β y ≠ 0 then (1 : ℝ) else 0) * c y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsum : (∑ a : Fin A, ∑ b : PosFin B, detBehaviorOn S α β a b.val 0 y.val) =
        if β y ≠ 0 then (1 : ℝ) else 0 := by
      simp only [detBehaviorOn, y.property, dite_true, ← Finset.mul_sum, ← Finset.sum_mul]
      have hA : (∑ a : Fin A, if α 0 = a then (1 : ℝ) else 0) = 1 := by simp
      rw [hA, one_mul]
      by_cases hb0 : β y = 0
      · rw [ite_eq_right (not_not.mpr hb0)]
        exact Finset.sum_eq_zero fun b _ => by simp [hb0, b.property.symm]
      · rw [ite_eq_left hb0, Finset.sum_eq_single ⟨β y, hb0⟩]
        · simp
        · intro b _ hb
          have hne : β y ≠ b.val := fun h => hb (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; ring
  have hterm3 :
      (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
          u y x a.val * detBehaviorOn S α β a.val b.val x y.val) =
      ∑ y : S, (if β y ≠ 0 then (1 : ℝ) else 0) * ∑ x : Fin X, u y x (α x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [detBehaviorOn, y.property, dite_true]
    have hfactor :
        (∑ a : PosFin A, ∑ b : PosFin B,
            u y x a.val * ((if α x = a.val then (1 : ℝ) else 0) *
              (if β y = b.val then (1 : ℝ) else 0))) =
        (∑ a : PosFin A, u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) *
        (∑ b : PosFin B, if β y = b.val then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hfactor]
    have hA :
        (∑ a : PosFin A, u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) = u y x (α x) := by
      by_cases h0 : α x = 0
      · rw [h0, hu0]
        exact Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
      · rw [Finset.sum_eq_single ⟨α x, h0⟩]
        · simp
        · intro a _ ha
          have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hB : (∑ b : PosFin B, if β y = b.val then (1 : ℝ) else 0) =
        if β y ≠ 0 then (1 : ℝ) else 0 := by
      by_cases hb0 : β y = 0
      · rw [ite_eq_right (not_not.mpr hb0)]
        exact Finset.sum_eq_zero fun b _ => by simp [hb0, b.property.symm]
      · rw [ite_eq_left hb0, Finset.sum_eq_single ⟨β y, hb0⟩]
        · simp
        · intro b _ hb
          have hne : β y ≠ b.val := fun h => hb (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB]; ring
  rw [evalSubBell, hterm1, hterm2, hterm3, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => by ring

/-- Every local behavior on `S` satisfies `evalSubBell ≥ 0` whenever the deterministic
minimum `h(α) + ∑_{y ∈ S} min(0, ℓ'_y(α))` is nonnegative for all `α`. -/
lemma evalSubBell_nonneg_of_isLocalOn {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    {S : Finset (Fin K)} (yStar : S)
    {h₀ : ℝ} {hx : Fin X → Fin A → ℝ} (hhx0 : ∀ x, hx x 0 = 0)
    {c : S → ℝ} {u : S → Fin X → Fin A → ℝ} (hu0 : ∀ y x, u y x 0 = 0)
    (hmin : ∀ α : Fin X → Fin A,
      0 ≤ (h₀ + ∑ x : Fin X, hx x (α x)) + ∑ y : S, min 0 (c y + ∑ x : Fin X, u y x (α x)))
    {p : Behavior X A K B} (hloc : IsLocalOn S p) :
    0 ≤ evalSubBell S yStar h₀ hx c u p := by
  rcases hloc with ⟨w, hw0, hwsum, hpeq⟩
  have hp' : ∀ a b x (y : S), p a b x y.val =
      ∑ α : Fin X → Fin A, ∑ β : S → Fin B, w α β * detBehaviorOn S α β a b x y.val := by
    intro a b x y
    simpa [detBehaviorOn, y.property, mul_assoc] using hpeq a b x y
  have hlin : evalSubBell S yStar h₀ hx c u p =
      ∑ α : Fin X → Fin A, ∑ β : S → Fin B,
        w α β * evalSubBell S yStar h₀ hx c u (detBehaviorOn S α β) := by
    have h0 : h₀ = ∑ α : Fin X → Fin A, ∑ β : S → Fin B, w α β * h₀ := by
      simp_rw [← Finset.sum_mul, hwsum, one_mul]
    have h1 :
        (∑ x : Fin X, ∑ a : PosFin A, hx x a.val * ∑ b : Fin B, p a.val b x yStar.val) =
        ∑ α : Fin X → Fin A, ∑ β : S → Fin B,
          w α β * (∑ x : Fin X, ∑ a : PosFin A, hx x a.val *
            ∑ b : Fin B, detBehaviorOn S α β a.val b x yStar.val) := by
      simp_rw [hp' _ _ _ yStar, Finset.mul_sum]
      calc
        _ = ∑ x : Fin X, ∑ a : PosFin A, ∑ α : Fin X → Fin A, ∑ β : S → Fin B, ∑ b : Fin B,
              hx x a.val * (w α β * detBehaviorOn S α β a.val b x yStar.val) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_comm_pair_sub _
        _ = ∑ x : Fin X, ∑ α : Fin X → Fin A, ∑ β : S → Fin B, ∑ a : PosFin A, ∑ b : Fin B,
              hx x a.val * (w α β * detBehaviorOn S α β a.val b x yStar.val) :=
            Finset.sum_congr rfl fun _ _ => sum_comm_pair_sub _
        _ = ∑ α : Fin X → Fin A, ∑ β : S → Fin B, ∑ x : Fin X, ∑ a : PosFin A, ∑ b : Fin B,
              w α β * (hx x a.val * detBehaviorOn S α β a.val b x yStar.val) := by
            rw [sum_comm_pair_sub]
            exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => by ring
    have h2 :
        (∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B, p a b.val 0 y.val) =
        ∑ α : Fin X → Fin A, ∑ β : S → Fin B,
          w α β * (∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B,
            detBehaviorOn S α β a b.val 0 y.val) := by
      simp_rw [hp', Finset.mul_sum]
      calc
        _ = ∑ y : S, ∑ a : Fin A, ∑ α : Fin X → Fin A, ∑ β : S → Fin B, ∑ b : PosFin B,
              c y * (w α β * detBehaviorOn S α β a b.val 0 y.val) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_comm_pair_sub _
        _ = ∑ y : S, ∑ α : Fin X → Fin A, ∑ β : S → Fin B, ∑ a : Fin A, ∑ b : PosFin B,
              c y * (w α β * detBehaviorOn S α β a b.val 0 y.val) :=
            Finset.sum_congr rfl fun _ _ => sum_comm_pair_sub _
        _ = ∑ α : Fin X → Fin A, ∑ β : S → Fin B, ∑ y : S, ∑ a : Fin A, ∑ b : PosFin B,
              w α β * (c y * detBehaviorOn S α β a b.val 0 y.val) := by
            rw [sum_comm_pair_sub]
            exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => by ring
    have h3 :
        (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
          u y x a.val * p a.val b.val x y.val) =
        ∑ α : Fin X → Fin A, ∑ β : S → Fin B,
          w α β * (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
            u y x a.val * detBehaviorOn S α β a.val b.val x y.val) := by
      simp_rw [hp', Finset.mul_sum]
      calc
        _ = ∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ α : Fin X → Fin A, ∑ β : S → Fin B,
              ∑ b : PosFin B, u y x a.val * (w α β * detBehaviorOn S α β a.val b.val x y.val) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => sum_comm_pair_sub _
        _ = ∑ x : Fin X, ∑ y : S, ∑ α : Fin X → Fin A, ∑ β : S → Fin B, ∑ a : PosFin A,
              ∑ b : PosFin B, u y x a.val * (w α β * detBehaviorOn S α β a.val b.val x y.val) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_comm_pair_sub _
        _ = ∑ x : Fin X, ∑ α : Fin X → Fin A, ∑ β : S → Fin B, ∑ y : S, ∑ a : PosFin A,
              ∑ b : PosFin B, u y x a.val * (w α β * detBehaviorOn S α β a.val b.val x y.val) :=
            Finset.sum_congr rfl fun _ _ => sum_comm_pair_sub _
        _ = ∑ α : Fin X → Fin A, ∑ β : S → Fin B, ∑ x : Fin X, ∑ y : S, ∑ a : PosFin A,
              ∑ b : PosFin B, w α β * (u y x a.val * detBehaviorOn S α β a.val b.val x y.val) := by
            rw [sum_comm_pair_sub]
            exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    conv_rhs => simp only [evalSubBell]
    conv_lhs => rw [evalSubBell, h0, h1, h2, h3]
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
  rw [hlin]
  refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => mul_nonneg (hw0 α β) ?_
  rw [evalSubBell_det S yStar h₀ hx hhx0 c u hu0 α β]
  have hle : (∑ y : S, min 0 (c y + ∑ x : Fin X, u y x (α x))) ≤
      ∑ y : S, (if β y ≠ 0 then (1 : ℝ) else 0) * (c y + ∑ x : Fin X, u y x (α x)) := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hb : β y ≠ 0
    · simp [hb]
    · simp [hb]
  linarith [hmin α]

/-- Exact evaluation of `evalSubBell` on any generalized diagonal centroid `pDiagSupport Ω R`. -/
lemma evalSubBell_pDiagSupport {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (S : Finset (Fin K)) (yStar : S)
    (h₀ : ℝ) (hx : Fin X → Fin A → ℝ) (hhx0 : ∀ x, hx x 0 = 0)
    (c : S → ℝ) (u : S → Fin X → Fin A → ℝ) (hu0 : ∀ y x, u y x 0 = 0)
    {Ω : Finset (Fin X → Fin A)} (hΩ : Ω.Nonempty)
    {R : Fin K → (Fin X → Fin A) → Fin B → ℝ}
    (hR1 : ∀ y α, ∑ b : Fin B, R y α b = 1) :
    evalSubBell S yStar h₀ hx c u (pDiagSupport Ω R) =
      (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω,
        ((h₀ + ∑ x : Fin X, hx x (α x)) +
          ∑ y : S, (∑ b : PosFin B, R y.val α b.val) * (c y + ∑ x : Fin X, u y x (α x))) := by
  have h1 : (∑ x : Fin X, ∑ a : PosFin A, hx x a.val *
        ∑ b : Fin B, pDiagSupport Ω R a.val b x yStar.val) =
      (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ x : Fin X, hx x (α x) := by
    simp only [pDiagSupport]
    have hstep : ∀ x : Fin X, ∀ a : PosFin A,
        (∑ b : Fin B, (Ω.card : ℝ)⁻¹ *
          ∑ α ∈ Ω, (if α x = a.val then (1 : ℝ) else 0) * R yStar.val α b) =
        (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, (if α x = a.val then (1 : ℝ) else 0) := by
      intro x a
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.mul_sum, hR1 yStar.val α, mul_one]
    simp_rw [hstep]
    calc
      ∑ x : Fin X, ∑ a : PosFin A, hx x a.val *
          ((Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, if α x = a.val then (1 : ℝ) else 0)
        = (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ x : Fin X,
            ∑ a : PosFin A, hx x a.val * (if α x = a.val then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          calc
            _ = ∑ x : Fin X, ∑ α ∈ Ω, ∑ a : PosFin A,
                  hx x a.val * ((Ω.card : ℝ)⁻¹ * (if α x = a.val then (1 : ℝ) else 0)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α ∈ Ω, ∑ x : Fin X, ∑ a : PosFin A,
                  (Ω.card : ℝ)⁻¹ * (hx x a.val * (if α x = a.val then (1 : ℝ) else 0)) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun α _ =>
                  Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
      _ = (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ x : Fin X, hx x (α x) := by
          congr 1
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases h0 : α x = 0
          · rw [h0, hhx0]
            exact Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
          · rw [Finset.sum_eq_single ⟨α x, h0⟩]
            · simp
            · intro a _ ha
              have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B, pDiagSupport Ω R a b.val 0 y.val) =
      (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ y : S, (∑ b : PosFin B, R y.val α b.val) * c y := by
    simp only [pDiagSupport]
    have hstep : ∀ y : S,
        (∑ a : Fin A, ∑ b : PosFin B, (Ω.card : ℝ)⁻¹ *
          ∑ α ∈ Ω, (if α 0 = a then (1 : ℝ) else 0) * R y.val α b.val) =
        (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ b : PosFin B, R y.val α b.val := by
      intro y
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      calc
        ∑ b : PosFin B, ∑ a : Fin A, ∑ α ∈ Ω,
            (if α 0 = a then (1 : ℝ) else 0) * R y.val α b.val
          = ∑ b : PosFin B, ∑ α ∈ Ω,
              (∑ a : Fin A, if α 0 = a then (1 : ℝ) else 0) * R y.val α b.val := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun α _ => by rw [Finset.sum_mul]
        _ = ∑ α ∈ Ω, ∑ b : PosFin B, R y.val α b.val := by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul]
            exact Finset.sum_comm
    simp_rw [hstep, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have h3 : (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
        u y x a.val * pDiagSupport Ω R a.val b.val x y.val) =
      (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ y : S,
        (∑ b : PosFin B, R y.val α b.val) * ∑ x : Fin X, u y x (α x) := by
    simp only [pDiagSupport]
    calc
      ∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
          u y x a.val * ((Ω.card : ℝ)⁻¹ *
            ∑ α ∈ Ω, (if α x = a.val then (1 : ℝ) else 0) * R y.val α b.val)
        = (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ y : S, ∑ x : Fin X,
            (∑ a : PosFin A, u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) *
            (∑ b : PosFin B, R y.val α b.val) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          calc
            _ = ∑ y : S, ∑ x : Fin X, ∑ a : PosFin A, ∑ α ∈ Ω, ∑ b : PosFin B,
                  u y x a.val * ((Ω.card : ℝ)⁻¹ *
                    ((if α x = a.val then (1 : ℝ) else 0) * R y.val α b.val)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ y : S, ∑ x : Fin X, ∑ α ∈ Ω, ∑ a : PosFin A, ∑ b : PosFin B,
                  u y x a.val * ((Ω.card : ℝ)⁻¹ *
                    ((if α x = a.val then (1 : ℝ) else 0) * R y.val α b.val)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ y : S, ∑ α ∈ Ω, ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
                  u y x a.val * ((Ω.card : ℝ)⁻¹ *
                    ((if α x = a.val then (1 : ℝ) else 0) * R y.val α b.val)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α ∈ Ω, ∑ y : S, ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
                  (Ω.card : ℝ)⁻¹ *
                    (u y x a.val * (if α x = a.val then (1 : ℝ) else 0) * R y.val α b.val) := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ =>
                    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
                      Finset.sum_congr rfl fun b _ => by ring
      _ = (Ω.card : ℝ)⁻¹ * ∑ α ∈ Ω, ∑ y : S,
            (∑ b : PosFin B, R y.val α b.val) * ∑ x : Fin X, u y x (α x) := by
          congr 1
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hA : (∑ a : PosFin A, u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) =
              u y x (α x) := by
            by_cases h0 : α x = 0
            · rw [h0, hu0]
              exact Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
            · rw [Finset.sum_eq_single ⟨α x, h0⟩]
              · simp
              · intro a _ ha
                have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          rw [hA]; ring
  rw [evalSubBell, h1, h2, h3]
  have hcard_ne : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hΩ)
  have hconst : (Ω.card : ℝ)⁻¹ * ∑ _α ∈ Ω, h₀ = h₀ := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  conv_lhs => rw [← hconst]
  simp only [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => by ring


end SharpBell

end

end Papers.bell_setting_bound
