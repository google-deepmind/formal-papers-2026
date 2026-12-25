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

public import Papers.bell_setting_bound.StrengtheningVisibility
public import Papers.bell_setting_bound.StrengtheningWitnesses
public import Mathlib.Analysis.Real.Sqrt

/-!
# StrengtheningDimension1

Part of the Lean 4 formalization of `other/bell-setting-bound` (Hexagon `2612.03323v1`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! ### Section 1: Reduced Support Sets & Exact Dimension Counting (Theorem 16) -/

/-- Reduced negative-weight Alice support `Ω_red^{(2)} = {(i, 0), (0, j) : i, j ≠ 0}` for
`X = 2`. -/
def omegaRedTwo (A : ℕ) [NeZero A] : Finset (Fin 2 → Fin A) :=
  Finset.univ.filter fun α => (α 0 ≠ 0 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 ≠ 0)

lemma mem_omegaRedTwo_iff {A : ℕ} [NeZero A] (α : Fin 2 → Fin A) :
    α ∈ omegaRedTwo A ↔ (α 0 ≠ 0 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 ≠ 0) := by
  simp [omegaRedTwo]

lemma pairFn_mem_omegaRedTwo {A : ℕ} [NeZero A] (i : PosFin A) :
    pairFn i.val 0 ∈ omegaRedTwo A ∧ pairFn 0 i.val ∈ omegaRedTwo A := by
  constructor
  · rw [mem_omegaRedTwo_iff]; left; exact ⟨i.property, rfl⟩
  · rw [mem_omegaRedTwo_iff]; right; exact ⟨rfl, i.property⟩

/-- Exact cardinality `|Ω_red^{(2)}| = 2A - 2`. -/
theorem card_omegaRedTwo {A : ℕ} [NeZero A] (hA : 2 ≤ A) :
    (omegaRedTwo A).card = 2 * A - 2 := by
  let s1 : Finset (Fin 2 → Fin A) := Finset.univ.image (fun i : PosFin A => pairFn i.val 0)
  let s2 : Finset (Fin 2 → Fin A) := Finset.univ.image (fun j : PosFin A => pairFn 0 j.val)
  have hunion : omegaRedTwo A = s1 ∪ s2 := by
    ext α
    simp only [mem_omegaRedTwo_iff, Finset.mem_union, s1, s2, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · left; refine ⟨⟨α 0, h0⟩, by change pairFn (α 0) 0 = α; rw [← h1]; exact (eq_pairFn α).symm⟩
      · right; refine ⟨⟨α 1, h1⟩, by change pairFn 0 (α 1) = α; rw [← h0]; exact (eq_pairFn α).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · left; exact ⟨i.property, rfl⟩
      · right; exact ⟨rfl, j.property⟩
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩
    have h0 := congrFun hEq 0
    simp only [pairFn_zero] at h0
    exact i.property h0.symm
  have hc1 : s1.card = A - 1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, card_posFin]
    · intro i₁ i₂ h
      exact Subtype.ext (by simpa [pairFn] using congrFun h 0)
  have hc2 : s2.card = A - 1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, card_posFin]
    · intro j₁ j₂ h
      exact Subtype.ext (by simpa [pairFn] using congrFun h 1)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]
  omega

theorem dim_omegaRedTwo {A : ℕ} [NeZero A] (hA : 2 ≤ A) :
    (omegaRedTwo A).card + 2 = 2 * A := by
  rw [card_omegaRedTwo hA]; omega

/-- Quadratic improvement over direct-sum `A^2 + 2` for every `A ≥ 3`. -/
theorem dim_omegaRedTwo_lt_directSum {A : ℕ} (hA : 3 ≤ A) :
    2 * A < A ^ 2 + 2 := by
  have h1 : 1 ≤ A := by omega
  have hsq : (A - 1) * (A - 1) + 2 * A = A ^ 2 + 1 := by zify [h1]; ring
  have h4 : 4 ≤ (A - 1) * (A - 1) :=
    Nat.mul_le_mul (show 2 ≤ A - 1 by omega) (show 2 ≤ A - 1 by omega)
  omega

/-- Exact quadratic scaling identity: `4(K(2, A) - 1) = (2A - 2)^2`, i.e.,
`d = 2A = 2√(K - 1) + 2`. -/
theorem quadratic_reduction_identity {A : ℕ} (hA : 2 ≤ A) :
    4 * (settingBound 2 A - 1) = (2 * A - 2) ^ 2 := by
  have h1 : 1 ≤ A := by omega
  have hK : 2 ≤ settingBound 2 A := settingBound_ge_two le_rfl hA
  have hsub : 2 * (A - 1) ≤ A ^ 2 := by
    have := mul_sub_one_add_two_le_pow (X := 2) (A := A) le_rfl hA; omega
  unfold settingBound at hK ⊢
  have hK1 : 1 ≤ A ^ 2 - 2 * (A - 1) := by omega
  have h2A : 2 ≤ 2 * A := by omega
  zify [h1, hK1, hsub, h2A]
  ring

/-- Reduced negative-weight Alice support `Ω_red^{(X)} = {ẽ_i : i ∈ [X]} ∪ (U_sing \ {0})` for
`X ≥ 3`. -/
def omegaRedMulti (X A : ℕ) (hX : 3 ≤ X) (hA : 2 ≤ A) :
    Finset (Fin X → Fin A) :=
  Finset.univ.image (fun i : Fin X => linePoint hX hA i ⟨0, by omega⟩) ∪
    Finset.univ.filter (fun α : Fin X → Fin A =>
      (∀ i : Fin X, ¬ inLine hX hA i α) ∧ α ≠ (zeroUncovered hX hA).val)

/-- Exact cardinality `|Ω_red^{(X)}| = K(X, A) - 1`. -/
theorem card_omegaRedMulti {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    (omegaRedMulti X A hX hA).card = settingBound X A - 1 := by
  let s1 : Finset (Fin X → Fin A) :=
    Finset.univ.image (fun i : Fin X => linePoint hX hA i ⟨0, by omega⟩)
  let s2 : Finset (Fin X → Fin A) :=
    Finset.univ.filter (fun α : Fin X → Fin A =>
      (∀ i : Fin X, ¬ inLine hX hA i α) ∧ α ≠ (zeroUncovered hX hA).val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    have hnot := (Finset.mem_filter.mp h2).2.1 i
    exact hnot (linePoint_mem_inLine hX hA i ⟨0, by omega⟩)
  have hc1 : s1.card = X := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro i₁ i₂ h
      by_contra hne
      have hm1 := linePoint_mem_inLine hX hA i₁ ⟨0, by omega⟩
      have hm2 := linePoint_mem_inLine hX hA i₂ ⟨0, by omega⟩
      dsimp only at h
      rw [h] at hm1
      exact inLine_disjoint hX hA hne hm1 hm2
  have hc_uncov : Fintype.card (UncoveredSing X A hX hA) = settingBound X A - X := by
    have htot := card_settingMulti hX hA
    simp only [SettingMulti, Fintype.card_sum, Fintype.card_fin] at htot
    omega
  have hc2 : s2.card = settingBound X A - X - 1 := by
    let u0 : UncoveredSing X A hX hA := zeroUncovered hX hA
    have hbij : s2.card = (Finset.univ.erase u0).card := by
      refine Finset.card_bij (fun α hα => ⟨α, (Finset.mem_filter.mp hα).2.1⟩) ?_ ?_ ?_
      · intro α hα
        exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hα).2.2 (congrArg Subtype.val h),
          Finset.mem_univ _⟩
      · intro α₁ _ α₂ _ h; exact congrArg Subtype.val h
      · intro u hu
        refine ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property,
          fun h => (Finset.ne_of_mem_erase hu) (Subtype.ext h)⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ, hc_uncov]
  have hpos_uncov : 1 ≤ Fintype.card (UncoveredSing X A hX hA) :=
    Fintype.card_pos_iff.mpr ⟨zeroUncovered hX hA⟩
  have hK_gt : X + 1 ≤ settingBound X A := by omega
  change (s1 ∪ s2).card = settingBound X A - 1
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
  omega

theorem dim_omegaRedMulti {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    (omegaRedMulti X A hX hA).card + 2 = settingBound X A + 1 := by
  have hK : 2 ≤ settingBound X A := settingBound_ge_two (by omega) hA
  rw [card_omegaRedMulti hX hA]; omega

/-- Strict dimension improvement `K + 1 < A^X + 2` for every `X ≥ 3, A ≥ 2`. -/
theorem dim_omegaRedMulti_lt_directSum {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    settingBound X A + 1 < A ^ X + 2 := by
  have hadd := settingBound_add_eq (by omega : 2 ≤ X) hA
  have hmul : 3 ≤ X * (A - 1) := by
    have h1 : 1 ≤ A - 1 := by omega
    exact Nat.le_trans (by omega : 3 ≤ 3 * 1) (Nat.mul_le_mul hX h1)
  omega

/-- Reduced-support visibilities of Theorem 16(2)–(3). -/
noncomputable def optVisRedTwo (A : ℕ) : ℝ := 5 / (4 * (A : ℝ) + 1)
/-- Auxiliary definition `optVisRedMulti` in `StrengtheningDimension1`. -/
noncomputable def optVisRedMulti (X A : ℕ) : ℝ := 5 / (2 * (settingBound X A : ℝ) + 3)

lemma optVisRedTwo_eq_formula {A : ℕ} [NeZero A] (hA : 2 ≤ A) :
    5 / (5 + ((omegaRedTwo A).card : ℝ) * 2) = optVisRedTwo A := by
  rw [card_omegaRedTwo hA]
  have h2 : 2 ≤ 2 * A := by omega
  rw [Nat.cast_sub h2]
  unfold optVisRedTwo
  push_cast
  ring

lemma optVisRedMulti_eq_formula {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    5 / (5 + ((omegaRedMulti X A hX hA).card : ℝ) * 2) = optVisRedMulti X A := by
  rw [card_omegaRedMulti hX hA]
  have h1 : 1 ≤ settingBound X A := by have := settingBound_ge_two (X := X) (by omega) hA; omega
  rw [Nat.cast_sub h1]
  unfold optVisRedMulti
  push_cast
  ring

/-! ### Section 2: Same-Dimension Full-Schmidt-Rank Pure-State Realization (Theorem 16) -/

private abbrev eClFin (N_sz : ℕ) : Fin N_sz ↪ Fin (N_sz + 2) :=
  ⟨fun i => finSumFinEquiv (Sum.inl i), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩

private abbrev eQFin (N_sz : ℕ) : Fin 2 ↪ Fin (N_sz + 2) :=
  ⟨fun i => finSumFinEquiv (Sum.inr i), fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)⟩

private lemma embedSquare_add_one_finSum (N_sz : ℕ) :
    embedSquare (eClFin N_sz) (1 : Matrix (Fin N_sz) (Fin N_sz) ℂ) +
      embedSquare (eQFin N_sz) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
  rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩
  · have hne : ∀ a, eClFin N_sz i₁ ≠ eQFin N_sz a := by
      intro a h; cases finSumFinEquiv.injective h
    simp only [Matrix.add_apply, Matrix.one_apply]
    change embedSquare (eClFin N_sz) 1 (eClFin N_sz i₁) (eClFin N_sz j₁) +
        embedSquare (eQFin N_sz) 1 (eClFin N_sz i₁) (eClFin N_sz j₁) =
      if eClFin N_sz i₁ = eClFin N_sz j₁ then 1 else 0
    rw [embedSquare_apply_image, embedSquare_apply_of_not_mem_left (eQFin N_sz) _ hne, add_zero]
    simp [(eClFin N_sz).injective.eq_iff, Matrix.one_apply]
  · have hne1 : ∀ b, finSumFinEquiv (Sum.inr j₂) ≠ eClFin N_sz b := by
      intro b h; cases finSumFinEquiv.injective h
    have hne2 : ∀ a, finSumFinEquiv (Sum.inl i₁) ≠ eQFin N_sz a := by
      intro a h; cases finSumFinEquiv.injective h
    simp only [Matrix.add_apply, Matrix.one_apply]
    rw [embedSquare_apply_of_not_mem_right (eClFin N_sz) _ hne1,
        embedSquare_apply_of_not_mem_left (eQFin N_sz) _ hne2, add_zero]
    have hne : finSumFinEquiv (Sum.inl i₁) ≠ finSumFinEquiv (Sum.inr j₂) := by
      intro h; cases finSumFinEquiv.injective h
    rw [ite_eq_right hne]
  · have hne1 : ∀ a, finSumFinEquiv (Sum.inr i₂) ≠ eClFin N_sz a := by
      intro a h; cases finSumFinEquiv.injective h
    have hne2 : ∀ b, finSumFinEquiv (Sum.inl j₁) ≠ eQFin N_sz b := by
      intro b h; cases finSumFinEquiv.injective h
    simp only [Matrix.add_apply, Matrix.one_apply]
    rw [embedSquare_apply_of_not_mem_left (eClFin N_sz) _ hne1,
        embedSquare_apply_of_not_mem_right (eQFin N_sz) _ hne2, add_zero]
    have hne : finSumFinEquiv (Sum.inr i₂) ≠ finSumFinEquiv (Sum.inl j₁) := by
      intro h; cases finSumFinEquiv.injective h
    rw [ite_eq_right hne]
  · have hne : ∀ a, eQFin N_sz i₂ ≠ eClFin N_sz a := by
      intro a h; cases finSumFinEquiv.injective h
    simp only [Matrix.add_apply, Matrix.one_apply]
    change embedSquare (eClFin N_sz) 1 (eQFin N_sz i₂) (eQFin N_sz j₂) +
        embedSquare (eQFin N_sz) 1 (eQFin N_sz i₂) (eQFin N_sz j₂) =
      if eQFin N_sz i₂ = eQFin N_sz j₂ then 1 else 0
    rw [embedSquare_apply_of_not_mem_left (eClFin N_sz) _ hne, zero_add, embedSquare_apply_image]
    simp [(eQFin N_sz).injective.eq_iff, Matrix.one_apply]

private lemma embedSquare_proj_add_finSum (N_sz : ℕ)
    (A₁ : Matrix (Fin N_sz) (Fin N_sz) ℂ) (A₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (hA₁ : A₁ * A₁ = A₁) (hA₂ : A₂ * A₂ = A₂) :
    (embedSquare (eClFin N_sz) A₁ + embedSquare (eQFin N_sz) A₂) *
      (embedSquare (eClFin N_sz) A₁ + embedSquare (eQFin N_sz) A₂) =
      embedSquare (eClFin N_sz) A₁ + embedSquare (eQFin N_sz) A₂ := by
  have hP_cl : embedMatrix (eClFin N_sz) * (embedMatrix (eClFin N_sz))ᴴ = 1 := by
    ext i j
    simp only [embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (eClFin N_sz i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : eClFin N_sz i ≠ eClFin N_sz j := fun h => hij ((eClFin N_sz).injective h)
        simp [hij, hne]
    · intro k _ hk; rw [ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_Q : embedMatrix (eQFin N_sz) * (embedMatrix (eQFin N_sz))ᴴ = 1 := by
    ext i j
    simp only [embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (eQFin N_sz i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : eQFin N_sz i ≠ eQFin N_sz j := fun h => hij ((eQFin N_sz).injective h)
        simp [hij, hne]
    · intro k _ hk; rw [ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_clQ : embedMatrix (eClFin N_sz) * (embedMatrix (eQFin N_sz))ᴴ = 0 := by
    ext i j
    simp only [embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k = eClFin N_sz i
    · subst h1
      have h2 : eClFin N_sz i ≠ eQFin N_sz j := by intro h; cases finSumFinEquiv.injective h
      rw [ite_eq_right h2, star_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  have hP_Qcl : embedMatrix (eQFin N_sz) * (embedMatrix (eClFin N_sz))ᴴ = 0 := by
    ext i j
    simp only [embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k = eQFin N_sz i
    · subst h1
      have h2 : eQFin N_sz i ≠ eClFin N_sz j := by intro h; cases finSumFinEquiv.injective h
      rw [ite_eq_right h2, star_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  have hem_mul : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
      (e₁ : ι₁ ↪ Fin (N_sz + 2)) (e₂ : ι₂ ↪ Fin (N_sz + 2))
      (B₁ : Matrix ι₁ ι₁ ℂ) (B₂ : Matrix ι₂ ι₂ ℂ),
      embedSquare e₁ B₁ * embedSquare e₂ B₂ =
        (embedMatrix e₁)ᴴ * B₁ * (embedMatrix e₁ * (embedMatrix e₂)ᴴ) * B₂ * embedMatrix e₂ := by
    intro ι₁ ι₂ _ _ _ _ e₁ e₂ B₁ B₂
    simp only [embedSquare, Matrix.mul_assoc]
  rw [add_mul, mul_add, mul_add, hem_mul, hem_mul, hem_mul, hem_mul,
      hP_cl, hP_Q, hP_clQ, hP_Qcl]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    embedSquare, Matrix.mul_assoc]
  have h1' : (embedMatrix (eClFin N_sz))ᴴ * (A₁ * (A₁ * embedMatrix (eClFin N_sz))) =
      (embedMatrix (eClFin N_sz))ᴴ * (A₁ * embedMatrix (eClFin N_sz)) := by
    rw [← Matrix.mul_assoc A₁, hA₁]
  have h2' : (embedMatrix (eQFin N_sz))ᴴ * (A₂ * (A₂ * embedMatrix (eQFin N_sz))) =
      (embedMatrix (eQFin N_sz))ᴴ * (A₂ * embedMatrix (eQFin N_sz)) := by
    rw [← Matrix.mul_assoc A₂, hA₂]
  rw [h1', h2']

private lemma trace_diag_pure_kronecker {d : ℕ} (ψ : Fin d × Fin d → ℂ)
    (hdiag : ∀ p : Fin d × Fin d, p.1 ≠ p.2 → ψ p = 0)
    (M N : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.vecMulVec ψ (star ψ) * (M ⊗ₖ N)).trace =
      ∑ i : Fin d, ∑ j : Fin d, star (ψ (i, i)) * ψ (j, j) * (M i j * N i j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∀ i₁ : Fin d,
      (∑ j₁ : Fin d, ∑ i₂ : Fin d, ∑ j₂ : Fin d,
        ψ (i₁, j₁) * star (ψ (i₂, j₂)) * (M i₂ i₁ * N j₂ j₁)) =
      ∑ i₂ : Fin d, ψ (i₁, i₁) * star (ψ (i₂, i₂)) * (M i₂ i₁ * N i₂ i₁) := by
    intro i₁
    rw [Finset.sum_eq_single i₁]
    · refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_eq_single i₂]
      · intro j₂ _ hj₂; rw [hdiag (i₂, j₂) hj₂.symm, star_zero, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j₁ _ hj₁
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [hdiag (i₁, j₁) hj₁.symm, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private noncomputable def pureStateSupportVec (N_sz : ℕ) (lam : ℝ) :
    Fin (N_sz + 2) × Fin (N_sz + 2) → ℂ := fun p =>
  if p.1 = p.2 then
    match finSumFinEquiv.symm p.1 with
    | Sum.inl _ => (Real.sqrt ((1 - lam) / (N_sz : ℝ)) : ℂ)
    | Sum.inr _ => (Real.sqrt (lam / 2) : ℂ)
  else 0

private lemma pureState_supportMix_born {X A K B : ℕ}
    {Ω : Finset (Fin X → Fin A)} (hΩ : Ω.Nonempty)
    {R : Fin K → (Fin X → Fin A) → Fin B → ℝ}
    {M_Q : Fin X → Fin A → Matrix (Fin 2) (Fin 2) ℂ}
    {N_Q : Fin K → Fin B → Matrix (Fin 2) (Fin 2) ℂ}
    (hMQ_re : ∀ x a i j, (M_Q x a i j).im = 0)
    (hNQ_re : ∀ y b i j, (N_Q y b i j).im = 0)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (eΩ : {α // α ∈ Ω} ≃ Fin Ω.card) (a : Fin A) (b : Fin B) (x : Fin X) (y : Fin K) :
    let N_sz : ℕ := Ω.card
    let ψ := pureStateSupportVec N_sz lam
    let M_cl : Matrix (Fin N_sz) (Fin N_sz) ℂ :=
      Matrix.diagonal fun i => if (eΩ.symm i).val x = a then 1 else 0
    let N_cl : Matrix (Fin N_sz) (Fin N_sz) ℂ :=
      Matrix.diagonal fun j => ((R y (eΩ.symm j).val b : ℝ) : ℂ)
    let M := embedSquare (eClFin N_sz) M_cl + embedSquare (eQFin N_sz) (M_Q x a)
    let N := embedSquare (eClFin N_sz) N_cl + embedSquare (eQFin N_sz) (N_Q y b)
    (mixBehavior (pDiagSupport Ω R) (fun a b x y => bornQ (M_Q x a) (N_Q y b)) lam a b x y : ℂ) =
      (Matrix.vecMulVec ψ (star ψ) * (M ⊗ₖ N)).trace := by
  intro N_sz ψ M_cl N_cl M N
  have hN_real_pos : (0 : ℝ) < (N_sz : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ)
  have haCl_sq : Real.sqrt ((1 - lam) / (N_sz : ℝ)) * Real.sqrt ((1 - lam) / (N_sz : ℝ)) =
      (1 - lam) / (N_sz : ℝ) :=
    Real.mul_self_sqrt (div_nonneg (by linarith) (le_of_lt hN_real_pos))
  have haQ_sq : Real.sqrt (lam / 2) * Real.sqrt (lam / 2) = lam / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hborn_trace :
      (Matrix.vecMulVec ψ (star ψ) * (M ⊗ₖ N)).trace =
      ∑ i : Fin (N_sz + 2), ∑ j : Fin (N_sz + 2),
        star (ψ (i, i)) * ψ (j, j) * (M i j * N i j) :=
    trace_diag_pure_kronecker ψ (fun p hp => by simp [ψ, pureStateSupportVec, hp]) M N
  have hinner : ∀ i : Fin (N_sz + 2),
      (∑ j : Fin (N_sz + 2), star (ψ (i, i)) * ψ (j, j) * (M i j * N i j)) =
      ∑ j : Fin N_sz ⊕ Fin 2,
        star (ψ (i, i)) * ψ (finSumFinEquiv j, finSumFinEquiv j) *
          (M i (finSumFinEquiv j) * N i (finSumFinEquiv j)) := fun i =>
    (Equiv.sum_comp finSumFinEquiv (fun j : Fin (N_sz + 2) =>
      star (ψ (i, i)) * ψ (j, j) * (M i j * N i j))).symm
  rw [hborn_trace]
  simp_rw [hinner]
  rw [← Equiv.sum_comp finSumFinEquiv (fun i : Fin (N_sz + 2) =>
    ∑ j : Fin N_sz ⊕ Fin 2,
      star (ψ (i, i)) * ψ (finSumFinEquiv j, finSumFinEquiv j) *
        (M i (finSumFinEquiv j) * N i (finSumFinEquiv j)))]
  simp_rw [Fintype.sum_sum_type]
  have hcross1 :
      (∑ i : Fin N_sz, ∑ j : Fin 2,
        star (ψ (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl i))) *
          ψ (finSumFinEquiv (Sum.inr j), finSumFinEquiv (Sum.inr j)) *
          (M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) *
           N (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hne1 : ∀ b', finSumFinEquiv (Sum.inr j) ≠ eClFin N_sz b' :=
      by intro b' h; cases finSumFinEquiv.injective h
    have hne2 : ∀ a', finSumFinEquiv (Sum.inl i) ≠ eQFin N_sz a' :=
      by intro a' h; cases finSumFinEquiv.injective h
    have hM0 : M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0 := by
      simp only [M, Matrix.add_apply]
      rw [embedSquare_apply_of_not_mem_right (eClFin N_sz) _ hne1,
        embedSquare_apply_of_not_mem_left (eQFin N_sz) _ hne2, add_zero]
    rw [hM0, zero_mul, mul_zero]
  have hcross2 :
      (∑ i : Fin 2, ∑ j : Fin N_sz,
        star (ψ (finSumFinEquiv (Sum.inr i), finSumFinEquiv (Sum.inr i))) *
          ψ (finSumFinEquiv (Sum.inl j), finSumFinEquiv (Sum.inl j)) *
          (M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) *
           N (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hne1 : ∀ a', finSumFinEquiv (Sum.inr i) ≠ eClFin N_sz a' :=
      by intro a' h; cases finSumFinEquiv.injective h
    have hne2 : ∀ b', finSumFinEquiv (Sum.inl j) ≠ eQFin N_sz b' :=
      by intro b' h; cases finSumFinEquiv.injective h
    have hM0 : M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0 := by
      simp only [M, Matrix.add_apply]
      rw [embedSquare_apply_of_not_mem_left (eClFin N_sz) _ hne1,
        embedSquare_apply_of_not_mem_right (eQFin N_sz) _ hne2, add_zero]
    rw [hM0, zero_mul, mul_zero]
  have hcl_block :
      (∑ i : Fin N_sz, ∑ j : Fin N_sz,
        star (ψ (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl i))) *
          ψ (finSumFinEquiv (Sum.inl j), finSumFinEquiv (Sum.inl j)) *
          (M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) *
           N (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)))) =
      (((1 - lam) * pDiagSupport Ω R a b x y : ℝ) : ℂ) := by
    have hM_cl : ∀ i j : Fin N_sz,
        M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = M_cl i j := fun i j => by
      have hne : ∀ u, eClFin N_sz i ≠ eQFin N_sz u := by
        intro u h; cases finSumFinEquiv.injective h
      change embedSquare (eClFin N_sz) M_cl (eClFin N_sz i) (eClFin N_sz j) +
        embedSquare (eQFin N_sz) (M_Q x a) (eClFin N_sz i) (eClFin N_sz j) = M_cl i j
      rw [embedSquare_apply_image, embedSquare_apply_of_not_mem_left (eQFin N_sz) _ hne, add_zero]
    have hN_cl : ∀ i j : Fin N_sz,
        N (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = N_cl i j := fun i j => by
      have hne : ∀ u, eClFin N_sz i ≠ eQFin N_sz u := by
        intro u h; cases finSumFinEquiv.injective h
      change embedSquare (eClFin N_sz) N_cl (eClFin N_sz i) (eClFin N_sz j) +
        embedSquare (eQFin N_sz) (N_Q y b) (eClFin N_sz i) (eClFin N_sz j) = N_cl i j
      rw [embedSquare_apply_image, embedSquare_apply_of_not_mem_left (eQFin N_sz) _ hne, add_zero]
    simp_rw [hM_cl, hN_cl]
    have hdiag_j : ∀ i : Fin N_sz,
        (∑ j : Fin N_sz,
          star (ψ (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl i))) *
            ψ (finSumFinEquiv (Sum.inl j), finSumFinEquiv (Sum.inl j)) *
            (M_cl i j * N_cl i j)) =
        (((1 - lam) * (N_sz : ℝ)⁻¹ : ℝ) : ℂ) *
          ((if (eΩ.symm i).val x = a then (1 : ℂ) else 0) *
            ((R y (eΩ.symm i).val b : ℝ) : ℂ)) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [ψ, pureStateSupportVec, ↓reduceIte, Equiv.symm_apply_apply, M_cl, N_cl,
          Matrix.diagonal_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        rw [haCl_sq, div_eq_mul_inv]
      · intro j _ hj; simp [M_cl, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag_j, ← Finset.mul_sum]
    unfold pDiagSupport
    push_cast
    rw [← mul_assoc]
    congr 1
    rw [Equiv.sum_comp eΩ.symm (fun α : {α // α ∈ Ω} =>
      (if α.val x = a then (1 : ℂ) else 0) * ((R y α.val b : ℝ) : ℂ)),
      Finset.sum_coe_sort Ω (fun α =>
      (if α x = a then (1 : ℂ) else 0) * ((R y α b : ℝ) : ℂ))]
    exact Finset.sum_congr rfl fun α _ => by split_ifs <;> simp
  have hq_block :
      (∑ i : Fin 2, ∑ j : Fin 2,
        star (ψ (finSumFinEquiv (Sum.inr i), finSumFinEquiv (Sum.inr i))) *
          ψ (finSumFinEquiv (Sum.inr j), finSumFinEquiv (Sum.inr j)) *
          (M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) *
           N (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)))) =
      ((lam * bornQ (M_Q x a) (N_Q y b) : ℝ) : ℂ) := by
    have hM_q : ∀ i j : Fin 2,
        M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = M_Q x a i j :=
          fun i j => by
      have hne : ∀ u, eQFin N_sz i ≠ eClFin N_sz u := by
        intro u h; cases finSumFinEquiv.injective h
      change embedSquare (eClFin N_sz) M_cl (eQFin N_sz i) (eQFin N_sz j) +
        embedSquare (eQFin N_sz) (M_Q x a) (eQFin N_sz i) (eQFin N_sz j) = M_Q x a i j
      rw [embedSquare_apply_of_not_mem_left (eClFin N_sz) _ hne, zero_add, embedSquare_apply_image]
    have hN_q : ∀ i j : Fin 2,
        N (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = N_Q y b i j :=
          fun i j => by
      have hne : ∀ u, eQFin N_sz i ≠ eClFin N_sz u := by
        intro u h; cases finSumFinEquiv.injective h
      change embedSquare (eClFin N_sz) N_cl (eQFin N_sz i) (eQFin N_sz j) +
        embedSquare (eQFin N_sz) (N_Q y b) (eQFin N_sz i) (eQFin N_sz j) = N_Q y b i j
      rw [embedSquare_apply_of_not_mem_left (eClFin N_sz) _ hne, zero_add, embedSquare_apply_image]
    simp_rw [hM_q, hN_q]
    have hterm : ∀ i j : Fin 2,
        star (ψ (finSumFinEquiv (Sum.inr i), finSumFinEquiv (Sum.inr i))) *
          ψ (finSumFinEquiv (Sum.inr j), finSumFinEquiv (Sum.inr j)) *
          (M_Q x a i j * N_Q y b i j) =
        ((lam : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * (M_Q x a i j * N_Q y b i j)) := fun i j => by
      simp only [ψ, pureStateSupportVec, ↓reduceIte, Equiv.symm_apply_apply, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, haQ_sq]
      push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hborn_real : (bornQ (M_Q x a) (N_Q y b) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2, M_Q x a j i * N_Q y b j i := by
      rw [← trace_rhoQ_kronecker]
      exact bornQ_ofReal_eq _ _ (bornQ_im_zero_of_real_entries _ _ (hMQ_re x a) (hNQ_re y b))
    rw [Complex.ofReal_mul, hborn_real]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcross1, hcross2, add_zero, zero_add,
      hcl_block, hq_block]
  unfold mixBehavior
  rw [Complex.ofReal_add]

/-- **Same-Dimension Pure-State Mixture Theorem (Theorem 16 core):**
Given any nonempty Alice support `Ω` (`N = |Ω|`), any normalized nonnegative response `R`,
any real-entry two-qubit POVMs `M_Q, N_Q` on `rhoQ`, and any `λ ∈ [0, 1]`, constructs a
**single pure state** `ρ = |Ψ_λ⟩⟨Ψ_λ|` on `ℂ^{N + 2} ⊗ ℂ^{N + 2}` (`ρ * ρ = ρ`, full Schmidt
rank `N + 2` whenever `0 < λ < 1`), projective Alice POVMs (when `M_Q` is projective), and
block-diagonal Bob POVMs realizing `mixBehavior (pDiagSupport Ω R) p_Q λ` identically. -/
theorem isQuantumDim_pureState_supportMix {X A K B : ℕ}
    {Ω : Finset (Fin X → Fin A)} (hΩ : Ω.Nonempty)
    {R : Fin K → (Fin X → Fin A) → Fin B → ℝ}
    (hR0 : ∀ y α b, 0 ≤ R y α b) (hR1 : ∀ y α, ∑ b : Fin B, R y α b = 1)
    {M_Q : Fin X → Fin A → Matrix (Fin 2) (Fin 2) ℂ}
    {N_Q : Fin K → Fin B → Matrix (Fin 2) (Fin 2) ℂ}
    (hMQ : ∀ x, IsPOVM (M_Q x)) (hNQ : ∀ y, IsPOVM (N_Q y))
    (hMQ_re : ∀ x a i j, (M_Q x a i j).im = 0)
    (hNQ_re : ∀ y b i j, (N_Q y b i j).im = 0)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let d := Ω.card + 2
    ∃ (ψ : Fin d × Fin d → ℂ)
      (M : Fin X → Fin A → Matrix (Fin d) (Fin d) ℂ)
      (N : Fin K → Fin B → Matrix (Fin d) (Fin d) ℂ),
      let ρ := Matrix.vecMulVec ψ (star ψ)
      IsDensityMatrix ρ ∧
      ρ * ρ = ρ ∧
      (0 < lam → lam < 1 → ∀ i : Fin d, 0 < (ψ (i, i)).re) ∧
      (∀ x, IsPOVM (M x)) ∧
      (∀ y, IsPOVM (N y)) ∧
      ((∀ x a, M_Q x a * M_Q x a = M_Q x a) → ∀ x a, M x a * M x a = M x a) ∧
      ∀ a b x y,
        (mixBehavior (pDiagSupport Ω R) (fun a b x y => bornQ (M_Q x a) (N_Q y b)) lam a b x y : ℂ)
          =
          (ρ * (M x a ⊗ₖ N y b)).trace := by
  intro d
  let N_sz : ℕ := Ω.card
  have hN_pos : 0 < N_sz := Finset.card_pos.mpr hΩ
  have hN_real_pos : (0 : ℝ) < (N_sz : ℝ) := Nat.cast_pos.mpr hN_pos
  let eΩ : {α // α ∈ Ω} ≃ Fin N_sz := Fintype.equivFinOfCardEq (Fintype.card_coe Ω)
  have haCl_sq : Real.sqrt ((1 - lam) / (N_sz : ℝ)) * Real.sqrt ((1 - lam) / (N_sz : ℝ)) =
      (1 - lam) / (N_sz : ℝ) :=
    Real.mul_self_sqrt (div_nonneg (by linarith) (le_of_lt hN_real_pos))
  have haQ_sq : Real.sqrt (lam / 2) * Real.sqrt (lam / 2) = lam / 2 :=
    Real.mul_self_sqrt (by linarith)
  let ψ : Fin d × Fin d → ℂ := pureStateSupportVec N_sz lam
  let M_cl : Fin X → Fin A → Matrix (Fin N_sz) (Fin N_sz) ℂ :=
    fun x a => Matrix.diagonal fun i => if (eΩ.symm i).val x = a then 1 else 0
  let N_cl : Fin K → Fin B → Matrix (Fin N_sz) (Fin N_sz) ℂ :=
    fun y b => Matrix.diagonal fun j => ((R y (eΩ.symm j).val b : ℝ) : ℂ)
  let M : Fin X → Fin A → Matrix (Fin d) (Fin d) ℂ :=
    fun x a => embedSquare (eClFin N_sz) (M_cl x a) + embedSquare (eQFin N_sz) (M_Q x a)
  let N : Fin K → Fin B → Matrix (Fin d) (Fin d) ℂ :=
    fun y b => embedSquare (eClFin N_sz) (N_cl y b) + embedSquare (eQFin N_sz) (N_Q y b)
  -- Shared norm-squared calculation `∑ p, star (ψ p) * ψ p = 1` (in scope for all subgoals)
  have hψ_norm : ∑ p : Fin d × Fin d, star (ψ p) * ψ p = 1 := by
    rw [Fintype.sum_prod_type]
    have hdiag : ∀ i : Fin d, ∑ j : Fin d, star (ψ (i, j)) * ψ (i, j) = star (ψ (i, i)) *
      ψ (i, i) := by
      intro i
      rw [Finset.sum_eq_single i]
      · intro j _ hj; simp [ψ, pureStateSupportVec, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hL : (∑ i : Fin N_sz, star (ψ (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl i))) *
        ψ (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl i))) = ((1 - lam : ℝ) : ℂ) := by
      have hterm : ∀ i : Fin N_sz,
          star (ψ (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl i))) *
            ψ (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl i)) =
          (((1 - lam) / (N_sz : ℝ) : ℝ) : ℂ) := fun i => by
        simp only [ψ, pureStateSupportVec, ↓reduceIte, Equiv.symm_apply_apply, Complex.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul, haCl_sq]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          mul_div_cancel₀ _ (ne_of_gt hN_real_pos)]
    have hR : (∑ j : Fin 2, star (ψ (finSumFinEquiv (Sum.inr j), finSumFinEquiv (Sum.inr j))) *
        ψ (finSumFinEquiv (Sum.inr j), finSumFinEquiv (Sum.inr j))) = ((lam : ℝ) : ℂ) := by
      have hterm : ∀ j : Fin 2,
          star (ψ (finSumFinEquiv (Sum.inr j), finSumFinEquiv (Sum.inr j))) *
            ψ (finSumFinEquiv (Sum.inr j), finSumFinEquiv (Sum.inr j)) =
          ((lam / 2 : ℝ) : ℂ) := fun j => by
        simp only [ψ, pureStateSupportVec, ↓reduceIte, Equiv.symm_apply_apply, Complex.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul, haQ_sq]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Fin.sum_univ_two, ← Complex.ofReal_add]
      congr 1; ring
    rw [hL, hR, ← Complex.ofReal_add]; simp
  have hsum_one_blocks : embedSquare (eClFin N_sz) (1 : Matrix (Fin N_sz) (Fin N_sz) ℂ) +
      embedSquare (eQFin N_sz) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    embedSquare_add_one_finSum N_sz
  refine ⟨ψ, M, N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. IsDensityMatrix ρ
    refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
    have hcomm : (∑ p : Fin d × Fin d, ψ p * star (ψ p)) = ∑ p : Fin d × Fin d, star (ψ p) * ψ p :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hcomm, hψ_norm]
  · -- 2. Pure state `ρ * ρ = ρ`
    ext p q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hrew : (∑ r : Fin d × Fin d, ψ p * star (ψ r) * (ψ r * star (ψ q))) =
        ψ p * (∑ r : Fin d × Fin d, star (ψ r) * ψ r) * star (ψ q) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, hψ_norm, mul_one]
  · -- 3. Full Schmidt rank `d = N + 2` for `0 < λ < 1`
    intro hlam_pos hlam_lt1 i
    simp only [ψ, pureStateSupportVec, ↓reduceIte]
    cases finSumFinEquiv.symm i with
    | inl _ =>
      simp only [Complex.ofReal_re]
      exact Real.sqrt_pos.mpr (div_pos (by linarith) hN_real_pos)
    | inr _ =>
      simp only [Complex.ofReal_re]
      exact Real.sqrt_pos.mpr (by linarith)
  · -- 4. `∀ x, IsPOVM (M x)`
    have hMcl_povm : ∀ x, IsPOVM (M_cl x) := fun x => by
      refine ⟨fun a => ?_, ?_⟩
      · have hdiag : M_cl x a = Matrix.diagonal fun i : Fin N_sz =>
            ((if (eΩ.symm i).val x = a then (1 : ℝ) else 0 : ℝ) : ℂ) := by
          ext i j; simp only [M_cl, Matrix.diagonal_apply]; split_ifs <;> simp
        rw [hdiag]; exact posSemidef_diagonal_ofReal fun i => by split_ifs <;> norm_num
      · ext i j; simp only [M_cl, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
    intro x
    refine ⟨fun a => (posSemidef_embedSquare (eClFin N_sz) ((hMcl_povm x).1 a)).add
      (posSemidef_embedSquare (eQFin N_sz) ((hMQ x).1 a)), ?_⟩
    have hsum : ∑ a : Fin A, M x a =
        embedSquare (eClFin N_sz) (∑ a : Fin A, M_cl x a) +
          embedSquare (eQFin N_sz) (∑ a : Fin A, M_Q x a) := by
      simp only [M, Finset.sum_add_distrib, embedSquare_sum]
    rw [hsum, (hMcl_povm x).2, (hMQ x).2, hsum_one_blocks]
  · -- 5. `∀ y, IsPOVM (N y)`
    have hNcl_povm : ∀ y, IsPOVM (N_cl y) := fun y => by
      refine ⟨fun b => posSemidef_diagonal_ofReal fun j => hR0 y (eΩ.symm j).val b, ?_⟩
      ext i j; simp only [N_cl, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, ← Complex.ofReal_sum, hR1 y (eΩ.symm i).val,
        Complex.ofReal_one]
      · simp [hij]
    intro y
    refine ⟨fun b => (posSemidef_embedSquare (eClFin N_sz) ((hNcl_povm y).1 b)).add
      (posSemidef_embedSquare (eQFin N_sz) ((hNQ y).1 b)), ?_⟩
    have hsum : ∑ b : Fin B, N y b =
        embedSquare (eClFin N_sz) (∑ b : Fin B, N_cl y b) +
          embedSquare (eQFin N_sz) (∑ b : Fin B, N_Q y b) := by
      simp only [N, Finset.sum_add_distrib, embedSquare_sum]
    rw [hsum, (hNcl_povm y).2, (hNQ y).2, hsum_one_blocks]
  · -- 6. Projectivity of Alice measurements `M x a * M x a = M x a`
    intro hMQ_proj x a
    have hMcl_proj : M_cl x a * M_cl x a = M_cl x a := by
      ext i j
      simp only [M_cl, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; split_ifs <;> simp
      · simp [hij]
    exact embedSquare_proj_add_finSum N_sz (M_cl x a) (M_Q x a) hMcl_proj (hMQ_proj x a)
  · -- 7. Exact Born rule: `Tr[(ψ ψᴴ) (M x a ⊗ N y b)] = (1 - λ) pDiagSupport + λ bornQ`
    intro a b x y
    exact pureState_supportMix_born hΩ hMQ_re hNQ_re h0 h1 eΩ a b x y

instance instNeZeroSettingBound22 : NeZero (settingBound 2 2) := ⟨by decide⟩

/-- **Theorem 16(1) (COMPLETE):** For `(2, 2, B)` (`K = 2`, all `B ≥ 2`), quantum sharpness is
realized by the maximally entangled two-qubit pure state `rhoQ` in optimal dimension `d = 2`
at `λ = 1`, with exact violation `F̃ = -1/5 < 0` and local models on every 1-setting subset. -/
theorem theorem16_case1_twoQubit {B : ℕ} [NeZero B] (hB : 2 ≤ B) :
    let F := facetFamilyTwo 2 le_rfl
    let p := pQTwo 2 B le_rfl hB
    IsQuantumDim 2 2 p ∧
    evalBell F p = -(1 : ℝ) / 5 ∧
    ¬ IsLocalOn Finset.univ p ∧
    ∀ y₀ : Fin (settingBound 2 2), IsLocalOn (Finset.univ.erase y₀) p := by
  intro F p
  have hQdim : IsQuantumDim 2 2 p := by
    refine ⟨by omega, by omega, rhoQ, aliceTwo 2 le_rfl, bobTwo 2 B le_rfl hB,
      isDensityMatrix_rhoQ,
      Fin.forall_fin_two.mpr ⟨isPOVM_padPOVM le_rfl isPOVM_pAr, isPOVM_padPOVM le_rfl isPOVM_pAc⟩,
      ?_, ?_⟩
    · intro y; unfold bobTwo
      cases (equivTwo 2 le_rfl).symm y with
      | inl ij =>
        rcases ij with ⟨i, j⟩; dsimp only; split_ifs
        · exact isPOVM_padPOVM hB isPOVM_pB1
        · exact isPOVM_padPOVM hB isPOVM_pDet1
        · exact isPOVM_padPOVM hB isPOVM_pDet0
      | inr u => cases u; exact isPOVM_padPOVM hB isPOVM_pB2
    · intro a b x y
      apply bornQ_ofReal_eq
      apply bornQ_im_zero_of_real_entries
      · revert x
        exact Fin.forall_fin_two.mpr
          ⟨real_entries_padPOVM le_rfl real_entries_pAr a,
           real_entries_padPOVM le_rfl real_entries_pAc a⟩
      · unfold bobTwo
        cases (equivTwo 2 le_rfl).symm y with
        | inl ij =>
          rcases ij with ⟨i, j⟩; dsimp only; split_ifs
          · exact real_entries_padPOVM hB real_entries_pB1 b
          · exact real_entries_padPOVM hB real_entries_pDet1 b
          · exact real_entries_padPOVM hB real_entries_pDet0 b
        | inr u => cases u; exact real_entries_padPOVM hB real_entries_pB2 b
  have heval : evalBell F p = -(1 : ℝ) / 5 := evalBell_pQTwo 2 B le_rfl hB
  have hnl : ¬ IsLocalOn Finset.univ p := fun hloc => by
    have hnn := evalBell_nonneg_of_isLocalOn F hloc
    rw [heval] at hnn; norm_num at hnn
  exact ⟨hQdim, heval, hnl, isLocalOn_pQTwo_two hB⟩

/-- **Theorem 16(2) (COMPLETE):** For ALL `A ≥ 3, B ≥ 2`, quantum sharpness on `K = (A - 1)^2 + 1`
is realized by a single full-Schmidt-rank pure state on `ℂ^{2A} ⊗ ℂ^{2A}` at `B`-independent
visibility `λ = 5 / (4A + 1)`, with exact violation `F̃ = -1 / (4A + 1) < 0` and explicit
closed-form local models on every deleted setting `S = [K] \ {y₀}`. -/
theorem theorem16_two_pureState {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (hB : 2 ≤ B) :
    let F := facetFamilyTwo A (by omega)
    let pRed : Behavior 2 A (settingBound 2 A) B :=
      mixBehavior (pDiagSupport (omegaRedTwo A) (respRBalanced (B := B) F))
        (pQTwo A B (by omega) hB) (optVisRedTwo A)
    IsQuantumDim (2 * A) (2 * A) pRed ∧
    evalBell F pRed = -(1 : ℝ) / (4 * (A : ℝ) + 1) ∧
    ¬ IsLocalOn Finset.univ pRed ∧
    ∀ y₀ : Fin (settingBound 2 A), IsLocalOn (Finset.univ.erase y₀) pRed := by
  intro F pRed
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam0 : 0 ≤ optVisRedTwo A :=
    by unfold optVisRedTwo; exact div_nonneg (by norm_num) (by linarith)
  have hlam1 : optVisRedTwo A ≤ 1 := by
    unfold optVisRedTwo
    rw [div_le_one₀ (by linarith)]
    have hA3 : (3 : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA
    linarith
  have hΩ_ne : (omegaRedTwo A).Nonempty := by
    let a1 : PosFin A := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
    exact ⟨pairFn a1.val 0, (pairFn_mem_omegaRedTwo a1).1⟩
  have hMQ_povm : ∀ x, IsPOVM (aliceTwo A (by omega) x) :=
    Fin.forall_fin_two.mpr ⟨isPOVM_padPOVM (by omega) isPOVM_pAr,
      isPOVM_padPOVM (by omega) isPOVM_pAc⟩
  have hNQ_povm : ∀ y, IsPOVM (bobTwo A B (by omega) hB y) := fun y => by
    unfold bobTwo
    cases (equivTwo A (by omega)).symm y with
    | inl ij =>
      rcases ij with ⟨i, j⟩; dsimp only; split_ifs
      · exact isPOVM_padPOVM hB isPOVM_pB1
      · exact isPOVM_padPOVM hB isPOVM_pDet1
      · exact isPOVM_padPOVM hB isPOVM_pDet0
    | inr u => cases u; exact isPOVM_padPOVM hB isPOVM_pB2
  have hMQ_re : ∀ x a i j, (aliceTwo A (by omega) x a i j).im = 0 := fun x a i j => by
    revert x; exact Fin.forall_fin_two.mpr
      ⟨real_entries_padPOVM (by omega) real_entries_pAr a i j,
       real_entries_padPOVM (by omega) real_entries_pAc a i j⟩
  have hNQ_re : ∀ y b i j, (bobTwo A B (by omega) hB y b i j).im = 0 := fun y b i j => by
    unfold bobTwo
    cases (equivTwo A (by omega)).symm y with
    | inl ij =>
      rcases ij with ⟨i', j'⟩; dsimp only; split_ifs
      · exact real_entries_padPOVM hB real_entries_pB1 b i j
      · exact real_entries_padPOVM hB real_entries_pDet1 b i j
      · exact real_entries_padPOVM hB real_entries_pDet0 b i j
    | inr u => cases u; exact real_entries_padPOVM hB real_entries_pB2 b i j
  have hpure := isQuantumDim_pureState_supportMix hΩ_ne (respRBalanced_nonneg F)
    (sum_respRBalanced F hB) hMQ_povm hNQ_povm hMQ_re hNQ_re hlam0 hlam1
  rcases hpure with ⟨ψ, M, N, hρ, _, _, hM, hN, _, hborn⟩
  have hdim_eq : (omegaRedTwo A).card + 2 = 2 * A := dim_omegaRedTwo (by omega)
  have hQdim : IsQuantumDim (2 * A) (2 * A) pRed := by
    rw [← hdim_eq]
    exact ⟨by omega, by omega, Matrix.vecMulVec ψ (star ψ), M, N, hρ, hM, hN, hborn⟩
  have heval : evalBell F pRed = -(1 : ℝ) / (4 * (A : ℝ) + 1) := by
    have hp0 : evalBell F (pDiagSupport (omegaRedTwo A) (respRBalanced (B := B) F)) = 0 :=
      evalBell_pDiagSupport_eq_zero F hΩ_ne (sum_respRBalanced F hB) (sum_pos_respRBalanced_mul_ell
        F hB)
    have hpQ : evalBell F (pQTwo A B (by omega) hB) = -(1 : ℝ) / 5 :=
      evalBell_pQTwo A B (by omega) hB
    rw [evalBell_mixBehavior_of_facet_and_chsh F hp0 hpQ (optVisRedTwo A)]
    unfold optVisRedTwo; ring
  have hnl : ¬ IsLocalOn Finset.univ pRed := fun hloc => by
    have hnn := evalBell_nonneg_of_isLocalOn F hloc
    rw [heval] at hnn
    have hneg : -(1 : ℝ) / (4 * (A : ℝ) + 1) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by linarith)
    linarith
  have hloc : ∀ y₀ : Fin (settingBound 2 A), IsLocalOn (Finset.univ.erase y₀) pRed := fun y₀ => by
    have hle : optVisRedTwo A ≤
        5 / (5 + ((omegaRedTwo A).card : ℝ) * (if true then (2 : ℝ) else (B : ℝ))) := by
      simp only [↓reduceIte, optVisRedTwo_eq_formula (by omega : 2 ≤ A)]
      exact le_rfl
    exact isLocalOn_mixTwo_support hA hB (omegaRedTwo A) pairFn_mem_omegaRedTwo true hlam0 hle y₀
  exact ⟨hQdim, heval, hnl, hloc⟩

/-- **Theorem 16(3) (pure-state realization & nonlocality in dimension `K + 1`):**
For ALL `X ≥ 3, A ≥ 2, B ≥ 2`, `pRedMulti` at `λ = 5 / (2K + 3)` is realized by a single
full-Schmidt-rank pure state on `ℂ^{K+1} ⊗ ℂ^{K+1}` with exact violation `F̃ = -1 / (2K +
  3) < 0`. -/
theorem theorem16_multi_pureState_nonlocal {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    [NeZero (settingBound X A)] (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    let F := facetFamilyMulti X A hX hA
    let pRed : Behavior X A (settingBound X A) B :=
      mixBehavior (pDiagSupport (omegaRedMulti X A hX hA) (respRBalanced (B := B) F))
        (pQMulti X A B hX hA hB) (optVisRedMulti X A)
    IsQuantumDim (settingBound X A + 1) (settingBound X A + 1) pRed ∧
    evalBell F pRed = -(1 : ℝ) / (2 * (settingBound X A : ℝ) + 3) ∧
    ¬ IsLocalOn Finset.univ pRed := by
  intro F pRed
  have hK5 : 5 ≤ settingBound X A := settingBound_ge_five (by omega) hA (by omega)
  have hK_real : (5 : ℝ) ≤ (settingBound X A : ℝ) := Nat.cast_le.mpr hK5
  have hlam0 : 0 ≤ optVisRedMulti X A := by
    unfold optVisRedMulti; exact div_nonneg (by norm_num) (by linarith)
  have hlam1 : optVisRedMulti X A ≤ 1 := by
    unfold optVisRedMulti; rw [div_le_one₀ (by linarith)]; linarith
  have hΩ_ne : (omegaRedMulti X A hX hA).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [card_omegaRedMulti hX hA]; omega
  have hMQ_povm : ∀ x, IsPOVM (aliceMulti X A hA x) := fun x => by
    unfold aliceMulti; split_ifs
    · exact isPOVM_padPOVM hA isPOVM_pAc
    · exact isPOVM_padPOVM hA isPOVM_pAr
    · exact isPOVM_padPOVM hA isPOVM_pDet0
  have hNQ_povm : ∀ y, IsPOVM (bobMulti X A B hX hA hB y) := fun y => by
    unfold bobMulti
    cases (equivMulti hX hA).symm y with
    | inl i =>
      dsimp only; split_ifs
      · exact isPOVM_padPOVM hB isPOVM_pDet1
      · exact isPOVM_padPOVM hB isPOVM_pB1
      · exact isPOVM_padPOVM hB isPOVM_pDet0
    | inr u =>
      dsimp only; split_ifs
      · exact isPOVM_padPOVM hB isPOVM_pB2
      · exact isPOVM_padPOVM hB isPOVM_pDet0
  have hMQ_re : ∀ x a i j, (aliceMulti X A hA x a i j).im = 0 := fun x a i j => by
    unfold aliceMulti; split_ifs
    · exact real_entries_padPOVM hA real_entries_pAc a i j
    · exact real_entries_padPOVM hA real_entries_pAr a i j
    · exact real_entries_padPOVM hA real_entries_pDet0 a i j
  have hNQ_re : ∀ y b i j, (bobMulti X A B hX hA hB y b i j).im = 0 := fun y b i j => by
    unfold bobMulti
    cases (equivMulti hX hA).symm y with
    | inl i' =>
      dsimp only; split_ifs
      · exact real_entries_padPOVM hB real_entries_pDet1 b i j
      · exact real_entries_padPOVM hB real_entries_pB1 b i j
      · exact real_entries_padPOVM hB real_entries_pDet0 b i j
    | inr u =>
      dsimp only; split_ifs
      · exact real_entries_padPOVM hB real_entries_pB2 b i j
      · exact real_entries_padPOVM hB real_entries_pDet0 b i j
  have hpure := isQuantumDim_pureState_supportMix hΩ_ne (respRBalanced_nonneg F)
    (sum_respRBalanced F hB) hMQ_povm hNQ_povm hMQ_re hNQ_re hlam0 hlam1
  rcases hpure with ⟨ψ, M, N, hρ, _, _, hM, hN, _, hborn⟩
  have hdim_eq : (omegaRedMulti X A hX hA).card + 2 = settingBound X A + 1 :=
    dim_omegaRedMulti hX hA
  have hQdim : IsQuantumDim (settingBound X A + 1) (settingBound X A + 1) pRed := by
    rw [← hdim_eq]
    exact ⟨by omega, by omega, Matrix.vecMulVec ψ (star ψ), M, N, hρ, hM, hN, hborn⟩
  have heval : evalBell F pRed = -(1 : ℝ) / (2 * (settingBound X A : ℝ) + 3) := by
    have hp0 : evalBell F (pDiagSupport (omegaRedMulti X A hX hA) (respRBalanced (B := B) F)) = 0 :=
      evalBell_pDiagSupport_eq_zero F hΩ_ne (sum_respRBalanced F hB) (sum_pos_respRBalanced_mul_ell
        F hB)
    have hpQ : evalBell F (pQMulti X A B hX hA hB) = -(1 : ℝ) / 5 := evalBell_pQMulti X A B hX hA hB
    rw [evalBell_mixBehavior_of_facet_and_chsh F hp0 hpQ (optVisRedMulti X A)]
    unfold optVisRedMulti; ring
  have hnl : ¬ IsLocalOn Finset.univ pRed := fun hloc => by
    have hnn := evalBell_nonneg_of_isLocalOn F hloc
    rw [heval] at hnn
    have hneg : -(1 : ℝ) / (2 * (settingBound X A : ℝ) + 3) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by linarith)
    linarith
  exact ⟨hQdim, heval, hnl⟩


end SharpBell

end

end Papers.bell_setting_bound
