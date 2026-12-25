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

public import Papers.bell_setting_bound.FacetCore

/-!
# Two-Setting Facet Construction (`X = 2`, `A ≥ 2`) — Proposition 5

Complete, self-contained construction of the `X = 2` facet family on
`SettingTwo A = (PosFin A × PosFin A) ⊕ Unit` of cardinality
`(A - 1)^2 + 1 = A^2 - 2(A - 1) = settingBound 2 A`, proving conditions
**(A0)**, **(A1)**, and **(A2)** uniformly for all `A ≥ 2`.
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators

/-- Structured labels for Bob's `K = (A - 1)^2 + 1` settings when `X = 2`. -/
abbrev SettingTwo (A : ℕ) [NeZero A] := (PosFin A × PosFin A) ⊕ Unit

lemma card_posFin {A : ℕ} [NeZero A] : Fintype.card (PosFin A) = A - 1 := by
  have h1 : Fintype.card (PosFin A) =
      Fintype.card (Fin A) - Fintype.card {i : Fin A // i = 0} :=
    Fintype.card_subtype_compl (fun i : Fin A => i = 0)
  have h0 : Fintype.card {i : Fin A // i = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, rfl⟩, fun ⟨i, hi⟩ => Subtype.ext hi⟩
  rw [h1, h0, Fintype.card_fin]

lemma card_settingTwo {A : ℕ} [NeZero A] (hA : 2 ≤ A) :
    Fintype.card (SettingTwo A) = settingBound 2 A := by
  simp only [SettingTwo, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, card_posFin,
    settingBound]
  have h1 : 1 ≤ A := by omega
  have hle : 2 * (A - 1) ≤ A ^ 2 := by
    have := mul_sub_one_add_two_le_pow (X := 2) (A := A) le_rfl hA
    omega
  zify [hle, h1]
  ring

/-- Canonical bijection between `SettingTwo A` and `Fin (settingBound 2 A)`. -/
noncomputable def equivTwo (A : ℕ) [NeZero A] (hA : 2 ≤ A) :
    SettingTwo A ≃ Fin (settingBound 2 A) :=
  Fintype.equivFinOfCardEq (card_settingTwo hA)

/-- Raw coefficient functions `ℓ_{(i,j)}` and `ℓ_*` on `SettingTwo A`. -/
def ellTwoRaw {A : ℕ} [NeZero A] (s : SettingTwo A) (α : Fin 2 → Fin A) : ℝ :=
  match s with
  | Sum.inl (i, j) =>
      -(if α 0 = i.val then (1 : ℝ) else 0) + (if α 1 = j.val then (1 : ℝ) else 0)
  | Sum.inr () =>
      (if α 0 ≠ 0 then (1 : ℝ) else 0) + (if α 1 ≠ 0 then (1 : ℝ) else 0) - 1

/-- Auxiliary definition `cTwoRaw` in `FacetTwo`. -/
def cTwoRaw {A : ℕ} [NeZero A] (s : SettingTwo A) : ℝ :=
  match s with
  | Sum.inl _ => 0
  | Sum.inr () => -1

/-- Auxiliary definition `uTwoRaw` in `FacetTwo`. -/
def uTwoRaw {A : ℕ} [NeZero A] (s : SettingTwo A) (x : Fin 2) (a : Fin A) : ℝ :=
  match s with
  | Sum.inl (i, j) =>
      if x = 0 then (if a = i.val then -1 else 0) else (if a = j.val then 1 else 0)
  | Sum.inr () =>
      if a ≠ 0 then 1 else 0

lemma uTwoRaw_zero {A : ℕ} [NeZero A] (s : SettingTwo A) (x : Fin 2) :
    uTwoRaw s x 0 = 0 := by
  cases s with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    simp only [uTwoRaw]
    split_ifs with hx h0 h1
    · exact absurd h0.symm i.property
    · rfl
    · exact absurd h1.symm j.property
    · rfl
  | inr u =>
    cases u; simp [uTwoRaw]

lemma ellTwoRaw_eq {A : ℕ} [NeZero A] (s : SettingTwo A) (α : Fin 2 → Fin A) :
    ellTwoRaw s α = cTwoRaw s + ∑ x : Fin 2, uTwoRaw s x (α x) := by
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases s with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    simp only [ellTwoRaw, cTwoRaw, uTwoRaw, ↓reduceIte, h10]
    split_ifs <;> ring
  | inr u =>
    cases u
    simp only [ellTwoRaw, cTwoRaw, uTwoRaw]
    ring

lemma min_ellTwoRaw_pair {A : ℕ} [NeZero A] (i j : PosFin A) (α : Fin 2 → Fin A) :
    min 0 (ellTwoRaw (Sum.inl (i, j)) α) =
      if α 0 = i.val ∧ α 1 ≠ j.val then (-1 : ℝ) else 0 := by
  simp only [ellTwoRaw]
  by_cases h0 : α 0 = i.val <;> by_cases h1 : α 1 = j.val <;> simp [h0, h1]

lemma min_ellTwoRaw_star {A : ℕ} [NeZero A] (α : Fin 2 → Fin A) :
    min 0 (ellTwoRaw (Sum.inr ()) α) =
      if α 0 = 0 ∧ α 1 = 0 then (-1 : ℝ) else 0 := by
  simp only [ellTwoRaw]
  by_cases h0 : α 0 = 0 <;> by_cases h1 : α 1 = 0 <;> simp [h0, h1]

/-- Helper: pair function `(a₀, a₁) ↦ (Fin 2 → Fin A)`. -/
def pairFn {A : ℕ} (a₀ a₁ : Fin A) : Fin 2 → Fin A :=
  Fin.cons a₀ (Fin.cons a₁ finZeroElim)

@[simp] lemma pairFn_zero {A : ℕ} (a₀ a₁ : Fin A) : pairFn a₀ a₁ 0 = a₀ := rfl
@[simp] lemma pairFn_one {A : ℕ} (a₀ a₁ : Fin A) : pairFn a₀ a₁ 1 = a₁ := rfl

lemma eq_pairFn {A : ℕ} (α : Fin 2 → Fin A) : α = pairFn (α 0) (α 1) := by
  ext x; fin_cases x <;> rfl

lemma facetFamilyTwo_prop_ii (A : ℕ) [NeZero A] (hA : 2 ≤ A)
    (lam : Fin (settingBound 2 A) → ℝ)
    (hadd : IsAdditive (fun α => ∑ y : Fin (settingBound 2 A),
      lam y * min 0 (ellTwoRaw ((equivTwo A hA).symm y) α))) :
    ∀ y₁ y₂, lam y₁ = lam y₂ := by
  let e := equivTwo A hA
  rcases hadd with ⟨f₀, vx, hvx⟩
  dsimp only at hvx
  have hdelta_zero : ∀ i j : PosFin A,
      (∑ y : Fin (settingBound 2 A),
        lam y * (min 0 (ellTwoRaw (e.symm y) (pairFn i.val j.val))
               - min 0 (ellTwoRaw (e.symm y) (pairFn i.val 0))
               - min 0 (ellTwoRaw (e.symm y) (pairFn 0 j.val))
               + min 0 (ellTwoRaw (e.symm y) (pairFn 0 0)))) = 0 := by
    intro i j
    have h1 := hvx (pairFn i.val j.val)
    have h2 := hvx (pairFn i.val 0)
    have h3 := hvx (pairFn 0 j.val)
    have h4 := hvx (pairFn 0 0)
    rw [Fin.sum_univ_two] at h1 h2 h3 h4
    simp only [pairFn_zero, pairFn_one] at h1 h2 h3 h4
    have hcomb :
        (∑ y : Fin (settingBound 2 A), lam y * min 0 (ellTwoRaw (e.symm y) (pairFn i.val j.val)))
      - (∑ y : Fin (settingBound 2 A), lam y * min 0 (ellTwoRaw (e.symm y) (pairFn i.val 0)))
      - (∑ y : Fin (settingBound 2 A), lam y * min 0 (ellTwoRaw (e.symm y) (pairFn 0 j.val)))
      + (∑ y : Fin (settingBound 2 A), lam y * min 0 (ellTwoRaw (e.symm y) (pairFn 0 0))) = 0 := by
      linarith
    trans (∑ y : Fin (settingBound 2 A), lam y * min 0 (ellTwoRaw (e.symm y) (pairFn i.val j.val)))
        - (∑ y : Fin (settingBound 2 A), lam y * min 0 (ellTwoRaw (e.symm y) (pairFn i.val 0)))
        - (∑ y : Fin (settingBound 2 A), lam y * min 0 (ellTwoRaw (e.symm y) (pairFn 0 j.val)))
        + (∑ y : Fin (settingBound 2 A), lam y * min 0 (ellTwoRaw (e.symm y) (pairFn 0 0)))
    · simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    · exact hcomb
  have hpair_eq_star : ∀ i j : PosFin A, lam (e (Sum.inl (i, j))) = lam (e (Sum.inr ())) := by
    intro i j
    have hd := hdelta_zero i j
    rw [← Equiv.sum_comp e] at hd
    simp only [Equiv.symm_apply_apply] at hd
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
      show (default : Unit) = () from rfl] at hd
    have hstar :
        min 0 (ellTwoRaw (Sum.inr ()) (pairFn i.val j.val))
      - min 0 (ellTwoRaw (Sum.inr ()) (pairFn i.val 0))
      - min 0 (ellTwoRaw (Sum.inr ()) (pairFn 0 j.val))
      + min 0 (ellTwoRaw (Sum.inr ()) (pairFn (0 : Fin A) 0)) = -1 := by
      simp [min_ellTwoRaw_star, i.property, j.property]
    have hkl : ∀ k l : PosFin A,
        min 0 (ellTwoRaw (Sum.inl (k, l)) (pairFn i.val j.val))
      - min 0 (ellTwoRaw (Sum.inl (k, l)) (pairFn i.val 0))
      - min 0 (ellTwoRaw (Sum.inl (k, l)) (pairFn 0 j.val))
      + min 0 (ellTwoRaw (Sum.inl (k, l)) (pairFn 0 0)) =
      if k = i ∧ l = j then (1 : ℝ) else 0 := by
      intro k l
      simp only [min_ellTwoRaw_pair, pairFn_zero, pairFn_one, k.property.symm, l.property.symm,
        false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
      by_cases hk : k = i <;> by_cases hl : l = j
      · subst hk; subst hl; simp
      · subst hk
        have hne : j.val ≠ l.val := fun h => hl (Subtype.ext h.symm)
        simp [hne, hl]
      · have hne : i.val ≠ k.val := fun h => hk (Subtype.ext h.symm)
        simp [hne, hk]
      · have hne : i.val ≠ k.val := fun h => hk (Subtype.ext h.symm)
        simp [hne, hk]
    simp_rw [hstar, hkl] at hd
    have hsum_kl :
        (∑ k : PosFin A, ∑ l : PosFin A,
          lam (e (Sum.inl (k, l))) * if k = i ∧ l = j then (1 : ℝ) else 0) =
        lam (e (Sum.inl (i, j))) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_kl] at hd
    linarith
  intro y₁ y₂
  have heq_star : ∀ y : Fin (settingBound 2 A), lam y = lam (e (Sum.inr ())) := by
    intro y
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    rw [hy]
    cases e.symm y with
    | inl ij => exact hpair_eq_star ij.1 ij.2
    | inr u => cases u; rfl
  rw [heq_star y₁, heq_star y₂]

/-- Complete self-contained construction of Proposition 5 (`X = 2, A ≥ 2`). -/
noncomputable def facetFamilyTwo (A : ℕ) [NeZero A] (hA : 2 ≤ A)
    [NeZero (settingBound 2 A)] : FacetFamily 2 A (settingBound 2 A) := by
  let e := equivTwo A hA
  refine
    { ell := fun y α => ellTwoRaw (e.symm y) α
      c := fun y => cTwoRaw (e.symm y)
      u := fun y x a => uTwoRaw (e.symm y) x a
      u_zero := fun y x => uTwoRaw_zero (e.symm y) x
      ell_eq := fun y α => ellTwoRaw_eq (e.symm y) α
      g₀ := 1
      gx := fun x a =>
        if x = 0 then (if a ≠ 0 then (A : ℝ) - 2 else 0)
        else (if a ≠ 0 then -1 else 0)
      gx_zero := fun x => by simp
      g_eq := ?_
      exists_neg := ?_
      prop_i := ?_
      prop_ii := ?_ }
  · -- g_eq: - ∑ y, min 0 (ℓ_y α) = 1 + (A - 2) r - c
    intro α
    rw [Equiv.sum_comp e.symm (fun s : SettingTwo A => min 0 (ellTwoRaw s α))]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
      show (default : Unit) = () from rfl]
    simp_rw [min_ellTwoRaw_pair, min_ellTwoRaw_star]
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]
    have hcard : (Fintype.card (PosFin A) : ℝ) = (A : ℝ) - 1 := by
      rw [card_posFin]
      have h1 : 1 ≤ A := by omega
      rw [Nat.cast_sub h1]; simp
    by_cases h0 : α 0 = 0
    · have hpair : (∑ i : PosFin A, ∑ j : PosFin A,
          if α 0 = i.val ∧ α 1 ≠ j.val then (-1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [h0]; simp [i.property.symm]
      rw [hpair]
      by_cases h1 : α 1 = 0 <;> simp [h0, h1]
    · have hpair : (∑ i : PosFin A, ∑ j : PosFin A,
          if α 0 = i.val ∧ α 1 ≠ j.val then (-1 : ℝ) else 0) =
          ∑ j : PosFin A, if α 1 ≠ j.val then (-1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single ⟨α 0, h0⟩]
        · simp
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : α 0 ≠ i.val := fun h => hi (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpair]
      by_cases h1 : α 1 = 0
      · have hj : (∑ j : PosFin A, if α 1 ≠ j.val then (-1 : ℝ) else 0) = -((A : ℝ) - 1) := by
          have : ∀ j : PosFin A, (if α 1 ≠ j.val then (-1 : ℝ) else 0) = -1 := fun j => by
            rw [h1]; simp [j.property.symm]
          simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          ring
        rw [hj]; simp [h0, h1]; ring
      · have hj : (∑ j : PosFin A, if α 1 ≠ j.val then (-1 : ℝ) else 0) = -((A : ℝ) - 2) := by
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun j : PosFin A => if α 1 ≠ j.val then (-1 : ℝ) else 0)
            (Finset.mem_univ (⟨α 1, h1⟩ : PosFin A))
          have hself : (if α 1 ≠ (⟨α 1, h1⟩ : PosFin A).val then (-1 : ℝ) else 0) = 0 := by simp
          have hrest : (∑ j ∈ Finset.univ.erase (⟨α 1, h1⟩ : PosFin A),
              if α 1 ≠ j.val then (-1 : ℝ) else 0) =
              ((Finset.univ.erase (⟨α 1, h1⟩ : PosFin A)).card : ℝ) * (-1) := by
            have : ∀ j ∈ Finset.univ.erase (⟨α 1, h1⟩ : PosFin A),
                (if α 1 ≠ j.val then (-1 : ℝ) else 0) = -1 := by
              intro j hj
              have hne : α 1 ≠ j.val := fun h => (Finset.ne_of_mem_erase hj) (Subtype.ext h.symm)
              simp [hne]
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
          rw [← hsplit, hself, zero_add, hrest, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, card_posFin]
          have h2 : 1 ≤ A - 1 := by omega
          have h1' : 1 ≤ A := by omega
          rw [Nat.cast_sub h2, Nat.cast_sub h1']
          simp; ring
        rw [hj]; simp [h0, h1]
  · -- exists_neg
    intro y
    cases e.symm y with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      refine ⟨pairFn i.val 0, ?_⟩
      simp only [ellTwoRaw, pairFn_zero, pairFn_one, j.property.symm, ↓reduceIte]
      norm_num
    | inr u =>
      cases u
      refine ⟨pairFn 0 0, ?_⟩
      simp only [ellTwoRaw, pairFn_zero, pairFn_one, ne_eq, not_true_eq_false, ↓reduceIte]
      norm_num
  · -- prop_i (self-contained uniform proof for all A ≥ 2)
    intro y h hh htie
    rcases hh with ⟨h₀, ux, hux⟩
    let U : Fin A → ℝ := fun a => h₀ + ux 0 a
    let V : Fin A → ℝ := fun b => ux 1 b
    have hUV : ∀ a b, h (pairFn a b) = U a + V b := fun a b => by
      rw [hux (pairFn a b), Fin.sum_univ_two]; simp [U, V]; ring
    cases hsy : e.symm y with
    | inl ij =>
      rw [hsy] at htie
      rcases ij with ⟨i, j⟩
      have htie' : ∀ a b, ellTwoRaw (Sum.inl (i, j)) (pairFn a b) = 0 → U a + V b = 0 := by
        intro a b hab
        rw [← hUV]
        exact htie (pairFn a b) hab
      have h00 : U 0 + V 0 = 0 := htie' 0 0 (by simp [ellTwoRaw, i.property.symm, j.property.symm])
      have hU : ∀ a, a ≠ i.val → U a = U 0 := fun a ha => by
        have h1 : U a + V 0 = 0 := htie' a 0 (by simp [ellTwoRaw, ha, j.property.symm])
        linarith
      have hV : ∀ b, b ≠ j.val → V b = V 0 := fun b hb => by
        have h1 : U 0 + V b = 0 := htie' 0 b (by simp [ellTwoRaw, i.property.symm, hb])
        linarith
      have hij : U i.val + V j.val = 0 := htie' i.val j.val (by simp [ellTwoRaw])
      refine ⟨-(U i.val - U 0), fun α => ?_⟩
      rw [eq_pairFn α, hUV]
      simp only [ellTwoRaw, pairFn_zero, pairFn_one]
      by_cases ha : α 0 = i.val <;> by_cases hb : α 1 = j.val
      · rw [ha, hb]; simp; linarith
      · rw [ha, hV (α 1) hb]; simp [hb]; linarith
      · rw [hU (α 0) ha, hb]; simp [ha]; linarith
      · rw [hU (α 0) ha, hV (α 1) hb]; simp [ha, hb]; linarith
    | inr u =>
      cases u
      rw [hsy] at htie
      have htie' : ∀ a b, ellTwoRaw (Sum.inr ()) (pairFn a b) = 0 → U a + V b = 0 := by
        intro a b hab
        rw [← hUV]
        exact htie (pairFn a b) hab
      have hU : ∀ a, a ≠ 0 → U a = -V 0 := fun a ha => by
        have h1 : U a + V 0 = 0 := htie' a 0 (by simp [ellTwoRaw, ha])
        linarith
      have hV : ∀ b, b ≠ 0 → V b = -U 0 := fun b hb => by
        have h1 : U 0 + V b = 0 := htie' 0 b (by simp [ellTwoRaw, hb])
        linarith
      refine ⟨-(U 0 + V 0), fun α => ?_⟩
      rw [eq_pairFn α, hUV]
      simp only [ellTwoRaw, pairFn_zero, pairFn_one]
      by_cases ha : α 0 = 0 <;> by_cases hb : α 1 = 0
      · rw [ha, hb]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; ring
      · rw [ha, hV (α 1) hb]; simp only [hb, ne_eq, not_true_eq_false, not_false_eq_true,
        ↓reduceIte]; ring
      · rw [hU (α 0) ha, hb]; simp only [ha, ne_eq, not_true_eq_false, not_false_eq_true,
        ↓reduceIte]; ring
      · rw [hU (α 0) ha, hV (α 1) hb]; simp only [ha, hb, ne_eq, not_false_eq_true,
        ↓reduceIte]; ring
  · exact facetFamilyTwo_prop_ii A hA

end SharpBell

end

end Papers.bell_setting_bound
