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

public import Papers.bell_setting_bound.StrengtheningVisibilityPrimal1

/-!
# StrengtheningVisibility

Part of the Lean 4 formalization of `other/bell-setting-bound` (Hexagon `2612.03323v1`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! #### Complete Closed-Form Primal Sufficiency & Exact Optimality for ALL `X = 2, A ≥ 2, B ≥ 2` -/

/-- Involution swapping `0` and `v.1` on `Fin B` (avoids `ZMod` modular arithmetic while
giving an exact uniform marginal on `Fin B` with `swap0v v 0 = v.1`). -/
def swap0v {B : ℕ} [NeZero B] (v : PosFin B) (u : Fin B) : Fin B :=
  if u = 0 then v.val else if u = v.val then 0 else u

lemma swap0v_zero {B : ℕ} [NeZero B] (v : PosFin B) : swap0v v 0 = v.val := by
  simp [swap0v]

lemma swap0v_involutive {B : ℕ} [NeZero B] (v : PosFin B) (u : Fin B) :
    swap0v v (swap0v v u) = u := by
  unfold swap0v
  by_cases h0 : u = 0
  · subst h0; simp [v.property]
  · by_cases hv : u = v.val
    · subst hv; simp [v.property]
    · simp [h0, hv]

lemma sum_swap0v_indicator {B : ℕ} [NeZero B] (v : PosFin B) (b : Fin B) :
    (∑ u : Fin B, if swap0v v u = b then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single (swap0v v b)]
  · simp [swap0v_involutive]
  · intro u _ hu
    have hne : swap0v v u ≠ b := fun h => hu (by rw [← h, swap0v_involutive])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Shift predicate `T_shift` for `X = 2`: pair settings `(i₀, j)` with `j ≠ j₀`. -/
private noncomputable def inShiftTwo {A : ℕ} [NeZero A] (hA : 3 ≤ A) (i₀ j₀ : PosFin A)
    {y₀ : Fin (settingBound 2 A)} (y : Finset.univ.erase y₀) : Prop :=
  match (equivTwo A (by omega)).symm y.val with
  | Sum.inl (i, j) => i = i₀ ∧ j ≠ j₀
  | Sum.inr () => False

private noncomputable instance instDecidableInShiftTwo {A : ℕ} [NeZero A] (hA : 3 ≤ A)
    (i₀ j₀ : PosFin A) {y₀ : Fin (settingBound 2 A)} (y : Finset.univ.erase y₀) :
    Decidable (inShiftTwo hA i₀ j₀ y) := by
  unfold inShiftTwo; cases (equivTwo A (by omega)).symm y.val <;> infer_instance

/-- Step 2b 4-point cancellation identity for `X = 2`. -/
private lemma mixTwo_delta_id {A B : ℕ} [NeZero A] [NeZero B]
    (hA : 3 ≤ A) (hB : 2 ≤ B) (i₀ j₀ : PosFin A)
    {y₀ : Fin (settingBound 2 A)} (y2 : Finset.univ.erase y₀)
    (hy2_not : ¬ inShiftTwo hA i₀ j₀ y2)
    (σ : PosFin B) (a : Fin A) (b : Fin B) (x : Fin 2) (y : Finset.univ.erase y₀) :
    let βSig : Finset.univ.erase y₀ → Fin B := fun y' => if inShiftTwo hA i₀ j₀ y' then σ.val else 0
    let βSigStar : Finset.univ.erase y₀ → Fin B := Function.update βSig y2 ⟨1, by omega⟩
    ((if (0 : Fin A) = a then (1 : ℝ) else 0) * (if (0 : Fin B) = b then (1 : ℝ) else 0) -
     (if (0 : Fin A) = a then (1 : ℝ) else 0) *
       (if Function.update (fun _ : Finset.univ.erase y₀ => (0 : Fin B)) y2 ⟨1, by omega⟩ y = b
        then (1 : ℝ) else 0)) =
    (if pairFn i₀.val 0 x = a then (1 : ℝ) else 0) * (if βSig y = b then (1 : ℝ) else 0) +
    (if pairFn 0 j₀.val x = a then (1 : ℝ) else 0) * (if βSig y = b then (1 : ℝ) else 0) -
    (if pairFn i₀.val j₀.val x = a then (1 : ℝ) else 0) * (if βSig y = b then (1 : ℝ) else 0) -
    (if pairFn 0 0 x = a then (1 : ℝ) else 0) * (if βSigStar y = b then (1 : ℝ) else 0) := by
  intro βSig βSigStar
  have hAlice_eq :
      (if pairFn i₀.val 0 x = a then (1 : ℝ) else 0) +
      (if pairFn 0 j₀.val x = a then (1 : ℝ) else 0) -
      (if pairFn i₀.val j₀.val x = a then (1 : ℝ) else 0) =
      (if pairFn 0 0 x = a then (1 : ℝ) else 0) := by
    have hx01 : x = 0 ∨ x = 1 := by
      have hlt := x.isLt
      by_cases h : x.val = 0
      · left; exact Fin.ext h
      · right; exact Fin.ext (show x.val = 1 by omega)
    rcases hx01 with rfl | rfl
    · simp only [pairFn_zero]
      by_cases h1 : i₀.val = a <;> by_cases h2 : (0 : Fin A) = a <;> simp [h1, h2]
    · simp only [pairFn_one]
      by_cases h1 : j₀.val = a <;> by_cases h2 : (0 : Fin A) = a <;> simp [h1, h2]
  have hα00_x : pairFn (0 : Fin A) 0 x = 0 := by fin_cases x <;> rfl
  rw [hα00_x] at hAlice_eq
  by_cases hy2 : y = y2
  · rw [hy2]
    have hβ0 : βSig y2 = 0 := by simp [βSig, hy2_not]
    have hβ1 : βSigStar y2 = ⟨1, by omega⟩ := by simp [βSigStar]
    simp only [Function.update_self, hβ0, hβ1, hα00_x]
    have hmul : ((if pairFn i₀.val 0 x = a then (1 : ℝ) else 0) +
        (if pairFn 0 j₀.val x = a then (1 : ℝ) else 0) -
        (if pairFn i₀.val j₀.val x = a then (1 : ℝ) else 0)) *
          (if (0 : Fin B) = b then (1 : ℝ) else 0) =
        (if (0 : Fin A) = a then (1 : ℝ) else 0) * (if (0 : Fin B) = b then (1 : ℝ) else 0) :=
      congrArg (· * _) hAlice_eq
    linarith
  · have hβs : βSigStar y = βSig y := Function.update_of_ne hy2 _ _
    simp only [Function.update_of_ne hy2, sub_self, hβs, hα00_x]
    have hmul : ((if pairFn i₀.val 0 x = a then (1 : ℝ) else 0) +
        (if pairFn 0 j₀.val x = a then (1 : ℝ) else 0) -
        (if pairFn i₀.val j₀.val x = a then (1 : ℝ) else 0) -
        (if (0 : Fin A) = a then (1 : ℝ) else 0)) *
        (if βSig y = b then (1 : ℝ) else 0) = 0 := by
      rw [hAlice_eq, sub_self, zero_mul]
    linarith

/-- Tie-breaking branch of the comonotonic coupling for `X = 2`. -/
private noncomputable def gCoupTwoTie {A B : ℕ} [NeZero A] [NeZero B]
    (hA : 3 ≤ A) (i₀ j₀ : PosFin A) {y₀ : Fin (settingBound 2 A)} :
    (balanced : Bool) → (Fin 2 → Fin A) → Fin (if balanced then 2 else B) → PosFin B →
    Finset.univ.erase y₀ → Fin B
  | true, α, u2, v, y =>
    if α = pairFn 0 j₀.val ∧ inShiftTwo hA i₀ j₀ y then
      (if u2.val = 0 then v.val else 0)
    else
      (if u2.val = 0 then 0 else v.val)
  | false, α, uB, v, y =>
    if α = pairFn 0 j₀.val ∧ inShiftTwo hA i₀ j₀ y then swap0v v uB else uB

/-- Explicit comonotonic coupling for `X = 2`, handling both `balanced = false` (uniform, `fac = B`)
and `balanced = true` (binary-balanced, `fac = 2`). -/
private noncomputable def gCoupTwo {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (i₀ j₀ : PosFin A) {y₀ : Fin (settingBound 2 A)} (balanced : Bool)
    (α : Fin 2 → Fin A) (u : Fin (if balanced then 2 else B)) (v : PosFin B)
    (y : Finset.univ.erase y₀) : Fin B :=
  let F := facetFamilyTwo A (by omega)
  if 0 < F.ell y.val α then 0
  else if F.ell y.val α < 0 then v.val
  else gCoupTwoTie hA i₀ j₀ balanced α u v y

private lemma gCoupTwo_alphaI0 {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (hB : 2 ≤ B) (i₀ j₀ : PosFin A) {y₀ : Fin (settingBound 2 A)}
    (hy0_s : (equivTwo A (by omega)).symm y₀ = Sum.inl (i₀, j₀)) (balanced : Bool)
    (v : PosFin B) :
    gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced (pairFn i₀.val 0)
      ⟨0, by cases balanced with | false => change 0 < B; omega | true => change 0 < 2; omega⟩ v =
      fun y : Finset.univ.erase y₀ => if inShiftTwo hA i₀ j₀ y then v.val else 0 := by
  funext y
  let e := equivTwo A (by omega)
  have hnot0J : pairFn i₀.val 0 ≠ pairFn 0 j₀.val :=
    fun h => i₀.property (by simpa using congrFun h 0)
  unfold gCoupTwo
  cases hs : e.symm y.val with
  | inr u =>
    cases u
    have hell : (facetFamilyTwo A (by omega)).ell y.val (pairFn i₀.val 0) = 0 := by
      simp [facetFamilyTwo, e, hs, ellTwoRaw, i₀.property]
    have hnotS : ¬ inShiftTwo hA i₀ j₀ y := by simp [inShiftTwo, e, hs]
    simp only [hell, lt_irrefl, ↓reduceIte, hnotS]
    cases balanced
    · simp only [gCoupTwoTie, hnot0J, false_and, ↓reduceIte]; exact Fin.ext (by simp)
    · simp only [gCoupTwoTie, hnot0J, false_and, ↓reduceIte]
  | inl ij =>
    rcases ij with ⟨i, j⟩
    have hell : (facetFamilyTwo A (by omega)).ell y.val (pairFn i₀.val 0) =
        if i = i₀ then -1 else 0 := by
      simp only [facetFamilyTwo, e, hs, ellTwoRaw, pairFn_zero, pairFn_one, j.property.symm,
        ↓reduceIte, add_zero]
      by_cases hi : i = i₀
      · subst hi; simp
      · have hne : i₀.val ≠ i.val := fun h => hi (Subtype.ext h.symm)
        simp [hi, hne]
    by_cases hi : i = i₀
    · have hj : j ≠ j₀ := by
        intro hj_eq
        apply Finset.ne_of_mem_erase y.property
        have hij : (i, j) = (i₀, j₀) := Prod.ext hi hj_eq
        rw [← e.apply_symm_apply y.val, hs, hij, ← hy0_s, e.apply_symm_apply]
      have hin : inShiftTwo hA i₀ j₀ y := by simp [inShiftTwo, e, hs, hi, hj]
      simp [hell, hi, hin]
    · have hnotS : ¬ inShiftTwo hA i₀ j₀ y := by simp [inShiftTwo, e, hs, hi]
      simp only [hell, hi, ↓reduceIte, lt_irrefl, hnotS]
      cases balanced
      · simp only [gCoupTwoTie, hnot0J, false_and, ↓reduceIte]; exact Fin.ext (by simp)
      · simp only [gCoupTwoTie, hnot0J, false_and, ↓reduceIte]

private lemma gCoupTwo_alpha0J {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (hB : 2 ≤ B) (i₀ j₀ : PosFin A) {y₀ : Fin (settingBound 2 A)}
    (balanced : Bool) (v : PosFin B) :
    gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced (pairFn 0 j₀.val)
      ⟨0, by cases balanced with | false => change 0 < B; omega | true => change 0 < 2; omega⟩ v =
      fun y : Finset.univ.erase y₀ => if inShiftTwo hA i₀ j₀ y then v.val else 0 := by
  funext y
  let e := equivTwo A (by omega)
  unfold gCoupTwo
  cases hs : e.symm y.val with
  | inr u =>
    cases u
    have hell : (facetFamilyTwo A (by omega)).ell y.val (pairFn 0 j₀.val) = 0 := by
      simp [facetFamilyTwo, e, hs, ellTwoRaw, j₀.property]
    have hnotS : ¬ inShiftTwo hA i₀ j₀ y := by simp [inShiftTwo, e, hs]
    simp only [hell, lt_irrefl, ↓reduceIte, hnotS]
    cases balanced
    · simp only [gCoupTwoTie, hnotS, and_false, ↓reduceIte]; exact Fin.ext (by simp)
    · simp only [gCoupTwoTie, hnotS, and_false, ↓reduceIte]
  | inl ij =>
    rcases ij with ⟨i, j⟩
    have hell : (facetFamilyTwo A (by omega)).ell y.val (pairFn 0 j₀.val) =
        if j = j₀ then 1 else 0 := by
      simp only [facetFamilyTwo, e, hs, ellTwoRaw, pairFn_zero, pairFn_one, i.property.symm,
        ↓reduceIte, neg_zero, zero_add]
      by_cases hj : j = j₀
      · subst hj; simp
      · have hne : j₀.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
        simp [hj, hne]
    by_cases hj : j = j₀
    · have hnotS : ¬ inShiftTwo hA i₀ j₀ y := by simp [inShiftTwo, e, hs, hj]
      simp [hell, hj, hnotS]
    · by_cases hi : i = i₀
      · have hin : inShiftTwo hA i₀ j₀ y := by simp [inShiftTwo, e, hs, hi, hj]
        simp only [hell, hj, ↓reduceIte, lt_irrefl, hin]
        cases balanced
        · simp only [gCoupTwoTie, hin, and_self, ↓reduceIte]
          exact (congrArg (swap0v v) (Fin.ext (by simp))).trans (swap0v_zero v)
        · simp only [gCoupTwoTie, hin, and_self, ↓reduceIte]
      · have hnotS : ¬ inShiftTwo hA i₀ j₀ y := by simp [inShiftTwo, e, hs, hi]
        simp only [hell, hj, ↓reduceIte, lt_irrefl, hnotS]
        cases balanced
        · simp only [gCoupTwoTie, hnotS, and_false, ↓reduceIte]; exact Fin.ext (by simp)
        · simp only [gCoupTwoTie, hnotS, and_false, ↓reduceIte]

private lemma gCoupTwo_marg {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (hB : 2 ≤ B) (i₀ j₀ : PosFin A) {y₀ : Fin (settingBound 2 A)}
    (balanced : Bool) (α : Fin 2 → Fin A) (y : Finset.univ.erase y₀) (b : Fin B) :
    let F := facetFamilyTwo A (by omega)
    let R := if balanced then respRBalanced (B := B) F else respR (B := B) F
    (((if balanced then 2 else B : ℕ) : ℝ) * ((B - 1 : ℕ) : ℝ))⁻¹ *
      ∑ u : Fin (if balanced then 2 else B), ∑ v : PosFin B,
        (if gCoupTwo hA i₀ j₀ balanced α u v y = b then (1 : ℝ) else 0) =
    R y.val α b := by
  intro F R
  have hB1_ne : ((B - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_v : (∑ v : PosFin B, if v.val = b then (1 : ℝ) else 0) =
      if b ≠ 0 then (1 : ℝ) else 0 := by
    by_cases hb0 : b = 0
    · subst hb0
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun v _ => ite_eq_right v.property
    · rw [ite_eq_left hb0, Finset.sum_eq_single ⟨b, hb0⟩]
      · simp
      · intro v _ hv; exact ite_eq_right fun h => hv (Subtype.ext h)
      · intro h; exact absurd (Finset.mem_univ _) h
  dsimp only [R]
  by_cases hpos : 0 < F.ell y.val α
  · have hfacN_ne : ((if balanced then 2 else B : ℕ) : ℝ) ≠ 0 := by
      cases balanced <;> simp [hB_ne]
    have hg0 : ∀ u v, gCoupTwo hA i₀ j₀ balanced α u v y = (0 : Fin B) := fun u v => by
      unfold gCoupTwo; exact ite_eq_left hpos
    simp_rw [hg0]
    have hconst : (∑ _u : Fin (if balanced then 2 else B), ∑ _v : PosFin B,
        if (0 : Fin B) = b then (1 : ℝ) else 0) =
        (((if balanced then 2 else B : ℕ) : ℝ) * ((B - 1 : ℕ) : ℝ)) *
          (if b = 0 then (1 : ℝ) else 0) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_posFin, nsmul_eq_mul,
        eq_comm]
      ring
    rw [hconst, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hfacN_ne hB1_ne), one_mul]
    cases balanced
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmin : minSet (B := B) F y.val α = {0} := by
        ext b'
        simp only [mem_minSet_iff, Finset.mem_singleton, min_eq_left (le_of_lt hpos)]
        by_cases hb' : b' = 0
        · simp [hb']
        · simp [hb', ne_of_gt hpos]
      unfold respR; rw [hmin]; simp
    · simp only [↓reduceIte, respRBalanced, hpos]
  · by_cases hneg : F.ell y.val α < 0
    · have hfacN_ne : ((if balanced then 2 else B : ℕ) : ℝ) ≠ 0 := by
        cases balanced <;> simp [hB_ne]
      have hgv : ∀ (u : Fin (if balanced then 2 else B)) (v : PosFin B),
          gCoupTwo hA i₀ j₀ balanced α u v y = v.val := fun u v => by
        unfold gCoupTwo; rw [ite_eq_right hpos, ite_eq_left hneg]
      simp_rw [hgv, hsum_v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_inv, show (((if balanced then 2 else B : ℕ) : ℝ)⁻¹ * ((B - 1 : ℕ) : ℝ)⁻¹) *
          (((if balanced then 2 else B : ℕ) : ℝ) * (if b ≠ 0 then (1 : ℝ) else 0)) =
          ((((if balanced then 2 else B : ℕ) : ℝ)⁻¹ * ((if balanced then 2 else B : ℕ) : ℝ)) *
            ((B - 1 : ℕ) : ℝ)⁻¹) * (if b ≠ 0 then (1 : ℝ) else 0) by ring,
          inv_mul_cancel₀ hfacN_ne, one_mul]
      cases balanced
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmin : minSet (B := B) F y.val α = Finset.univ.erase 0 := by
          ext b'
          simp only [mem_minSet_iff, Finset.mem_erase, Finset.mem_univ, and_true,
            min_eq_right (le_of_lt hneg)]
          by_cases hb' : b' = 0
          · simp [hb', (ne_of_lt hneg).symm]
          · simp [hb']
        unfold respR
        rw [hmin, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        by_cases hb0 : b = 0 <;> simp [hb0]
      · simp only [↓reduceIte, respRBalanced, hpos, hneg]
        by_cases hb0 : b = 0 <;> simp [hb0]
    · have hell0 : F.ell y.val α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hgt : ∀ (u : Fin (if balanced then 2 else B)) (v : PosFin B),
          gCoupTwo hA i₀ j₀ balanced α u v y =
          gCoupTwoTie hA i₀ j₀ balanced α u v y := fun u v => by
        unfold gCoupTwo; rw [ite_eq_right hpos, ite_eq_right hneg]
      simp_rw [hgt]
      cases balanced
      · -- `balanced = false`: `u : Fin B`, uniform on `Fin B`
        change ((B : ℝ) * ((B - 1 : ℕ) : ℝ))⁻¹ *
          ∑ u : Fin B, ∑ v : PosFin B,
            (if (if α = pairFn 0 j₀.val ∧ inShiftTwo hA i₀ j₀ y then swap0v v u else u) = b
             then (1 : ℝ) else 0) =
          respR (B := B) F y.val α b
        rw [Finset.sum_comm]
        have hinner : ∀ v : PosFin B,
            (∑ u : Fin B,
              if (if α = pairFn 0 j₀.val ∧ inShiftTwo hA i₀ j₀ y then swap0v v u else u) = b
              then (1 : ℝ) else 0) = 1 := fun v => by
          split_ifs
          · exact sum_swap0v_indicator v b
          · simp
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_posFin, nsmul_eq_mul, mul_one]
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hB1_ne, mul_one]
        have hmin : minSet (B := B) F y.val α = Finset.univ := by
          ext b'; simp [mem_minSet_iff, hell0]
        unfold respR; rw [hmin]; simp [Finset.card_univ, Fintype.card_fin]
      · -- `balanced = true`: `u : Fin 2`, balanced `(1/2, 1/(2(B-1)))`
        change (((2 : ℕ) : ℝ) * ((B - 1 : ℕ) : ℝ))⁻¹ *
          ∑ u : Fin 2, ∑ v : PosFin B,
            (if (if α = pairFn 0 j₀.val ∧ inShiftTwo hA i₀ j₀ y then
                   (if u.val = 0 then v.val else 0)
                 else (if u.val = 0 then 0 else v.val)) = b
             then (1 : ℝ) else 0) =
          respRBalanced (B := B) F y.val α b
        simp only [respRBalanced, hpos, hneg, ↓reduceIte, Fin.sum_univ_two,
          show ((0 : Fin 2) : ℕ) = 0 by decide, show ((1 : Fin 2) : ℕ) ≠ 0 by decide]
        have hsum_0 : (∑ _v : PosFin B, if (0 : Fin B) = b then (1 : ℝ) else 0) =
            ((B - 1 : ℕ) : ℝ) * (if b = 0 then (1 : ℝ) else 0) := by
          simp only [Finset.sum_const, Finset.card_univ, card_posFin, nsmul_eq_mul, eq_comm]
        by_cases hsh : α = pairFn 0 j₀.val ∧ inShiftTwo hA i₀ j₀ y
        · simp only [hsh, and_self, ↓reduceIte]
          rw [hsum_v, hsum_0]
          by_cases hb0 : b = 0
          · simp only [hb0, ne_eq, not_true_eq_false, ↓reduceIte, mul_one, zero_add, Nat.cast_ofNat]
            rw [mul_inv, mul_assoc, inv_mul_cancel₀ hB1_ne, mul_one]; norm_num
          · simp only [hb0, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero, add_zero, mul_one,
            Nat.cast_ofNat]
        · simp only [hsh, ↓reduceIte]
          rw [hsum_0, hsum_v]
          by_cases hb0 : b = 0
          · simp only [hb0, ne_eq, not_true_eq_false, ↓reduceIte, mul_one, add_zero, Nat.cast_ofNat]
            rw [mul_inv, mul_assoc, inv_mul_cancel₀ hB1_ne, mul_one]; norm_num
          · simp only [hb0, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one,
            Nat.cast_ofNat]

private lemma pQTwo_active_form {A B : ℕ} [NeZero A]
    (hA : 3 ≤ A) (hB : 2 ≤ B) {S : Finset (Fin (settingBound 2 A))}
    (a1 : PosFin A) (ha1 : a1.val.val = 1)
    (y1 y2 : S)
    (hy1 : y1.val = equivTwo A (by omega) (Sum.inl (a1, a1)))
    (hy2 : y2.val = equivTwo A (by omega) (Sum.inr ()))
    (hy12 : y1 ≠ y2)
    (bQ : S → Fin 2)
    (hbQ : ∀ y : S, bQ y =
      match (equivTwo A (by omega)).symm y.val with
      | Sum.inl (i, j) => if i.val.val = 1 ∧ j.val.val ≠ 1 then 1 else 0
      | Sum.inr () => 0) :
    ∀ a b x (y : S), pQTwo A B (by omega) hB a b x y.val =
      bornQ
        (if x = 0 then padPOVM (by omega) pAr a else if x =
          1 then padPOVM (by omega) pAc a else padPOVM (by omega) pDet0 a)
        (if y = y1 then padPOVM hB pB1 b
         else if y = y2 then padPOVM hB pB2 b
         else if bQ y = 0 then padPOVM hB pDet0 b else padPOVM hB pDet1 b) := by
  intro a b x y
  unfold pQTwo
  congr 1
  · fin_cases x <;> simp [aliceTwo_zero, aliceTwo_one]
  · unfold bobTwo
    rw [hbQ y]
    rcases (⟨(equivTwo A (by omega)).symm y.val, rfl⟩ : ∃ s, (equivTwo A (by omega)).symm y.val =
      s) with ⟨s, hs⟩
    rw [hs]
    rcases s with ⟨i, j⟩ | ⟨⟩
    · dsimp only
      have hy2_ne : y ≠ y2 := fun h => by
        have : (equivTwo A (by omega)).symm y.val = Sum.inr () := by
          rw [congrArg Subtype.val h, hy2]; simp
        rw [hs] at this; cases this
      by_cases h11 : i.val.val = 1 ∧ j.val.val = 1
      · have hy1_eq : y = y1 := Subtype.ext (by
          have hij : (i, j) = (a1, a1) :=
            Prod.ext (Subtype.ext (Fin.ext (h11.1.trans ha1.symm)))
                     (Subtype.ext (Fin.ext (h11.2.trans ha1.symm)))
          rw [← (equivTwo A (by omega)).apply_symm_apply y.val, hs, hij, ← hy1])
        simp [hy1_eq, h11.1, h11.2]
      · have hy1_ne : y ≠ y1 := fun h => by
          have : (equivTwo A (by omega)).symm y.val = Sum.inl (a1, a1) := by
            rw [congrArg Subtype.val h, hy1]; simp
          rw [hs] at this
          have hij := Sum.inl.inj this
          exact h11 ⟨(congrArg (fun p : PosFin A × PosFin A => p.1.val.val) hij).trans ha1,
                     (congrArg (fun p : PosFin A × PosFin A => p.2.val.val) hij).trans ha1⟩
        simp only [hy1_ne, hy2_ne, ↓reduceIte]
        by_cases hi1 : i.val.val = 1
        · have hj1 : j.val.val ≠ 1 := fun h => h11 ⟨hi1, h⟩
          simp [hi1, hj1, show (1 : Fin 2) ≠ 0 by decide]
        · simp [hi1]
    · dsimp only
      have hy2_eq : y = y2 := Subtype.ext (by
        rw [← (equivTwo A (by omega)).apply_symm_apply y.val, hs, ← hy2])
      simp [hy2_eq, hy12.symm]

private lemma mixTwo_wNu_decomp {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (i₀ j₀ : PosFin A) {y₀ : Fin (settingBound 2 A)}
    (Ω : Finset (Fin 2 → Fin A)) (hαI0_mem : pairFn i₀.val 0 ∈ Ω)
    (hα0J_mem : pairFn 0 j₀.val ∈ Ω) (balanced : Bool)
    (u0 : Fin (if balanced then 2 else B)) (cNu cNeg : ℝ)
    (βSig : PosFin B → (Finset.univ.erase y₀ → Fin B))
    (hgCoup_αI0 : ∀ v : PosFin B,
      gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced (pairFn i₀.val 0) u0 v = βSig v)
    (hgCoup_α0J : ∀ v : PosFin B,
      gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced (pairFn 0 j₀.val) u0 v = βSig v)
    (α : Fin 2 → Fin A) (g : Finset.univ.erase y₀ → Fin B) :
    let αI0 := pairFn i₀.val 0
    let α0J := pairFn 0 j₀.val
    (∑ α' ∈ Ω, ∑ u : Fin (if balanced then 2 else B), ∑ v : PosFin B,
      pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v)
        (if (α' = αI0 ∨ α' = α0J) ∧ u = u0 then cNu - cNeg else cNu) α g) =
    (∑ α' ∈ Ω, ∑ u : Fin (if balanced then 2 else B), ∑ v : PosFin B,
      pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v) cNu α g) -
    ∑ σ : PosFin B, (pointMass αI0 (βSig σ) cNeg α g + pointMass α0J (βSig σ) cNeg α g) := by
  intro αI0 α0J
  have hαI0_mem' : αI0 ∈ Ω := hαI0_mem
  have hα0J_mem' : α0J ∈ Ω := hα0J_mem
  have hgCoup_αI0' : ∀ v : PosFin B,
      gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced αI0 u0 v = βSig v := hgCoup_αI0
  have hgCoup_α0J' : ∀ v : PosFin B,
      gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α0J u0 v = βSig v := hgCoup_α0J
  have hα_ne : αI0 ≠ α0J := fun h => i₀.property (by simpa [αI0, α0J] using congrFun h 0)
  have hterm : ∀ α' ∈ Ω, ∀ u : Fin (if balanced then 2 else B), ∀ v : PosFin B,
      pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v)
        (if (α' = αI0 ∨ α' = α0J) ∧ u = u0 then cNu - cNeg else cNu) α g =
      pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v) cNu α g -
      if (α' = αI0 ∨ α' = α0J) ∧ u = u0 then
        pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v) cNeg α g else 0 := by
    intro α' _ u v
    by_cases hp : α = α' ∧ g = gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v
    · simp only [pointMass, hp]
      by_cases hc : (α' = αI0 ∨ α' = α0J) ∧ u = u0 <;> simp [hc]
    · simp only [pointMass, hp, ↓reduceIte]
      by_cases hc : (α' = αI0 ∨ α' = α0J) ∧ u = u0 <;> simp [hc]
  have hrew : (∑ α' ∈ Ω, ∑ u : Fin (if balanced then 2 else B), ∑ v : PosFin B,
      pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v)
        (if (α' = αI0 ∨ α' = α0J) ∧ u = u0 then cNu - cNeg else cNu) α g) =
    (∑ α' ∈ Ω, ∑ u : Fin (if balanced then 2 else B), ∑ v : PosFin B,
      pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v) cNu α g) -
    (∑ α' ∈ Ω, ∑ u : Fin (if balanced then 2 else B), ∑ v : PosFin B,
      if (α' = αI0 ∨ α' = α0J) ∧ u = u0 then
        pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v) cNeg α g else 0) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α' hα' => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => hterm α' hα' u v
  rw [hrew]; congr 1
  rw [← Finset.add_sum_erase _ _ hαI0_mem',
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hα_ne.symm, hα0J_mem'⟩)]
  have hrest : (∑ α' ∈ (Ω.erase αI0).erase α0J,
      ∑ u : Fin (if balanced then 2 else B), ∑ v : PosFin B,
      if (α' = αI0 ∨ α' = α0J) ∧ u = u0 then
        pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v) cNeg α g else 0) = 0 := by
    refine Finset.sum_eq_zero fun α' hα' => Finset.sum_eq_zero fun u _ =>
      Finset.sum_eq_zero fun v _ => ?_
    have hne2 : α' ≠ α0J := (Finset.mem_erase.mp hα').1
    have hne1 : α' ≠ αI0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hα').2).1
    simp [hne1, hne2]
  rw [hrest, add_zero]
  simp only [true_or, or_true, true_and]
  have hu1 : (∑ u : Fin (if balanced then 2 else B), ∑ v : PosFin B,
      if u = u0 then pointMass αI0 (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced αI0 u v) cNeg α g
      else 0) =
      ∑ σ : PosFin B, pointMass αI0 (βSig σ) cNeg α g := by
    rw [Finset.sum_eq_single u0]
    · exact Finset.sum_congr rfl fun σ _ => by simp [hgCoup_αI0' σ]
    · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu2 : (∑ u : Fin (if balanced then 2 else B), ∑ v : PosFin B,
      if u = u0 then pointMass α0J (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α0J u v) cNeg α g
      else 0) =
      ∑ σ : PosFin B, pointMass α0J (βSig σ) cNeg α g := by
    rw [Finset.sum_eq_single u0]
    · exact Finset.sum_congr rfl fun σ _ => by simp [hgCoup_α0J' σ]
    · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hu1, hu2, Finset.sum_add_distrib]

private lemma mixTwo_partC_eval {A B : ℕ} [NeZero A] [NeZero B]
    (hA : 3 ≤ A) (hB : 2 ≤ B) (i₀ j₀ : PosFin A) {y₀ : Fin (settingBound 2 A)}
    (y2 : Finset.univ.erase y₀) (hy2_not_shift : ¬ inShiftTwo hA i₀ j₀ y2)
    (lam : ℝ) (a : Fin A) (b : Fin B) (x : Fin 2) (y : Finset.univ.erase y₀) :
    let βSig : PosFin B → (Finset.univ.erase y₀ → Fin B) :=
      fun σ y' => if inShiftTwo hA i₀ j₀ y' then σ.val else 0
    let βSigStar : PosFin B → (Finset.univ.erase y₀ → Fin B) :=
      fun σ => Function.update (βSig σ) y2 ⟨1, by omega⟩
    let cNeg : ℝ := lam * (5 * ((B - 1 : ℕ) : ℝ))⁻¹
    (∑ α : Fin 2 → Fin A, ∑ g : Finset.univ.erase y₀ → Fin B,
      (∑ σ : PosFin B,
        (pointMass (pairFn i₀.val j₀.val) (βSig σ) cNeg α g +
         pointMass (pairFn 0 0) (βSigStar σ) cNeg α g -
         pointMass (pairFn i₀.val 0) (βSig σ) cNeg α g -
         pointMass (pairFn 0 j₀.val) (βSig σ) cNeg α g)) *
        (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
    -lam * ((1 / 5 : ℝ) *
      ((if (0 : Fin A) = a then (1 : ℝ) else 0) * (if (0 : Fin B) = b then (1 : ℝ) else 0) -
       (if (0 : Fin A) = a then (1 : ℝ) else 0) *
         (if Function.update (fun _ : Finset.univ.erase y₀ => (0 : Fin B)) y2 ⟨1, by omega⟩ y =
           b then (1 : ℝ) else 0))) := by
  intro βSig βSigStar cNeg
  have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  simp_rw [Finset.sum_mul]
  rw [sum_swap_2_1]
  have hinner : ∀ σ : PosFin B,
      (∑ α : Fin 2 → Fin A, ∑ g : Finset.univ.erase y₀ → Fin B,
        (pointMass (pairFn i₀.val j₀.val) (βSig σ) cNeg α g +
         pointMass (pairFn 0 0) (βSigStar σ) cNeg α g -
         pointMass (pairFn i₀.val 0) (βSig σ) cNeg α g -
         pointMass (pairFn 0 j₀.val) (βSig σ) cNeg α g) *
          (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
      -cNeg *
        ((if (0 : Fin A) = a then (1 : ℝ) else 0) * (if (0 : Fin B) = b then (1 : ℝ) else 0) -
         (if (0 : Fin A) = a then (1 : ℝ) else 0) *
           (if Function.update (fun _ : Finset.univ.erase y₀ => (0 : Fin B)) y2 ⟨1, by omega⟩ y =
             b then (1 : ℝ) else 0)) := by
    intro σ
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, eval_pointMass]
    have hd := mixTwo_delta_id hA hB i₀ j₀ y2 hy2_not_shift σ a b x y
    dsimp only at hd
    dsimp only [βSig, βSigStar]
    rw [hd]
    ring
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, Finset.card_univ,
      card_posFin, nsmul_eq_mul]
  dsimp only [cNeg]
  have hB1_ne : ((B - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hB1_pos
  have hcoeff :
      ((B - 1 : ℕ) : ℝ) * -(lam * (5 * ((B - 1 : ℕ) : ℝ))⁻¹) = -lam * (1 / 5 : ℝ) := by
    rw [mul_inv]
    calc
      ((B - 1 : ℕ) : ℝ) * -(lam * ((5 : ℝ)⁻¹ * ((B - 1 : ℕ) : ℝ)⁻¹))
        = -lam * (5 : ℝ)⁻¹ * (((B - 1 : ℕ) : ℝ) * ((B - 1 : ℕ) : ℝ)⁻¹) := by ring
      _ = -lam * (5 : ℝ)⁻¹ * 1 := by rw [mul_inv_cancel₀ hB1_ne]
      _ = -lam * (1 / 5 : ℝ) := by ring
  rw [← mul_assoc, hcoeff, mul_assoc]

private lemma mixTwo_cNeg_le_cNu {nΩ nF nB1 lam : ℝ} (hnΩ : 0 < nΩ) (hnF : 0 < nF)
    (hnB1 : 0 < nB1) (hle : lam ≤ 5 / (5 + nΩ * nF)) :
    lam * (5 * nB1)⁻¹ ≤ (1 - lam) * (nΩ * nF * nB1)⁻¹ := by
  have hden_pos : 0 < 5 + nΩ * nF := by linarith [mul_pos hnΩ hnF]
  have hmul : lam * (5 + nΩ * nF) ≤ 5 := (le_div_iff₀ hden_pos).mp hle
  have hkey : lam * (nΩ * nF) ≤ (1 - lam) * 5 := by linarith
  have hdenom1 : 0 < 5 * nB1 := mul_pos (by norm_num) hnB1
  have hdenom2 : 0 < nΩ * nF * nB1 := mul_pos (mul_pos hnΩ hnF) hnB1
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hdenom1 hdenom2]
  have hmulB : lam * (nΩ * nF) * nB1 ≤ (1 - lam) * 5 * nB1 :=
    mul_le_mul_of_nonneg_right hkey (le_of_lt hnB1)
  linarith

private lemma mixTwo_sum_full_nu {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (i₀ j₀ : PosFin A) {y₀ : Fin (settingBound 2 A)} (Ω : Finset (Fin 2 → Fin A))
    (hΩ_pos : (0 : ℝ) < (Ω.card : ℝ)) (hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ))
    (balanced : Bool) (hfacN_pos : 0 < (if balanced then 2 else B)) (lam : ℝ) :
    let facN : ℕ := if balanced then 2 else B
    let cNu : ℝ := (1 - lam) * ((Ω.card : ℝ) * (facN : ℝ) * ((B - 1 : ℕ) : ℝ))⁻¹
    (∑ α : Fin 2 → Fin A, ∑ g : Finset.univ.erase y₀ → Fin B,
      ∑ α' ∈ Ω, ∑ u : Fin facN, ∑ v : PosFin B,
        pointMass α' (gCoupTwo hA i₀ j₀ (y₀ := y₀) balanced α' u v) cNu α g) = 1 - lam := by
  intro facN cNu
  rw [sum_swap_2_3 Ω]
  simp_rw [sum_pointMass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_posFin,
    nsmul_eq_mul]
  dsimp only [cNu]
  have hden_ne : (Ω.card : ℝ) * (facN : ℝ) * ((B - 1 : ℕ) : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_of_gt hΩ_pos) (Nat.cast_ne_zero.mpr (ne_of_gt hfacN_pos)))
      (ne_of_gt hB1_pos)
  calc
    (Ω.card : ℝ) * ((facN : ℝ) * (((B - 1 : ℕ) : ℝ) *
        ((1 - lam) * ((Ω.card : ℝ) * (facN : ℝ) * ((B - 1 : ℕ) : ℝ))⁻¹)))
      = (1 - lam) * (((Ω.card : ℝ) * (facN : ℝ) * ((B - 1 : ℕ) : ℝ)) *
          ((Ω.card : ℝ) * (facN : ℝ) * ((B - 1 : ℕ) : ℝ))⁻¹) := by ring
    _ = 1 - lam := by rw [mul_inv_cancel₀ hden_ne, mul_one]

/-- **Unified Closed-Form Primal Sufficiency for `X = 2, A ≥ 3, B ≥ 2`:**
Works simultaneously for BOTH `uniform` (`respR`, `factorB = B`, Theorem 13) AND
`balanced` (`respRBalanced`, `factorB = 2`, Theorem 14), AND for ANY support `Ω` containing all
`{(i, 0), (0, j) : i, j ∈ PosFin A}` (including `Finset.univ` of size `A^2` AND `omegaRedTwo`
of size `2A - 2` for Theorem 16(2)!). -/
theorem isLocalOn_mixTwo_support {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (hB : 2 ≤ B)
    (Ω : Finset (Fin 2 → Fin A))
    (hΩ_mem : ∀ i : PosFin A, pairFn i.val 0 ∈ Ω ∧ pairFn 0 i.val ∈ Ω)
    (balanced : Bool)
    {lam : ℝ} (h0 : 0 ≤ lam)
    (hle : lam ≤ 5 / (5 + (Ω.card : ℝ) * (if balanced then (2 : ℝ) else (B : ℝ))))
    (y₀ : Fin (settingBound 2 A)) :
    let F := facetFamilyTwo A (by omega)
    let R := if balanced then respRBalanced (B := B) F else respR (B := B) F
    IsLocalOn (Finset.univ.erase y₀) (mixBehavior (pDiagSupport Ω R) (pQTwo A B (by omega) hB) lam)
      := by
  intro F R
  let e := equivTwo A (by omega)
  let a1 : PosFin A := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  have hΩ_ne : Ω.Nonempty := ⟨pairFn a1.val 0, (hΩ_mem a1).1⟩
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ_ne)
  have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (if balanced then (2 : ℝ) else (B : ℝ)) := by
    cases balanced
    · exact hB_pos
    · norm_num
  have hlam_le_one : lam ≤ 1 := by
    have hden : 0 < 5 + (Ω.card : ℝ) * (if balanced then (2 : ℝ) else (B : ℝ)) :=
      by linarith [mul_pos hΩ_pos hfac_pos]
    have h1 : 5 / (5 + (Ω.card : ℝ) * (if balanced then (2 : ℝ) else (B : ℝ))) ≤ 1 := by
      rw [div_le_one₀ hden]; linarith [mul_pos hΩ_pos hfac_pos]
    exact le_trans hle h1
  have hR0 : ∀ y α b, 0 ≤ R y α b := fun y α b => by
    dsimp only [R]; cases balanced
    · exact respR_nonneg F y α b
    · exact respRBalanced_nonneg F y α b
  have hR1 : ∀ y α, ∑ b : Fin B, R y α b = 1 := fun y α => by
    dsimp only [R]; cases balanced
    · exact sum_respR F hB y α
    · exact sum_respRBalanced F hB y α
  -- Case 1: `y₀ ∈ {(1, 1), *}` — both `pDiagSupport Ω R` and `pQTwo` are individually local!
  by_cases hact : y₀ = e (Sum.inl (a1, a1)) ∨ y₀ = e (Sum.inr ())
  · exact isLocalOn_mixBehavior (isLocalOn_pDiagSupport hΩ_ne hR0 hR1)
      (isLocalOn_pQTwo_of_mem_active (by omega) hB hact) h0 hlam_le_one
  -- Case 2: `y₀ = (i₀, j₀) ≠ (1, 1)`
  push Not at hact
  cases hy0_s : e.symm y₀ with
  | inr u =>
    cases u
    exfalso; exact hact.2 (by rw [← e.apply_symm_apply y₀, hy0_s])
  | inl ij0 =>
    rcases ij0 with ⟨i₀, j₀⟩
    set S : Finset (Fin (settingBound 2 A)) := Finset.univ.erase y₀
    have hy1_mem : e (Sum.inl (a1, a1)) ∈ S :=
      Finset.mem_erase.mpr ⟨Ne.symm hact.1, Finset.mem_univ _⟩
    have hy2_mem : e (Sum.inr ()) ∈ S :=
      Finset.mem_erase.mpr ⟨Ne.symm hact.2, Finset.mem_univ _⟩
    let y1 : S := ⟨e (Sum.inl (a1, a1)), hy1_mem⟩
    let y2 : S := ⟨e (Sum.inr ()), hy2_mem⟩
    have hy12 : y1 ≠ y2 := by intro h; cases e.injective (congrArg Subtype.val h)
    have hy2_not_shift : ¬ inShiftTwo hA i₀ j₀ y2 := by simp [inShiftTwo, y2, e]
    let bQ : S → Fin 2 := fun y =>
      match e.symm y.val with
      | Sum.inl (i, j) => if i.val.val = 1 ∧ j.val.val ≠ 1 then 1 else 0
      | Sum.inr () => 0
    have hpQ_form : ∀ a b x (y : S), pQTwo A B (by omega) hB a b x y.val =
        bornQ
          (if x = 0 then padPOVM (by omega) pAr a else if x =
            1 then padPOVM (by omega) pAc a else padPOVM (by omega) pDet0 a)
          (if y = y1 then padPOVM hB pB1 b
           else if y = y2 then padPOVM hB pB2 b
           else if bQ y = 0 then padPOVM hB pDet0 b else padPOVM hB pDet1 b) :=
      pQTwo_active_form hA hB a1 rfl y1 y2 rfl rfl hy12 bQ (fun _ => rfl)
    have hStep2a := pQ_eq_pPos_sub_delta (by omega) hB S (0 : Fin 2) (1 : Fin 2)
      (show (0 : Fin 2) ≠ 1 by decide) y1 y2 hy12 bQ (pQTwo A B (by omega) hB) hpQ_form
    dsimp only at hStep2a
    let αI0 : Fin 2 → Fin A := pairFn i₀.val 0
    let α0J : Fin 2 → Fin A := pairFn 0 j₀.val
    let αIJ : Fin 2 → Fin A := pairFn i₀.val j₀.val
    let α00 : Fin 2 → Fin A := pairFn 0 0
    let βSig : PosFin B → (S → Fin B) := fun σ y => if inShiftTwo hA i₀ j₀ y then σ.val else 0
    let βSigStar : PosFin B → (S → Fin B) := fun σ => Function.update (βSig σ) y2 ⟨1, by omega⟩
    let facN : ℕ := if balanced then 2 else B
    have hfacN_pos : 0 < facN := by
      dsimp only [facN]; cases balanced
      · change 0 < B; omega
      · change 0 < 2; omega
    have hfacN_cast : (facN : ℝ) = if balanced then (2 : ℝ) else (B : ℝ) := by
      dsimp only [facN]; cases balanced <;> simp
    let u0 : Fin facN := ⟨0, hfacN_pos⟩
    let cNu : ℝ := (1 - lam) * ((Ω.card : ℝ) * (facN : ℝ) * ((B - 1 : ℕ) : ℝ))⁻¹
    let cNeg : ℝ := lam * (5 * ((B - 1 : ℕ) : ℝ))⁻¹
    have hcNeg_le_cNu : cNeg ≤ cNu :=
      mixTwo_cNeg_le_cNu hΩ_pos (Nat.cast_pos.mpr hfacN_pos) hB1_pos (by rwa [hfacN_cast])
    let wNu : (Fin 2 → Fin A) → (S → Fin B) → ℝ := fun α g =>
      ∑ α' ∈ Ω, ∑ u : Fin facN, ∑ v : PosFin B,
        pointMass α' (gCoupTwo hA i₀ j₀ balanced α' u v)
          (if (α' = αI0 ∨ α' = α0J) ∧ u = u0 then cNu - cNeg else cNu) α g
    let αRC : Fin 2 → Fin 2 → (Fin 2 → Fin A) := fun r c x =>
      if x = 0 then ⟨r.val, by omega⟩ else if x = 1 then ⟨c.val, by omega⟩ else 0
    let gQ : Fin 2 → Fin 2 → (S → Fin B) := fun b1 b2 y =>
      if y = y1 then ⟨b1.val, by omega⟩
      else if y = y2 then ⟨b2.val, by omega⟩
      else ⟨(bQ y).val, by omega⟩
    let wPos : (Fin 2 → Fin A) → (S → Fin B) → ℝ := fun α g =>
      lam * pPosWeight αRC gQ α g +
      ∑ σ : PosFin B, (pointMass αIJ (βSig σ) cNeg α g + pointMass α00 (βSigStar σ) cNeg α g)
    let wTot : (Fin 2 → Fin A) → (S → Fin B) → ℝ := fun α g => wNu α g + wPos α g
    have hwTot_eq : ∀ α g, wTot α g =
        (∑ α' ∈ Ω, ∑ u : Fin facN, ∑ v : PosFin B,
          pointMass α' (gCoupTwo hA i₀ j₀ balanced α' u v) cNu α g) +
        lam * pPosWeight αRC gQ α g +
        ∑ σ : PosFin B,
          (pointMass αIJ (βSig σ) cNeg α g + pointMass α00 (βSigStar σ) cNeg α g -
           pointMass αI0 (βSig σ) cNeg α g - pointMass α0J (βSig σ) cNeg α g) := fun α g => by
      have hwNu_decomp := mixTwo_wNu_decomp hA i₀ j₀ Ω (hΩ_mem i₀).1 (hΩ_mem j₀).2 balanced u0
        cNu cNeg βSig (gCoupTwo_alphaI0 hA hB i₀ j₀ hy0_s balanced)
        (gCoupTwo_alpha0J hA hB i₀ j₀ balanced) α g
      dsimp only [wTot, wPos, wNu]
      rw [hwNu_decomp]
      have hsub :
          (∑ σ : PosFin B, (pointMass αIJ (βSig σ) cNeg α g +
            pointMass α00 (βSigStar σ) cNeg α g)) -
          (∑ σ : PosFin B, (pointMass αI0 (βSig σ) cNeg α g + pointMass α0J (βSig σ) cNeg α g)) =
          ∑ σ : PosFin B,
            (pointMass αIJ (βSig σ) cNeg α g + pointMass α00 (βSigStar σ) cNeg α g -
             pointMass αI0 (βSig σ) cNeg α g - pointMass α0J (βSig σ) cNeg α g) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun σ _ => by ring
      linarith
    refine ⟨wTot, ?_, ?_, ?_⟩
    · intro α g
      have hcNu_nn : 0 ≤ cNu :=
        mul_nonneg (by linarith) (inv_nonneg.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
      have hcNeg_nn : 0 ≤ cNeg :=
        mul_nonneg h0 (inv_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      have hwNu_nn : 0 ≤ wNu α g :=
        Finset.sum_nonneg fun α' _ => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          pointMass_nonneg (by split_ifs <;> linarith) α g
      have hwPos_nn : 0 ≤ wPos α g :=
        add_nonneg (mul_nonneg h0 (pPosWeight_nonneg αRC gQ α g))
          (Finset.sum_nonneg fun σ _ => add_nonneg (pointMass_nonneg hcNeg_nn α g)
            (pointMass_nonneg hcNeg_nn α g))
      exact add_nonneg hwNu_nn hwPos_nn
    · have hsum_full_nu :
          (∑ α : Fin 2 → Fin A, ∑ g : S → Fin B,
            ∑ α' ∈ Ω, ∑ u : Fin facN, ∑ v : PosFin B,
              pointMass α' (gCoupTwo hA i₀ j₀ balanced α' u v) cNu α g) = 1 - lam :=
        mixTwo_sum_full_nu hA i₀ j₀ (y₀ := y₀) Ω hΩ_pos hB1_pos balanced hfacN_pos lam
      have hcancel0 :
          (∑ α : Fin 2 → Fin A, ∑ g : S → Fin B, ∑ σ : PosFin B,
            (pointMass αIJ (βSig σ) cNeg α g + pointMass α00 (βSigStar σ) cNeg α g -
             pointMass αI0 (βSig σ) cNeg α g - pointMass α0J (βSig σ) cNeg α g)) = 0 := by
        rw [sum_swap_2_1]
        refine Finset.sum_eq_zero fun σ _ => ?_
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_pointMass]; ring
      simp_rw [hwTot_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_full_nu, sum_pPosWeight,
        hcancel0]
      ring
    · intro a b x y
      unfold mixBehavior
      simp_rw [hwTot_eq, add_mul, Finset.sum_add_distrib]
      have hPartA :
          (∑ α : Fin 2 → Fin A, ∑ g : S → Fin B,
            (∑ α' ∈ Ω, ∑ u : Fin facN, ∑ v : PosFin B,
              pointMass α' (gCoupTwo hA i₀ j₀ balanced α' u v) cNu α g) *
              (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
          (1 - lam) * pDiagSupport Ω R a b x y.val := by
        simp_rw [Finset.sum_mul]
        rw [sum_swap_2_3 Ω]
        simp_rw [eval_pointMass]
        unfold pDiagSupport
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α' _ => ?_
        simp_rw [← Finset.mul_sum]
        have hfac_cNu : cNu = (1 - lam) * (Ω.card : ℝ)⁻¹ * ((facN : ℝ) * ((B - 1 : ℕ) : ℝ))⁻¹ := by
          dsimp only [cNu]; rw [mul_assoc (Ω.card : ℝ), mul_inv, mul_assoc]
        have hmarg := gCoupTwo_marg hA hB i₀ j₀ balanced α' y b
        dsimp only at hmarg
        dsimp only [R, F]
        rw [hfac_cNu, ← hmarg]
        dsimp only [facN]
        ring
      have hPartB :
          (∑ α : Fin 2 → Fin A, ∑ g : S → Fin B,
            lam * pPosWeight αRC gQ α g *
              (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
          lam * ∑ α : Fin 2 → Fin A, ∑ g : S → Fin B,
            pPosWeight αRC gQ α g * (if α x = a then (1 : ℝ) else 0) *
              (if g y = b then (1 : ℝ) else 0) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      have hPartC := mixTwo_partC_eval hA hB i₀ j₀ y2 hy2_not_shift lam a b x y
      dsimp only at hPartC
      rw [hPartA, hPartB, hPartC, hStep2a a b x y]
      ring

/-- **Theorem 13 (COMPLETE iff for `X = 2, A ≥ 3, B ≥ 2`):**
For `λ ∈ [0, 1]`, the segment `(1 - λ) p° + λ p_Q` is local on every deleted setting
`S = [K] \ {y₀}` if and only if `λ ≤ optVis 2 A B = 5 / (5 + A^2 B)`. -/
theorem optVis_exact_two {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (hB : 2 ≤ B) {lam : ℝ} (h0 : 0 ≤ lam) :
    (∀ y₀ : Fin (settingBound 2 A),
      IsLocalOn (Finset.univ.erase y₀)
        (mixBehavior (pCirc (B := B) (facetFamilyTwo A (by omega)))
          (pQTwo A B (by omega) hB) lam)) ↔
    lam ≤ optVis 2 A B := by
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    rcases optVis_necessity_two hA hB hlt with ⟨y₀, hnot⟩
    exact hnot (hall y₀)
  · intro hle y₀
    rw [pCirc_eq_pDiagSupport]
    have hle' : lam ≤ 5 / (5 + ((Finset.univ : Finset (Fin 2 → Fin A)).card : ℝ) *
        (if false then (2 : ℝ) else (B : ℝ))) := by
      have hne : ¬(2 = 2 ∧ A = 2) := by omega
      rw [optVis_of_ne hne] at hle
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Bool.false_eq_true,
        ↓reduceIte]
      have hcast : (((A ^ 2 * B : ℕ) : ℝ)) = ((A ^ 2 : ℕ) : ℝ) * (B : ℝ) := by push_cast; ring
      rw [← hcast]
      exact hle
    exact isLocalOn_mixTwo_support hA hB Finset.univ
      (fun i => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) false h0 hle' y₀

/-- **Theorem 14 (COMPLETE iff for `X = 2, A ≥ 3, B ≥ 2`):**
For `λ ∈ [0, 1]`, the segment `(1 - λ) p̃° + λ p_Q` is local on every deleted setting
`S = [K] \ {y₀}` if and only if `λ ≤ optVisBalanced 2 A = 5 / (5 + 2 A^2)` (independent of `B`). -/
theorem optVisBalanced_exact_two {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (hB : 2 ≤ B) {lam : ℝ} (h0 : 0 ≤ lam) :
    (∀ y₀ : Fin (settingBound 2 A),
      IsLocalOn (Finset.univ.erase y₀)
        (mixBehavior (pCircBalanced (B := B) (facetFamilyTwo A (by omega)))
          (pQTwo A B (by omega) hB) lam)) ↔
    lam ≤ optVisBalanced 2 A := by
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    rcases optVisBalanced_necessity_two hA hB hlt with ⟨y₀, hnot⟩
    exact hnot (hall y₀)
  · intro hle y₀
    unfold pCircBalanced
    have hle' : lam ≤ 5 / (5 + ((Finset.univ : Finset (Fin 2 → Fin A)).card : ℝ) *
        (if true then (2 : ℝ) else (B : ℝ))) := by
      have hne : ¬(2 = 2 ∧ A = 2) := by omega
      rw [optVisBalanced_of_ne hne] at hle
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ↓reduceIte]
      linarith [show (5 : ℝ) / (5 + ((A ^ 2 : ℕ) : ℝ) * 2) = 5 / (5 +
        2 * ((A ^ 2 : ℕ) : ℝ)) by ring]
    exact isLocalOn_mixTwo_support hA hB Finset.univ
      (fun i => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) true h0 hle' y₀

/-! #### Step 2b: Universal Transfer Identity (`eq:transfer`) for ALL `X ≥ 3, A ≥ 2, B ≥ 2` -/

/-- Single-coordinate perturbation `e_j(a)`: equals `a` at coordinate `j` and `0` elsewhere. -/
def unitStr {X A : ℕ} [NeZero A] (j : Fin X) (a : Fin A) : Fin X → Fin A :=
  Function.update (fun _ : Fin X => (0 : Fin A)) j a

/-- Coordinate-line anchor `ẽ_j = e_{pred(j)}(1) ∈ L_j`. -/
def lineAnchor {X A : ℕ} [NeZero A] (hX : 3 ≤ X) (hA : 2 ≤ A) (j : Fin X) : Fin X → Fin A :=
  linePoint hX hA j 0

/-- Coordinate-line shifted point `ê_j(a) = ẽ_j + e_j(a) ∈ L_j`. -/
def lineShifted {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (j : Fin X) (a : Fin A) :
    Fin X → Fin A :=
  linePoint hX hA j a

/-- **Step 2b (`eq:transfer`, universal):** Exact 4-vertex transfer identity on Alice's coordinates
and Bob's settings for any `X ≥ 3`, `A ≥ 2`, `B ≥ 2`, and any distinct settings
`yC0, yLj, yCja ∈ S`. -/
lemma multi_transfer_identity {X A K B : ℕ} [NeZero A] [NeZero B]
    (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (S : Finset (Fin K)) (j : Fin X) (aVal : Fin A)
    (yC0 yLj yCja : S) (h0L : yC0 ≠ yLj) (h0C : yC0 ≠ yCja) (hLC : yLj ≠ yCja)
    (σ τ : PosFin B) (a : Fin A) (b : Fin B) (x : Fin X) (y : S) :
    let g0 : S → Fin B := fun _ => 0
    let gLj : S → Fin B := Function.update g0 yLj σ.val
    let gLjC : S → Fin B := Function.update gLj yCja τ.val
    let gLj0 : S → Fin B := Function.update gLj yC0 ⟨1, by omega⟩
    let g0C0 : S → Fin B := Function.update g0 yC0 ⟨1, by omega⟩
    let g0Cja : S → Fin B := Function.update g0 yCja τ.val
    ((if (0 : Fin A) = a then (1 : ℝ) else 0) * (if g0 y = b then (1 : ℝ) else 0) -
     (if (0 : Fin A) = a then (1 : ℝ) else 0) * (if g0C0 y = b then (1 : ℝ) else 0)) -
    ((if unitStr j aVal x = a then (1 : ℝ) else 0) * (if g0 y = b then (1 : ℝ) else 0) -
     (if unitStr j aVal x = a then (1 : ℝ) else 0) * (if g0Cja y = b then (1 : ℝ) else 0)) =
    (if lineAnchor hX hA j x = a then (1 : ℝ) else 0) * (if gLj y = b then (1 : ℝ) else 0) +
    (if unitStr j aVal x = a then (1 : ℝ) else 0) * (if gLjC y = b then (1 : ℝ) else 0) -
    (if lineShifted hX hA j aVal x = a then (1 : ℝ) else 0) * (if gLj y = b then (1 : ℝ) else 0) -
    (if (0 : Fin A) = a then (1 : ℝ) else 0) * (if gLj0 y = b then (1 : ℝ) else 0) := by
  intro g0 gLj gLjC gLj0 g0C0 g0Cja
  -- Key Alice 4-point identity: `δ_{ê_j(aVal)} - δ_{ẽ_j} = δ_{e_j(aVal)} - δ_0` at every `x : Fin
  -- X`
  have hAlice :
      (if lineShifted hX hA j aVal x = a then (1 : ℝ) else 0) -
      (if lineAnchor hX hA j x = a then (1 : ℝ) else 0) =
      (if unitStr j aVal x = a then (1 : ℝ) else 0) -
      (if (0 : Fin A) = a then (1 : ℝ) else 0) := by
    unfold lineShifted lineAnchor linePoint unitStr
    by_cases hxj : x = j
    · subst hxj; simp
    · simp only [hxj, ↓reduceIte, Function.update_of_ne hxj, sub_self]
  by_cases hy0 : y = yC0
  · rw [hy0]
    have hg0 : g0 yC0 = 0 := rfl
    have hgLj : gLj yC0 = 0 := Function.update_of_ne h0L _ _
    have hgLjC : gLjC yC0 = 0 := by dsimp only [gLjC]; rw [Function.update_of_ne h0C]; exact hgLj
    have hgLj0 : gLj0 yC0 = ⟨1, by omega⟩ := Function.update_self _ _ _
    have hg0C0 : g0C0 yC0 = ⟨1, by omega⟩ := Function.update_self _ _ _
    have hg0Cja : g0Cja yC0 = 0 := Function.update_of_ne h0C _ _
    rw [hg0, hgLj, hgLjC, hgLj0, hg0C0, hg0Cja]
    have hmul := congrArg (· * (if (0 : Fin B) = b then (1 : ℝ) else 0)) hAlice
    linarith
  · by_cases hyC : y = yCja
    · rw [hyC]
      have hg0 : g0 yCja = 0 := rfl
      have hgLj : gLj yCja = 0 := Function.update_of_ne hLC.symm _ _
      have hgLjC : gLjC yCja = τ.val := Function.update_self _ _ _
      have hgLj0 : gLj0 yCja = 0 :=
        by dsimp only [gLj0]; rw [Function.update_of_ne h0C.symm]; exact hgLj
      have hg0C0 : g0C0 yCja = 0 := Function.update_of_ne h0C.symm _ _
      have hg0Cja : g0Cja yCja = τ.val := Function.update_self _ _ _
      rw [hg0, hgLj, hgLjC, hgLj0, hg0C0, hg0Cja]
      have hmul := congrArg (· * (if (0 : Fin B) = b then (1 : ℝ) else 0)) hAlice
      linarith
    · have hg0C0 : g0C0 y = g0 y := Function.update_of_ne hy0 _ _
      have hg0Cja : g0Cja y = g0 y := Function.update_of_ne hyC _ _
      have hgLjC : gLjC y = gLj y := Function.update_of_ne hyC _ _
      have hgLj0 : gLj0 y = gLj y := Function.update_of_ne hy0 _ _
      rw [hg0C0, hg0Cja, hgLjC, hgLj0]
      have hmul := congrArg (· * (if gLj y = b then (1 : ℝ) else 0)) hAlice
      linarith

end SharpBell

end

end Papers.bell_setting_bound
