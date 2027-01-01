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

public import Papers.bell_setting_bound.StrengtheningVisibility1

/-!
# StrengtheningVisibilityDualTwo

Part of the Lean 4 formalization of `other/bell-setting-bound` (Hexagon `2612.03323v1`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! #### Part 4A: Dual Bell Optimality for `X = 2, A ≥ 3` -/

section DualTwo

variable {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]

/-- Deleted bottleneck setting `y₀ = (2, 2)` for `X = 2, A ≥ 3`. -/
noncomputable def y0DualTwo (hA : 3 ≤ A) : Fin (settingBound 2 A) :=
  let a2 : PosFin A := ⟨⟨2, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  equivTwo A (by omega) (Sum.inl (a2, a2))

/-- Anchor setting `* ∈ S = univ.erase (2, 2)` for `X = 2, A ≥ 3`. -/
noncomputable def yStarDualTwo (hA : 3 ≤ A) :
    (Finset.univ.erase (y0DualTwo hA)) :=
  ⟨equivTwo A (by omega) (Sum.inr ()), by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    have hinj := (equivTwo A (by omega)).injective h
    cases hinj⟩

/-- Merged Alice marginal coefficients `h(α) = 1 + (A - 3) r - c'` for `X = 2, A ≥ 3`. -/
def hxDualTwo (A : ℕ) [NeZero A] (x : Fin 2) (a : Fin A) : ℝ :=
  if x = 0 then (if a ≠ 0 then (A : ℝ) - 3 else 0)
  else (if a ≠ 0 ∧ a.val ≠ 2 then -1 else 0)

/-- Auxiliary definition `cDualTwoRaw` in `StrengtheningVisibilityDualTwo`. -/
def cDualTwoRaw {A : ℕ} [NeZero A] (s : SettingTwo A) : ℝ :=
  match s with
  | Sum.inl _ => 0
  | Sum.inr () => -1

/-- Auxiliary definition `uDualTwoRaw` in `StrengtheningVisibilityDualTwo`. -/
def uDualTwoRaw {A : ℕ} [NeZero A] (s : SettingTwo A) (x : Fin 2) (a : Fin A) : ℝ :=
  match s with
  | Sum.inl (i, j) =>
      if j.val.val = 2 then 0
      else if x = 0 then (if a = i.val then -1 else 0) else (if a = j.val then 1 else 0)
  | Sum.inr () =>
      if x = 0 then (if a ≠ 0 then 1 else 0)
      else (if a ≠ 0 ∧ a.val ≠ 2 then 1 else 0)

/-- Auxiliary definition `ellDualTwoRaw` in `StrengtheningVisibilityDualTwo`. -/
def ellDualTwoRaw {A : ℕ} [NeZero A] (s : SettingTwo A) (α : Fin 2 → Fin A) : ℝ :=
  cDualTwoRaw s + ∑ x : Fin 2, uDualTwoRaw s x (α x)

lemma hxDualTwo_zero (A : ℕ) [NeZero A] (x : Fin 2) : hxDualTwo A x 0 = 0 := by
  simp [hxDualTwo]

lemma uDualTwoRaw_zero {A : ℕ} [NeZero A] (s : SettingTwo A) (x : Fin 2) :
    uDualTwoRaw s x 0 = 0 := by
  cases s with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    simp only [uDualTwoRaw]
    split_ifs with hj hx h0 h1
    · rfl
    · exact absurd h0.symm i.property
    · rfl
    · exact absurd h1.symm j.property
    · rfl
  | inr u =>
    cases u; simp [uDualTwoRaw]

lemma ellDualTwoRaw_inl_ne {A : ℕ} [NeZero A] (i j : PosFin A) (hj : j.val.val ≠ 2)
    (α : Fin 2 → Fin A) :
    ellDualTwoRaw (Sum.inl (i, j)) α = ellTwoRaw (Sum.inl (i, j)) α := by
  unfold ellDualTwoRaw cDualTwoRaw uDualTwoRaw ellTwoRaw
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [hj, ↓reduceIte, h10, zero_add]
  split_ifs <;> ring

lemma ellDualTwoRaw_inl_two {A : ℕ} [NeZero A] (i j : PosFin A) (hj : j.val.val = 2)
    (α : Fin 2 → Fin A) :
    ellDualTwoRaw (Sum.inl (i, j)) α = 0 := by
  unfold ellDualTwoRaw cDualTwoRaw uDualTwoRaw
  simp [hj]

lemma ellDualTwoRaw_star {A : ℕ} [NeZero A] (α : Fin 2 → Fin A) :
    ellDualTwoRaw (Sum.inr ()) α =
      (if α 0 ≠ 0 then (1 : ℝ) else 0) + (if α 1 ≠ 0 ∧ (α 1).val ≠ 2 then (1 : ℝ) else 0) - 1 := by
  unfold ellDualTwoRaw cDualTwoRaw uDualTwoRaw
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h10]
  ring

lemma min_ellDualTwoRaw_star {A : ℕ} [NeZero A] (α : Fin 2 → Fin A) :
    min 0 (ellDualTwoRaw (Sum.inr ()) α) =
      if α 0 = 0 ∧ (α 1 = 0 ∨ (α 1).val = 2) then (-1 : ℝ) else 0 := by
  rw [ellDualTwoRaw_star]
  by_cases h0 : α 0 = 0 <;> by_cases h1 : α 1 = 0 ∨ (α 1).val = 2
  · have hnot : ¬(α 1 ≠ 0 ∧ (α 1).val ≠ 2) :=
    by rintro ⟨ha, hb⟩; rcases h1 with h | h <;> contradiction
    simp only [h0, h1, hnot, ne_eq, not_true_eq_false, ↓reduceIte, and_self, zero_add, zero_sub]
    exact min_eq_right (by norm_num)
  · have hyes : α 1 ≠ 0 ∧ (α 1).val ≠ 2 := by push Not at h1; exact h1
    simp [h0, hyes.1, hyes.2]
  · have hnot : ¬(α 1 ≠ 0 ∧ (α 1).val ≠ 2) :=
    by rintro ⟨ha, hb⟩; rcases h1 with h | h <;> contradiction
    simp only [h0, hnot, ne_eq, not_false_eq_true, ↓reduceIte, false_and, add_zero, sub_self,
      min_self]
  · have hyes : α 1 ≠ 0 ∧ (α 1).val ≠ 2 := by push Not at h1; exact h1
    rw [ite_eq_left hyes]
    simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, false_and]
    exact min_eq_left (by norm_num)

omit [NeZero (settingBound 2 A)] in
/-- Deterministic minimum of `H_Two` vanishes identically on all `α : Fin 2 → Fin A`. -/
lemma dualTwo_det_eq_zero (hA : 3 ≤ A) (α : Fin 2 → Fin A) :
    (1 + ∑ x : Fin 2, hxDualTwo A x (α x)) +
      ∑ y : Finset.univ.erase (y0DualTwo hA),
        min 0 (ellDualTwoRaw ((equivTwo A (by omega)).symm y.val) α) = 0 := by
  let e := equivTwo A (by omega)
  let a2 : PosFin A := ⟨⟨2, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  -- Extend sum over `S = univ.erase y0` back to `Finset.univ` since `ellDualTwoRaw (a2, a2) = 0`
  have hsum_univ :
      (∑ y : Finset.univ.erase (y0DualTwo hA),
        min 0 (ellDualTwoRaw (e.symm y.val) α)) =
      ∑ s : SettingTwo A, min 0 (ellDualTwoRaw s α) := by
    have h1 : (∑ y : Finset.univ.erase (y0DualTwo hA),
        min 0 (ellDualTwoRaw (e.symm y.val) α)) =
        ∑ y ∈ Finset.univ.erase (y0DualTwo hA), min 0 (ellDualTwoRaw (e.symm y) α) :=
      Finset.sum_coe_sort (Finset.univ.erase (y0DualTwo hA))
        (fun y => min 0 (ellDualTwoRaw (e.symm y) α))
    rw [h1]
    have hy0_zero : min 0 (ellDualTwoRaw (e.symm (y0DualTwo hA)) α) = 0 := by
      have hs : e.symm (y0DualTwo hA) = Sum.inl (a2, a2) := by
        simp only [y0DualTwo, e, Equiv.symm_apply_apply, a2]
      rw [hs, ellDualTwoRaw_inl_two a2 a2 rfl α, min_self]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun y : Fin (settingBound 2 A) => min 0 (ellDualTwoRaw (e.symm y) α))
      (Finset.mem_univ (y0DualTwo hA))
    rw [hy0_zero, zero_add] at hadd
    rw [hadd, Equiv.sum_comp e.symm (fun s : SettingTwo A => min 0 (ellDualTwoRaw s α))]
  rw [hsum_univ]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    show (default : Unit) = () from rfl]
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [hxDualTwo, ↓reduceIte, h10, min_ellDualTwoRaw_star]
  have hpair_term : ∀ i j : PosFin A,
      min 0 (ellDualTwoRaw (Sum.inl (i, j)) α) =
        if j ≠ a2 ∧ α 0 = i.val ∧ α 1 ≠ j.val then (-1 : ℝ) else 0 := by
    intro i j
    by_cases hj : j = a2
    · subst hj
      rw [ellDualTwoRaw_inl_two i a2 rfl α, min_self]
      simp
    · have hj2 : j.val.val ≠ 2 := fun hv => hj (Subtype.ext (Fin.ext hv))
      rw [ellDualTwoRaw_inl_ne i j hj2 α, min_ellTwoRaw_pair]
      simp [hj]
  simp_rw [hpair_term]
  have hcard_erase : ((Finset.univ.erase a2).card : ℝ) = (A : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a2), Finset.card_univ, card_posFin]
    have h1 : 1 ≤ A := by omega
    have h2 : 1 ≤ A - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
  by_cases h0 : α 0 = 0
  · have hpair : (∑ i : PosFin A, ∑ j : PosFin A,
        if j ≠ a2 ∧ α 0 = i.val ∧ α 1 ≠ j.val then (-1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [h0]; simp [i.property.symm]
    rw [hpair]
    by_cases h1 : α 1 = 0 ∨ (α 1).val = 2
    · have hnot : ¬(α 1 ≠ 0 ∧ (α 1).val ≠ 2) :=
      by rintro ⟨ha, hb⟩; rcases h1 with h | h <;> contradiction
      simp only [h0, h1, hnot, ne_eq, not_true_eq_false, ↓reduceIte, and_self]; ring
    · have hyes : α 1 ≠ 0 ∧ (α 1).val ≠ 2 := by push Not at h1; exact h1
      simp [h0, hyes.1, hyes.2]
  · have hpair : (∑ i : PosFin A, ∑ j : PosFin A,
        if j ≠ a2 ∧ α 0 = i.val ∧ α 1 ≠ j.val then (-1 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.erase a2, if α 1 ≠ j.val then (-1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single ⟨α 0, h0⟩]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a2)]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [Finset.ne_of_mem_erase hj]
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : α 0 ≠ i.val := fun h => hi (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpair]
    by_cases h1 : α 1 = 0 ∨ (α 1).val = 2
    · have hnot : ¬(α 1 ≠ 0 ∧ (α 1).val ≠ 2) :=
      by rintro ⟨ha, hb⟩; rcases h1 with h | h <;> contradiction
      have hj :
          (∑ j ∈ Finset.univ.erase a2, if α 1 ≠ j.val then (-1 : ℝ) else 0) =
            -((A : ℝ) - 2) := by
        have hall : ∀ j ∈ Finset.univ.erase a2, (if α 1 ≠ j.val then (-1 : ℝ) else 0) = -1 := by
          intro j hj
          have hne : α 1 ≠ j.val := by
            rcases h1 with h10' | h12'
            · rw [h10']; exact j.property.symm
            · intro heq
              exact (Finset.ne_of_mem_erase hj) (Subtype.ext (Fin.ext (by rw [← heq, h12'])))
          exact ite_eq_left hne
        rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, hcard_erase]; ring
      rw [hj]
      simp only [h0, hnot, ne_eq, not_false_eq_true, ↓reduceIte, false_and]; ring
    · have hyes : α 1 ≠ 0 ∧ (α 1).val ≠ 2 := by push Not at h1; exact h1
      let b1 : PosFin A := ⟨α 1, hyes.1⟩
      have hb1_mem : b1 ∈ Finset.univ.erase a2 :=
        Finset.mem_erase.mpr ⟨fun h => hyes.2 (congrArg (fun z : PosFin A => z.val.val) h),
          Finset.mem_univ _⟩
      have hj :
          (∑ j ∈ Finset.univ.erase a2, if α 1 ≠ j.val then (-1 : ℝ) else 0) =
            -((A : ℝ) - 3) := by
        rw [← Finset.add_sum_erase _ _ hb1_mem]
        have hself : (if α 1 ≠ b1.val then (-1 : ℝ) else 0) = 0 := by simp [b1]
        have hrest : (∑ j ∈ (Finset.univ.erase a2).erase b1, if α 1 ≠ j.val then (-1 : ℝ) else 0) =
            (((Finset.univ.erase a2).erase b1).card : ℝ) * (-1) := by
          have hall : ∀ j ∈ (Finset.univ.erase a2).erase b1,
              (if α 1 ≠ j.val then (-1 : ℝ) else 0) = -1 := fun j hj =>
            ite_eq_left (fun heq => (Finset.ne_of_mem_erase hj) (Subtype.ext heq.symm))
          rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
        rw [hself, zero_add, hrest, Finset.card_erase_of_mem hb1_mem,
            Finset.card_erase_of_mem (Finset.mem_univ a2), Finset.card_univ, card_posFin]
        have h1' : 1 ≤ A := by omega
        have h2' : 1 ≤ A - 1 := by omega
        have h3' : 1 ≤ A - 1 - 1 := by omega
        rw [Nat.cast_sub h3', Nat.cast_sub h2', Nat.cast_sub h1']; push_cast; ring
      rw [hj]
      rw [ite_eq_left hyes]
      simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, false_and]; ring

omit [NeZero A] [NeZero B] [NeZero (settingBound 2 A)] in
private lemma padPOVM_sum_pos_dualTwo {O : ℕ} [NeZero O] (hO : 2 ≤ O)
    (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (hf0 : f 0 = 0) :
    (∑ o : PosFin O, f (padPOVM hO P o.val)) = f (P 1) := by
  let o1 : PosFin O := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  rw [Finset.sum_eq_single o1]
  · simp [padPOVM, o1]
  · intro o _ ho
    have hne1 : o.val.val ≠ 1 := fun hv => ho (Subtype.ext (Fin.ext hv))
    have hne0 : o.val.val ≠ 0 := fun hv => o.property (Fin.ext hv)
    have hge : ¬ o.val.val < 2 := by omega
    simp [padPOVM, hge, hf0]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [NeZero (settingBound 2 A)] in
private lemma evalSubBell_dualTwo_pQTwo_pair (hA : 3 ≤ A) (hB : 2 ≤ B) :
    let e := equivTwo A (by omega)
    (∑ i : PosFin A, ∑ j : PosFin A, ∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
      uDualTwoRaw (Sum.inl (i, j)) x a.val *
        pQTwo A B (by omega) hB a.val b.val x (e (Sum.inl (i, j)))) =
    -((A : ℝ) - 3) * (1 / 2) - 9 / 20 + 1 / 10 := by
  intro e
  let a1 : PosFin A := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  let a2 : PosFin A := ⟨⟨2, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  have ha12 : a1 ≠ a2 := by
    intro h; exact absurd (congrArg (fun z : PosFin A => z.val.val) h) (by simp [a1, a2])
  rw [Finset.sum_eq_single a1]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a2)]
    have ha2_zero : (∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
        uDualTwoRaw (Sum.inl (a1, a2)) x a.val *
          pQTwo A B (by omega) hB a.val b.val x (e (Sum.inl (a1, a2)))) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [uDualTwoRaw, a2]
    rw [ha2_zero, zero_add]
    have ha1_mem : a1 ∈ Finset.univ.erase a2 :=
      Finset.mem_erase.mpr ⟨ha12, Finset.mem_univ a1⟩
    rw [← Finset.add_sum_erase _ _ ha1_mem]
    have h11 : (∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
        uDualTwoRaw (Sum.inl (a1, a1)) x a.val *
          pQTwo A B (by omega) hB a.val b.val x (e (Sum.inl (a1, a1)))) =
        -(9 / 20) + 1 / 10 := by
      rw [Fin.sum_univ_two]
      have h0 : (∑ a : PosFin A, ∑ b : PosFin B,
          uDualTwoRaw (Sum.inl (a1, a1)) 0 a.val *
            pQTwo A B (by omega) hB a.val b.val 0 (e (Sum.inl (a1, a1)))) = -(9 / 20) := by
        rw [Finset.sum_eq_single a1]
        · simp only [uDualTwoRaw, a1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
            pQTwo, aliceTwo_zero, bobTwo, e, Equiv.symm_apply_apply]
          rw [← Finset.mul_sum, padPOVM_sum_pos_dualTwo hB pB1
            (fun N => bornQ (padPOVM (by omega) pAr ⟨1, by omega⟩) N) (bornQ_zero_right _)]
          have ha1_pad : padPOVM (O := A) (by omega) pAr ⟨1, by omega⟩ = pAr 1 :=
            by simp [padPOVM]
          rw [ha1_pad, bornQ_pAr1_pB1_1]; ring
        · intro a _ ha
          have hne : a.val ≠ a1.val := fun h => ha (Subtype.ext h)
          simp [uDualTwoRaw, a1, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : (∑ a : PosFin A, ∑ b : PosFin B,
          uDualTwoRaw (Sum.inl (a1, a1)) 1 a.val *
            pQTwo A B (by omega) hB a.val b.val 1 (e (Sum.inl (a1, a1)))) = 1 / 10 := by
        rw [Finset.sum_eq_single a1]
        · simp only [uDualTwoRaw, a1, show (1 : ℕ) ≠ 2 by decide,
          show (1 : Fin 2) ≠ 0 by decide,
            ↓reduceIte, one_mul, pQTwo, aliceTwo_one, bobTwo, e, Equiv.symm_apply_apply]
          rw [padPOVM_sum_pos_dualTwo hB pB1
            (fun N => bornQ (padPOVM (by omega) pAc ⟨1, by omega⟩) N) (bornQ_zero_right _)]
          have ha1_pad : padPOVM (O := A) (by omega) pAc ⟨1, by omega⟩ = pAc 1 :=
            by simp [padPOVM]
          rw [ha1_pad, bornQ_pAc1_pB1_1]
        · intro a _ ha
          have hne : a.val ≠ a1.val := fun h => ha (Subtype.ext h)
          simp [uDualTwoRaw, a1, show (1 : Fin 2) ≠ 0 by decide, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, h1]
    have h1j : ∀ j ∈ (Finset.univ.erase a2).erase a1,
        (∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
          uDualTwoRaw (Sum.inl (a1, j)) x a.val *
            pQTwo A B (by omega) hB a.val b.val x (e (Sum.inl (a1, j)))) = -(1 / 2) := by
      intro j hj
      have hj_ne1 : j.val.val ≠ 1 :=
        fun hv => (Finset.ne_of_mem_erase hj) (Subtype.ext (Fin.ext hv))
      have hj_ne2 : j.val.val ≠ 2 := fun hv =>
        (Finset.ne_of_mem_erase (Finset.mem_erase.mp hj).2) (Subtype.ext (Fin.ext hv))
      have hj_ge2 : ¬ j.val.val < 2 := by
        have hne0 : j.val.val ≠ 0 := fun hv => j.property (Fin.ext hv)
        omega
      rw [Fin.sum_univ_two]
      have h0 : (∑ a : PosFin A, ∑ b : PosFin B,
          uDualTwoRaw (Sum.inl (a1, j)) 0 a.val *
            pQTwo A B (by omega) hB a.val b.val 0 (e (Sum.inl (a1, j)))) = -(1 / 2) := by
        rw [Finset.sum_eq_single a1]
        · simp only [uDualTwoRaw, hj_ne2, ↓reduceIte, pQTwo, aliceTwo_zero, bobTwo,
            e, Equiv.symm_apply_apply, a1, hj_ne1]
          rw [← Finset.mul_sum, padPOVM_sum_pos_dualTwo hB pDet1
            (fun N => bornQ (padPOVM (by omega) pAr ⟨1, by omega⟩) N) (bornQ_zero_right _)]
          have ha1_pad : padPOVM (O := A) (by omega) pAr ⟨1, by omega⟩ = pAr 1 :=
            by simp [padPOVM]
          rw [ha1_pad, pDet1_one, bornQ_pAr1_I]; ring
        · intro a _ ha
          have hne : a.val ≠ a1.val := fun h => ha (Subtype.ext h)
          simp [uDualTwoRaw, hj_ne2, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : (∑ a : PosFin A, ∑ b : PosFin B,
          uDualTwoRaw (Sum.inl (a1, j)) 1 a.val *
            pQTwo A B (by omega) hB a.val b.val 1 (e (Sum.inl (a1, j)))) = 0 := by
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_eq_zero fun b _ => ?_
          simp only [pQTwo, aliceTwo_one, padPOVM, hj_ge2, dite_false, bornQ_zero_left,
            mul_zero]
        · intro a _ ha
          have hne : a.val ≠ j.val := fun h => ha (Subtype.ext h)
          simp [uDualTwoRaw, hj_ne2, show (1 : Fin 2) ≠ 0 by decide, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, h1, add_zero]
    rw [h11, Finset.sum_congr rfl h1j, Finset.sum_const,
        Finset.card_erase_of_mem ha1_mem, Finset.card_erase_of_mem (Finset.mem_univ a2),
        Finset.card_univ, card_posFin, nsmul_eq_mul]
    have h1' : 1 ≤ A := by omega
    have h2' : 1 ≤ A - 1 := by omega
    have h3' : 1 ≤ A - 1 - 1 := by omega
    rw [Nat.cast_sub h3', Nat.cast_sub h2', Nat.cast_sub h1']; push_cast; ring
  · intro i _ hi
    have hi_ne1 : i.val.val ≠ 1 := fun hv => hi (Subtype.ext (Fin.ext hv))
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have hNb0 : bobTwo A B (by omega) hB (e (Sum.inl (i, j))) b.val = 0 := by
      simp only [bobTwo, e, Equiv.symm_apply_apply, hi_ne1, ↓reduceIte, padPOVM]
      split_ifs with hlt
      · have hb1 : (⟨b.val.val, hlt⟩ : Fin 2) = 1 := by
          have hne0 : b.val.val ≠ 0 := fun hv => b.property (Fin.ext hv)
          exact Fin.ext (show b.val.val = 1 by omega)
        rw [hb1]; rfl
      · rfl
    simp [pQTwo, hNb0, bornQ_zero_right]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [NeZero (settingBound 2 A)] in
/-- Dual Bell evaluation on `pQTwo`: `H_Two(pQTwo) = -1/5`. -/
lemma evalSubBell_dualTwo_pQTwo (hA : 3 ≤ A) (hB : 2 ≤ B) :
    let e := equivTwo A (by omega)
    evalSubBell (Finset.univ.erase (y0DualTwo hA)) (yStarDualTwo hA) 1 (hxDualTwo A)
      (fun y => cDualTwoRaw (e.symm y.val)) (fun y => uDualTwoRaw (e.symm y.val))
      (pQTwo A B (by omega) hB) = -(1 : ℝ) / 5 := by
  intro e
  let a2 : PosFin A := ⟨⟨2, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  have hbob_sum : ∀ y, ∑ b : Fin B, bobTwo A B (by omega) hB y b = 1 := fun y => by
    unfold bobTwo
    cases (equivTwo A (by omega)).symm y with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      dsimp only
      split_ifs
      · exact (isPOVM_padPOVM hB isPOVM_pB1).2
      · exact (isPOVM_padPOVM hB isPOVM_pDet1).2
      · exact (isPOVM_padPOVM hB isPOVM_pDet0).2
    | inr u => cases u; exact (isPOVM_padPOVM hB isPOVM_pB2).2
  have halice_sum : ∀ x, ∑ a : Fin A, aliceTwo A (by omega) x a = 1 :=
    Fin.forall_fin_two.mpr ⟨(isPOVM_padPOVM (by omega) isPOVM_pAr).2,
      (isPOVM_padPOVM (by omega) isPOVM_pAc).2⟩
  -- Helper to lift sums over `S = univ.erase y0DualTwo` to `SettingTwo A` when the `(a2, a2)` term
  -- is 0
  have hlift_S : ∀ (φ : SettingTwo A → ℝ), φ (Sum.inl (a2, a2)) = 0 →
      (∑ y : Finset.univ.erase (y0DualTwo hA), φ (e.symm y.val)) = ∑ s : SettingTwo A, φ s := by
    intro φ hφ0
    have h1 : (∑ y : Finset.univ.erase (y0DualTwo hA), φ (e.symm y.val)) =
        ∑ y ∈ Finset.univ.erase (y0DualTwo hA), φ (e.symm y) :=
      Finset.sum_coe_sort (Finset.univ.erase (y0DualTwo hA)) (fun y => φ (e.symm y))
    rw [h1]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun y : Fin (settingBound 2 A) => φ (e.symm y)) (Finset.mem_univ (y0DualTwo hA))
    have hy0 : φ (e.symm (y0DualTwo hA)) = 0 := by
      have hs : e.symm (y0DualTwo hA) = Sum.inl (a2, a2) := by
        simp only [y0DualTwo, e, Equiv.symm_apply_apply, a2]
      rw [hs, hφ0]
    rw [hy0, zero_add] at hadd
    rw [hadd, Equiv.sum_comp e.symm φ]
  unfold evalSubBell
  -- Part 1: Alice marginals
  have hpart1 :
      (∑ x : Fin 2, ∑ a : PosFin A, hxDualTwo A x a.val *
        ∑ b : Fin B, pQTwo A B (by omega) hB a.val b x (yStarDualTwo hA).val) =
      ((A : ℝ) - 3) * (1 / 2) - 1 / 2 := by
    rw [Fin.sum_univ_two]
    have hx0 : (∑ a : PosFin A, hxDualTwo A 0 a.val *
        ∑ b : Fin B, pQTwo A B (by omega) hB a.val b 0 (yStarDualTwo hA).val) =
        ((A : ℝ) - 3) * (1 / 2) := by
      have hstep : ∀ a : PosFin A,
          hxDualTwo A 0 a.val *
            ∑ b : Fin B, pQTwo A B (by omega) hB a.val b 0 (yStarDualTwo hA).val =
          ((A : ℝ) - 3) * bornQ (padPOVM (by omega) pAr a.val) 1 := by
        intro a
        simp only [hxDualTwo, ↓reduceIte, a.property, ne_eq, not_false_eq_true, pQTwo,
          aliceTwo_zero]
        rw [bornQ_sum_right _ (hbob_sum _)]
      simp_rw [hstep, ← Finset.mul_sum]
      rw [padPOVM_sum_pos_dualTwo (by omega) pAr (fun M => bornQ M 1) (bornQ_zero_left 1),
        bornQ_pAr1_I]
    have hx1 : (∑ a : PosFin A, hxDualTwo A 1 a.val *
        ∑ b : Fin B, pQTwo A B (by omega) hB a.val b 1 (yStarDualTwo hA).val) = -(1 / 2) := by
      have hstep : ∀ a : PosFin A,
          hxDualTwo A 1 a.val *
            ∑ b : Fin B, pQTwo A B (by omega) hB a.val b 1 (yStarDualTwo hA).val =
          (-1) * bornQ (padPOVM (by omega) pAc a.val) 1 := by
        intro a
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        by_cases ha2 : a.val.val = 2
        · have hge : ¬ (2 : ℕ) < 2 := by omega
          simp only [hxDualTwo, h10, ha2, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_mul,
            pQTwo, aliceTwo_one, padPOVM, hge, dite_false, bornQ_zero_left, mul_zero]
        · simp only [hxDualTwo, h10, a.property, ha2, ne_eq, not_false_eq_true, and_self,
            ↓reduceIte, pQTwo, aliceTwo_one]
          rw [bornQ_sum_right _ (hbob_sum _)]
      simp_rw [hstep, ← Finset.mul_sum]
      rw [padPOVM_sum_pos_dualTwo (by omega) pAc (fun M => bornQ M 1) (bornQ_zero_left 1),
        bornQ_pAc1_I]
      ring
    rw [hx0, hx1]; ring
  -- Part 2: Bob marginals (only `*` has cDualTwoRaw ≠ 0)
  have hpart2 :
      (∑ y : Finset.univ.erase (y0DualTwo hA), cDualTwoRaw (e.symm y.val) *
        ∑ a : Fin A, ∑ b : PosFin B, pQTwo A B (by omega) hB a b.val 0 y.val) = -(1 / 2) := by
    have heq : (∑ y : Finset.univ.erase (y0DualTwo hA), cDualTwoRaw (e.symm y.val) *
        ∑ a : Fin A, ∑ b : PosFin B, pQTwo A B (by omega) hB a b.val 0 y.val) =
        ∑ s : SettingTwo A, cDualTwoRaw s *
          ∑ a : Fin A, ∑ b : PosFin B, pQTwo A B (by omega) hB a b.val 0 (e s) := by
      have := hlift_S (fun s => cDualTwoRaw s *
        ∑ a : Fin A, ∑ b : PosFin B, pQTwo A B (by omega) hB a b.val 0 (e s))
        (by simp [cDualTwoRaw])
      simpa only [Equiv.apply_symm_apply] using this
    rw [heq]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, show (default : Unit) = () from rfl]
    have hinl : (∑ ij : PosFin A × PosFin A, cDualTwoRaw (Sum.inl ij) *
        ∑ a : Fin A, ∑ b : PosFin B, pQTwo A B (by omega) hB a b.val 0 (e (Sum.inl ij))) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [cDualTwoRaw]
    rw [hinl, zero_add]
    have hstar : (∑ a : Fin A, ∑ b : PosFin B, pQTwo A B (by omega) hB a b.val 0 (e (Sum.inr ()))) =
        1 / 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ b : PosFin B,
          (∑ a : Fin A, pQTwo A B (by omega) hB a b.val 0 (e (Sum.inr ()))) =
          bornQ 1 (padPOVM hB pB2 b.val) := fun b => by
        simp only [pQTwo, bobTwo, e, Equiv.symm_apply_apply]
        exact bornQ_sum_left (halice_sum 0) _
      simp_rw [hinner]
      rw [padPOVM_sum_pos_dualTwo hB pB2 (fun N => bornQ 1 N) (bornQ_zero_right 1), bornQ_I_pB2_1]
    simp only [cDualTwoRaw, hstar]; ring
  -- Part 3: Joint terms
  have hpart3 :
      (∑ x : Fin 2, ∑ y : Finset.univ.erase (y0DualTwo hA), ∑ a : PosFin A, ∑ b : PosFin B,
        uDualTwoRaw (e.symm y.val) x a.val * pQTwo A B (by omega) hB a.val b.val x y.val) =
      -((A : ℝ) - 3) * (1 / 2) - 9 / 20 + 1 / 10 + 1 / 10 + 1 / 20 := by
    rw [Finset.sum_comm]
    have heq : (∑ y : Finset.univ.erase (y0DualTwo hA), ∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
        uDualTwoRaw (e.symm y.val) x a.val * pQTwo A B (by omega) hB a.val b.val x y.val) =
        ∑ s : SettingTwo A, ∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
          uDualTwoRaw s x a.val * pQTwo A B (by omega) hB a.val b.val x (e s) := by
      have := hlift_S (fun s => ∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
        uDualTwoRaw s x a.val * pQTwo A B (by omega) hB a.val b.val x (e s)) (by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ =>
            Finset.sum_eq_zero fun b _ => ?_
          simp [uDualTwoRaw, a2])
      simpa only [Equiv.apply_symm_apply] using this
    rw [heq]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
      show (default : Unit) = () from rfl]
    have hstar_j :
        (∑ x : Fin 2, ∑ a : PosFin A, ∑ b : PosFin B,
          uDualTwoRaw (Sum.inr ()) x a.val *
            pQTwo A B (by omega) hB a.val b.val x (e (Sum.inr ()))) =
        1 / 10 + 1 / 20 := by
      rw [Fin.sum_univ_two]
      have hs0 : (∑ a : PosFin A, ∑ b : PosFin B,
          uDualTwoRaw (Sum.inr ()) 0 a.val *
            pQTwo A B (by omega) hB a.val b.val 0 (e (Sum.inr ()))) =
          1 / 10 := by
        have hstep : ∀ a : PosFin A,
            (∑ b : PosFin B, uDualTwoRaw (Sum.inr ()) 0 a.val *
              pQTwo A B (by omega) hB a.val b.val 0 (e (Sum.inr ()))) =
            bornQ (padPOVM (by omega) pAr a.val) (pB2 1) := fun a => by
          simp only [uDualTwoRaw, ↓reduceIte, a.property, ne_eq, not_false_eq_true, one_mul,
            pQTwo, aliceTwo_zero, bobTwo, e, Equiv.symm_apply_apply]
          exact padPOVM_sum_pos_dualTwo hB pB2 (fun N => bornQ (padPOVM (by omega) pAr a.val) N)
            (bornQ_zero_right _)
        simp_rw [hstep]
        rw [padPOVM_sum_pos_dualTwo (by omega) pAr (fun M => bornQ M (pB2 1)) (bornQ_zero_left _),
          bornQ_pAr1_pB2_1]
      have hs1 : (∑ a : PosFin A, ∑ b : PosFin B,
          uDualTwoRaw (Sum.inr ()) 1 a.val *
            pQTwo A B (by omega) hB a.val b.val 1 (e (Sum.inr ()))) =
          1 / 20 := by
        have hstep : ∀ a : PosFin A,
            (∑ b : PosFin B, uDualTwoRaw (Sum.inr ()) 1 a.val *
              pQTwo A B (by omega) hB a.val b.val 1 (e (Sum.inr ()))) =
            bornQ (padPOVM (by omega) pAc a.val) (pB2 1) := fun a => by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          by_cases ha2 : a.val.val = 2
          · have hge : ¬ (2 : ℕ) < 2 := by omega
            simp only [uDualTwoRaw, h10, ha2, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
              zero_mul,
              Finset.sum_const_zero, padPOVM, hge, dite_false, bornQ_zero_left]
          · simp only [uDualTwoRaw, h10, a.property, ha2, ne_eq, not_false_eq_true, and_self,
              ↓reduceIte, one_mul, pQTwo, aliceTwo_one, bobTwo, e, Equiv.symm_apply_apply]
            exact padPOVM_sum_pos_dualTwo hB pB2 (fun N => bornQ (padPOVM (by omega) pAc a.val) N)
              (bornQ_zero_right _)
        simp_rw [hstep]
        rw [padPOVM_sum_pos_dualTwo (by omega) pAc (fun M => bornQ M (pB2 1)) (bornQ_zero_left _),
          bornQ_pAc1_pB2_1]
      rw [hs0, hs1]
    rw [evalSubBell_dualTwo_pQTwo_pair hA hB, hstar_j]; ring
  rw [hpart1, hpart2, hpart3]
  ring

/-- Universal evaluation of `H_Two` on any full-support minimizing diagonal centroid
(covers BOTH `pCirc` and `pCircBalanced` simultaneously!). -/
lemma evalSubBell_dualTwo_of_minimizing (hA : 3 ≤ A)
    {R : Fin (settingBound 2 A) → (Fin 2 → Fin A) → Fin B → ℝ}
    (hR1 : ∀ y α, ∑ b : Fin B, R y α b = 1)
    (hRmin : ∀ y α, (∑ b : PosFin B, R y α b.val) * (facetFamilyTwo A (by omega)).ell y α =
      min 0 ((facetFamilyTwo A (by omega)).ell y α)) :
    let e := equivTwo A (by omega)
    evalSubBell (Finset.univ.erase (y0DualTwo hA)) (yStarDualTwo hA) 1 (hxDualTwo A)
      (fun y => cDualTwoRaw (e.symm y.val)) (fun y => uDualTwoRaw (e.symm y.val))
      (pDiagSupport Finset.univ R) =
    ((A ^ 2 : ℕ) : ℝ)⁻¹ * R (e (Sum.inr ())) (pairFn 0 ⟨2, by omega⟩) 0 := by
  intro e
  rw [evalSubBell_pDiagSupport (Finset.univ.erase (y0DualTwo hA)) (yStarDualTwo hA) 1 (hxDualTwo A)
    (hxDualTwo_zero A) _ _ (fun y x => uDualTwoRaw_zero _ x) ⟨fun _ => 0, Finset.mem_univ _⟩ hR1]
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  congr 1
  let α02 : Fin 2 → Fin A := pairFn 0 ⟨2, by omega⟩
  -- Rewrite each `α`-term as `∑ y ∈ S, ((∑ b : PosFin B, R y α b) * ell'_y α - min 0 (ell'_y α))`
  have hterm_eq : ∀ α : Fin 2 → Fin A,
      (1 + ∑ x : Fin 2, hxDualTwo A x (α x)) +
        ∑ y : Finset.univ.erase (y0DualTwo hA),
          (∑ b : PosFin B, R y.val α b.val) * ellDualTwoRaw (e.symm y.val) α =
      if α = α02 then R (e (Sum.inr ())) α02 0 else 0 := by
    intro α
    have hdet0 := dualTwo_det_eq_zero hA α
    have hdiff :
        (1 + ∑ x : Fin 2, hxDualTwo A x (α x)) +
          ∑ y : Finset.univ.erase (y0DualTwo hA),
            (∑ b : PosFin B, R y.val α b.val) * ellDualTwoRaw (e.symm y.val) α =
        ∑ y : Finset.univ.erase (y0DualTwo hA),
          ((∑ b : PosFin B, R y.val α b.val) * ellDualTwoRaw (e.symm y.val) α -
            min 0 (ellDualTwoRaw (e.symm y.val) α)) := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [hdiff]
    -- Every `y ≠ *` in `S` contributes `0`
    rw [Finset.sum_eq_single (yStarDualTwo hA)]
    · have hstar_s : e.symm (yStarDualTwo hA).val = Sum.inr () := by
        simp [yStarDualTwo, e]
      rw [hstar_s]
      by_cases hα : α = α02
      · subst hα
        rw [ite_eq_left rfl]
        have hell' : ellDualTwoRaw (Sum.inr ()) α02 = -1 := by
          rw [ellDualTwoRaw_star]
          simp [α02]
        rw [hell', min_eq_right (by norm_num)]
        have hsum1 := hR1 (yStarDualTwo hA).val α02
        rw [sum_fin_eq_zero_add_pos] at hsum1
        change (∑ b : PosFin B, R (e (Sum.inr ())) α02 b.val) * (-1) - (-1) =
          R (e (Sum.inr ())) α02 0
        have hsum1' : R (e (Sum.inr ())) α02 0 + ∑ b : PosFin B, R (e (Sum.inr ())) α02 b.val = 1 :=
          by
          simpa [yStarDualTwo, e] using hsum1
        linarith
      · rw [ite_eq_right hα]
        by_cases h12 : (α 1).val = 2
        · -- Since `α ≠ (0, 2)` and `α 1 = 2`, we must have `α 0 ≠ 0`, so `ellDualTwoRaw * α = 0`!
          have h0 : α 0 ≠ 0 := by
            intro h00
            apply hα
            rw [eq_pairFn α]
            have h1eq : α 1 = ⟨2, by omega⟩ := Fin.ext h12
            rw [h00, h1eq]
          have hell' : ellDualTwoRaw (Sum.inr ()) α = 0 := by
            rw [ellDualTwoRaw_star]
            simp [h0, h12]
          rw [hell', mul_zero, min_self, sub_self]
        · -- When `α 1 ≠ 2`, `ellDualTwoRaw * α = ellTwoRaw * α = (facetFamilyTwo).ell * α`!
          have heq_ell : ellDualTwoRaw (Sum.inr ()) α =
              (facetFamilyTwo A (by omega)).ell (yStarDualTwo hA).val α := by
            simp only [facetFamilyTwo, yStarDualTwo, Equiv.symm_apply_apply, ellTwoRaw]
            rw [ellDualTwoRaw_star]
            simp [h12]
          rw [heq_ell, hRmin (yStarDualTwo hA).val α, sub_self]
    · intro y _ hy
      cases hs : e.symm y.val with
      | inr u =>
        cases u
        exfalso
        apply hy
        apply Subtype.ext
        have : y.val = e (Sum.inr ()) := by rw [← hs, e.apply_symm_apply]
        exact this
      | inl ij =>
        rcases ij with ⟨i, j⟩
        by_cases hj2 : j.val.val = 2
        · rw [ellDualTwoRaw_inl_two i j hj2 α, mul_zero, min_self, sub_self]
        · rw [ellDualTwoRaw_inl_ne i j hj2 α]
          have heq_ell : ellTwoRaw (Sum.inl (i, j)) α = (facetFamilyTwo A (by omega)).ell y.val α :=
            by
            simp only [facetFamilyTwo, e, hs]
          rw [heq_ell, hRmin y.val α, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconv : ∀ α : Fin 2 → Fin A,
      ((1 + ∑ x : Fin 2, hxDualTwo A x (α x)) +
        ∑ y : Finset.univ.erase (y0DualTwo hA),
          (∑ b : PosFin B, R y.val α b.val) *
            (cDualTwoRaw (e.symm y.val) + ∑ x : Fin 2, uDualTwoRaw (e.symm y.val) x (α x))) =
      if α = α02 then R (e (Sum.inr ())) α02 0 else 0 := hterm_eq
  rw [Finset.sum_congr rfl fun α _ => hconv α]
  simp [α02]

/-- **Theorem 13 (Part 2 — Necessity for `X = 2, A ≥ 3`):** No `λ > optVis 2 A B` keeps
`(1 - λ) p° + λ p_Q` local on every deleted setting. -/
theorem optVis_necessity_two {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (hB : 2 ≤ B) {lam : ℝ} (hgt : optVis 2 A B < lam) :
    ∃ y₀ : Fin (settingBound 2 A),
      ¬ IsLocalOn (Finset.univ.erase y₀)
        (mixBehavior (pCirc (B := B) (facetFamilyTwo A (by omega)))
          (pQTwo A B (by omega) hB) lam) := by
  refine ⟨y0DualTwo hA, fun hloc => ?_⟩
  let e := equivTwo A (by omega)
  have hnonneg := evalSubBell_nonneg_of_isLocalOn (yStarDualTwo hA) (h₀ := 1)
    (hx := hxDualTwo A) (hxDualTwo_zero A)
    (c := fun y => cDualTwoRaw (e.symm y.val)) (u := fun y => uDualTwoRaw (e.symm y.val))
    (fun y x => uDualTwoRaw_zero (e.symm y.val) x)
    (fun α => le_of_eq (dualTwo_det_eq_zero hA α).symm) hloc
  rw [evalSubBell_convexComb, evalSubBell_dualTwo_pQTwo hA hB, pCirc_eq_pDiagSupport] at hnonneg
  have hRmin : ∀ y α, (∑ b : PosFin B, respR (B := B) (facetFamilyTwo A (by omega)) y α b.val) *
      (facetFamilyTwo A (by omega)).ell y α = min 0 ((facetFamilyTwo A (by omega)).ell y α) := by
    intro y α
    have hmul : (∑ b : PosFin B, respR (B := B) (facetFamilyTwo A (by omega)) y α b.val) *
        (facetFamilyTwo A (by omega)).ell y α =
        ∑ b : Fin B, respR (B := B) (facetFamilyTwo A (by omega)) y α b *
          ((if b ≠ 0 then (1 : ℝ) else 0) * (facetFamilyTwo A (by omega)).ell y α) := by
      rw [sum_fin_eq_zero_add_pos, Finset.sum_mul]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun b _ => by simp [b.property]
    rw [hmul]
    have heq : ∀ b : Fin B,
        respR (B := B) (facetFamilyTwo A (by omega)) y α b *
          ((if b ≠ 0 then (1 : ℝ) else 0) * (facetFamilyTwo A (by omega)).ell y α) =
        respR (B := B) (facetFamilyTwo A (by omega)) y α b *
          min 0 ((facetFamilyTwo A (by omega)).ell y α) := by
      intro b
      classical
      by_cases hb : b ∈ minSet (B := B) (facetFamilyTwo A (by omega)) y α
      · rw [(mem_minSet_iff _ y α b).mp hb]
      · have h0 : respR (B := B) (facetFamilyTwo A (by omega)) y α b = 0 := by
          unfold respR; rw [ite_eq_right hb]
        simp [h0]
    simp_rw [heq, ← Finset.sum_mul, sum_respR _ hB y α, one_mul]
  have hpCirc := evalSubBell_dualTwo_of_minimizing hA (sum_respR _ hB) hRmin
  have hell0 : (facetFamilyTwo A (by omega)).ell (e (Sum.inr ())) (pairFn 0 ⟨2, by omega⟩) = 0 := by
    simp only [facetFamilyTwo, e, Equiv.symm_apply_apply, ellTwoRaw, pairFn_zero, pairFn_one,
      ne_eq, not_true_eq_false, ↓reduceIte]
    have h20 : (⟨2, by omega⟩ : Fin A) ≠ 0 := by
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    simp [h20]
  dsimp only at hpCirc
  rw [respR_zero_of_ell_eq_zero _ _ _ hell0] at hpCirc
  rw [hpCirc] at hnonneg
  have hne : ¬(2 = 2 ∧ A = 2) := by omega
  rw [optVis_of_ne hne] at hgt
  have hA2B_pos : (0 : ℝ) < ((A ^ 2 * B : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  have hden_pos : (0 : ℝ) < 5 + ((A ^ 2 * B : ℕ) : ℝ) := by linarith
  have hlt_mul : (5 : ℝ) < lam * (5 + ((A ^ 2 * B : ℕ) : ℝ)) := (div_lt_iff₀ hden_pos).mp hgt
  have hcast : ((A ^ 2 : ℕ) : ℝ)⁻¹ * (B : ℝ)⁻¹ = (((A ^ 2 * B : ℕ) : ℝ))⁻¹ := by
    rw [← mul_inv, ← Nat.cast_mul]
  rw [hcast] at hnonneg
  have hmul_nonneg : 0 ≤ ((1 - lam) * (((A ^ 2 * B : ℕ) : ℝ))⁻¹ + lam * (-(1 : ℝ) / 5)) *
      ((A ^ 2 * B : ℕ) : ℝ) :=
    mul_nonneg hnonneg (le_of_lt hA2B_pos)
  have hsimp : ((1 - lam) * (((A ^ 2 * B : ℕ) : ℝ))⁻¹ + lam * (-(1 : ℝ) / 5)) *
      ((A ^ 2 * B : ℕ) : ℝ) =
      (1 - lam) - (lam * ((A ^ 2 * B : ℕ) : ℝ)) / 5 := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hA2B_pos), mul_one]
    ring
  rw [hsimp] at hmul_nonneg
  linarith

/-- **Theorem 14 (Part 2 — Necessity for `X = 2, A ≥ 3`):** No `λ > optVisBalanced 2 A` keeps
`(1 - λ) p̃° + λ p_Q` local on every deleted setting. -/
theorem optVisBalanced_necessity_two {A B : ℕ} [NeZero A] [NeZero B] [NeZero (settingBound 2 A)]
    (hA : 3 ≤ A) (hB : 2 ≤ B) {lam : ℝ} (hgt : optVisBalanced 2 A < lam) :
    ∃ y₀ : Fin (settingBound 2 A),
      ¬ IsLocalOn (Finset.univ.erase y₀)
        (mixBehavior (pCircBalanced (B := B) (facetFamilyTwo A (by omega)))
          (pQTwo A B (by omega) hB) lam) := by
  refine ⟨y0DualTwo hA, fun hloc => ?_⟩
  let e := equivTwo A (by omega)
  have hnonneg := evalSubBell_nonneg_of_isLocalOn (yStarDualTwo hA) (h₀ := 1)
    (hx := hxDualTwo A) (hxDualTwo_zero A)
    (c := fun y => cDualTwoRaw (e.symm y.val)) (u := fun y => uDualTwoRaw (e.symm y.val))
    (fun y x => uDualTwoRaw_zero (e.symm y.val) x)
    (fun α => le_of_eq (dualTwo_det_eq_zero hA α).symm) hloc
  rw [evalSubBell_convexComb, evalSubBell_dualTwo_pQTwo hA hB] at hnonneg
  unfold pCircBalanced at hnonneg
  have hpBal := evalSubBell_dualTwo_of_minimizing hA
    (sum_respRBalanced _ hB) (sum_pos_respRBalanced_mul_ell _ hB)
  have hell0 : (facetFamilyTwo A (by omega)).ell (e (Sum.inr ())) (pairFn 0 ⟨2, by omega⟩) = 0 := by
    simp only [facetFamilyTwo, e, Equiv.symm_apply_apply, ellTwoRaw, pairFn_zero, pairFn_one,
      ne_eq, not_true_eq_false, ↓reduceIte]
    have h20 : (⟨2, by omega⟩ : Fin A) ≠ 0 := by
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    simp [h20]
  dsimp only at hpBal
  rw [respRBalanced_zero_of_ell_eq_zero _ _ _ hell0] at hpBal
  rw [hpBal] at hnonneg
  have hne : ¬(2 = 2 ∧ A = 2) := by omega
  rw [optVisBalanced_of_ne hne] at hgt
  have hA2_pos : (0 : ℝ) < ((A ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hden_pos : (0 : ℝ) < 5 + 2 * ((A ^ 2 : ℕ) : ℝ) := by linarith
  have hlt_mul : (5 : ℝ) < lam * (5 + 2 * ((A ^ 2 : ℕ) : ℝ)) := (div_lt_iff₀ hden_pos).mp hgt
  have hmul_nonneg : 0 ≤ ((1 - lam) * (((A ^ 2 : ℕ) : ℝ)⁻¹ * (1 / 2)) + lam * (-(1 : ℝ) / 5)) *
      (2 * ((A ^ 2 : ℕ) : ℝ)) :=
    mul_nonneg hnonneg (by linarith)
  have hsimp : ((1 - lam) * (((A ^ 2 : ℕ) : ℝ)⁻¹ * (1 / 2)) + lam * (-(1 : ℝ) / 5)) *
      (2 * ((A ^ 2 : ℕ) : ℝ)) =
      (1 - lam) - (lam * (2 * ((A ^ 2 : ℕ) : ℝ))) / 5 := by
    have hinv : (((A ^ 2 : ℕ) : ℝ)⁻¹ * (1 / 2)) * (2 * ((A ^ 2 : ℕ) : ℝ)) = 1 := by
      calc
        (((A ^ 2 : ℕ) : ℝ)⁻¹ * (1 / 2)) * (2 * ((A ^ 2 : ℕ) : ℝ))
          = (((A ^ 2 : ℕ) : ℝ)⁻¹ * ((A ^ 2 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * 2) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ (ne_of_gt hA2_pos)]; norm_num
        _ = 1 := mul_one 1
    calc
      ((1 - lam) * (((A ^ 2 : ℕ) : ℝ)⁻¹ * (1 / 2)) + lam * (-(1 : ℝ) / 5)) * (2 * ((A ^ 2 : ℕ) : ℝ))
        = (1 - lam) * ((((A ^ 2 : ℕ) : ℝ)⁻¹ * (1 / 2)) * (2 * ((A ^ 2 : ℕ) : ℝ))) +
            lam * (-(1 : ℝ) / 5) * (2 * ((A ^ 2 : ℕ) : ℝ)) := by ring
      _ = (1 - lam) - (lam * (2 * ((A ^ 2 : ℕ) : ℝ))) / 5 := by rw [hinv]; ring
  rw [hsimp] at hmul_nonneg
  linarith

end DualTwo


end SharpBell

end

end Papers.bell_setting_bound
