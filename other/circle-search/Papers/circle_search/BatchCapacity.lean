module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# BatchCapacity

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

/-!
# Multi-Round Ordered-Search Capacity (`BatchCapacity.lean`)

Standalone Lean 4.31.0 / Mathlib formalization of the general multi-round
ordered-search capacity lemma from:
  Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle"

This file defines:
1. The exact multi-round capacity function
     `F_r(d) = max { ∏_{j=1}^r (k_j + 1) | k_1 + ... + k_r ≤ d, k_j ≥ 0 }`
   together with its recurrence and exact balanced closed form.
2. A genuine adaptive search tree model `SearchTree` with variable batch sizes,
   arbitrary cut positions on a finite run, and answers comparing the hidden
   point to each cut, together with exact definitions of correctness, round
   count, and worst-case query cost.
3. The general lower bound (without assuming any partition bound): correct
   search on `m` cells in `r` rounds under worst-case budget `d` implies
   `m ≤ F_r(d)`.
4. An explicit attaining balanced subdivision strategy `subdivisionTree`
   showing conversely that `m ≤ F_r(d)` suffices (using strictly internal cuts),
   yielding the exact query-complexity equivalence.
-/

namespace BatchCapacity

/-! ## Elementary Finset Helpers -/

private lemma card_le_one_of_forall_eq {α : Type*} {s : Finset α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a = b) : s.card ≤ 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hs : s ⊆ {a} := by
      intro b hb
      rw [Finset.mem_singleton]
      exact h b hb a ha
    exact (Finset.card_le_card hs).trans (by simp)

private lemma exists_mem_eq_sup_nat {α : Type*}
    (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ a ∈ s, s.sup f = f a := by
  classical
  refine Finset.induction_on s ?_ ?_ hs
  · intro h
    simp at h
  · intro a t hat ih _
    rw [Finset.sup_insert]
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_insert_self a ∅, by simp⟩
    · rcases ih ht with ⟨b, hb, hbf⟩
      rw [hbf]
      by_cases hle : f a ≤ f b
      · exact ⟨b, Finset.mem_insert_of_mem hb, sup_eq_right.2 hle⟩
      · have hge : f b ≤ f a := by omega
        exact ⟨a, Finset.mem_insert_self a t, sup_eq_left.2 hge⟩

private lemma exists_min_nat {α : Type*}
    (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  classical
  refine Finset.induction_on s ?_ ?_ hs
  · intro h
    simp at h
  · intro a t hat ih _
    rcases t.eq_empty_or_nonempty with rfl | ht
    · refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
      intro b hb
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb
      subst hb
      exact le_rfl
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases hle : f a ≤ f m
      · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
        intro b hb
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hbt
        · exact le_rfl
        · exact le_trans hle (hmin b hbt)
      · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
        intro b hb
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hbt
        · omega
        · exact hmin b hbt

private lemma card_filter_mem_eq_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (t : Finset β) :
    (s.filter (fun x => f x ∈ t)).card = ∑ v ∈ t, (s.filter (fun x => f x = v)).card := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp
  · intro b u hbu ih
    rw [Finset.sum_insert hbu, ← ih]
    have hsplit : s.filter (fun x => f x ∈ insert b u) =
        s.filter (fun x => f x = b) ∪ s.filter (fun x => f x ∈ u) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      tauto
    have hdisj : Disjoint (s.filter (fun x => f x = b)) (s.filter (fun x => f x ∈ u)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact hbu (hx₁.2 ▸ hx₂.2)
    rw [hsplit, Finset.card_union_of_disjoint hdisj]

private lemma card_eq_sum_card_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) :
    s.card = ∑ v ∈ s.image f, (s.filter (fun x => f x = v)).card := by
  have hfilt : s.filter (fun x => f x ∈ s.image f) = s := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, and_iff_left_iff_imp]
    intro hx
    exact ⟨x, hx, rfl⟩
  have h := card_filter_mem_eq_sum s f (s.image f)
  rw [hfilt] at h
  exact h

private lemma nat_div_mod_unique {r d q rem : ℕ} (hrem : rem < r) (heq : r * q + rem = d) :
    d / r = q ∧ d % r = rem := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by omega)
  have hdm : r * (d / r) + d % r = d := Nat.div_add_mod d r
  have hmod : d % r < r := Nat.mod_lt d hr
  have hq : d / r = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : r * (d / r + 1) ≤ r * q := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · have h1 : r * (q + 1) ≤ r * (d / r) := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
  refine ⟨hq, ?_⟩
  rw [hq] at hdm
  omega

/-! ## Section 1: The Multi-Round Capacity Function `F_r(d)` -/

/-- Valid `r`-round batch-size tuples summing to at most `d`. -/
def validBatches (r d : ℕ) : Finset (Fin r → Fin (d + 1)) :=
  Finset.univ.filter (fun k => ∑ j : Fin r, (k j).val ≤ d)

/-- The paper's exact capacity function:
`F_r(d) = max_{k_1 + ... + k_r ≤ d, k_j ≥ 0} ∏_{j=1}^r (k_j + 1)`. -/
def capacity (r d : ℕ) : ℕ :=
  (validBatches r d).sup (fun k => ∏ j : Fin r, ((k j).val + 1))

/-- Explicit balanced closed form `(⌊d/r⌋ + 2)^(d mod r) * (⌊d/r⌋ + 1)^(r - d mod r)`. -/
def balancedFormula (r d : ℕ) : ℕ :=
  (d / r + 2) ^ (d % r) * (d / r + 1) ^ (r - d % r)

lemma validBatches_nonempty (r d : ℕ) : (validBatches r d).Nonempty := by
  refine ⟨fun _ => ⟨0, Nat.succ_pos d⟩, ?_⟩
  simp [validBatches]

theorem prod_le_capacity {r d : ℕ} (k : Fin r → ℕ) (hk : ∑ j : Fin r, k j ≤ d) :
    ∏ j : Fin r, (k j + 1) ≤ capacity r d := by
  have hlt : ∀ j : Fin r, k j < d + 1 := by
    intro j
    have hle : k j ≤ ∑ i : Fin r, k i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ j)
    omega
  let k' : Fin r → Fin (d + 1) := fun j => ⟨k j, hlt j⟩
  have hmem : k' ∈ validBatches r d := by
    simp only [validBatches, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk
  exact Finset.le_sup (f := fun f : Fin r → Fin (d + 1) => ∏ j : Fin r, ((f j).val + 1)) hmem

theorem exists_attaining_batches (r d : ℕ) :
    ∃ k : Fin r → ℕ, (∑ j : Fin r, k j ≤ d) ∧ ∏ j : Fin r, (k j + 1) = capacity r d := by
  rcases exists_mem_eq_sup_nat (validBatches r d) (validBatches_nonempty r d)
      (fun f => ∏ j : Fin r, ((f j).val + 1)) with ⟨k', hk', heq⟩
  simp only [validBatches, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
  exact ⟨fun j => (k' j).val, hk', heq.symm⟩

theorem capacity_zero_left (d : ℕ) : capacity 0 d = 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    simp
  · have h := prod_le_capacity (r := 0) (d := d) Fin.elim0 (by simp)
    simpa using h

theorem capacity_pos (r d : ℕ) : 1 ≤ capacity r d := by
  have h := prod_le_capacity (r := r) (d := d) (fun _ => 0) (by simp)
  simpa using h

theorem capacity_mono_budget {r d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    capacity r d₁ ≤ capacity r d₂ := by
  rcases exists_attaining_batches r d₁ with ⟨k, hsum, hprod⟩
  rw [← hprod]
  exact prod_le_capacity k (le_trans hsum hd)

theorem mul_capacity_le_capacity_succ {r d k : ℕ} (hk : k ≤ d) :
    (k + 1) * capacity r (d - k) ≤ capacity (r + 1) d := by
  rcases exists_attaining_batches r (d - k) with ⟨ks, hsum, hprod⟩
  rw [← hprod]
  have hsum' : ∑ j : Fin (r + 1), Fin.cons k ks j ≤ d := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  have hprod' : ∏ j : Fin (r + 1), (Fin.cons k ks j + 1) =
      (k + 1) * ∏ j : Fin r, (ks j + 1) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← hprod']
  exact prod_le_capacity (Fin.cons k ks) hsum'

theorem capacity_le_capacity_succ (r d : ℕ) : capacity r d ≤ capacity (r + 1) d := by
  have h := mul_capacity_le_capacity_succ (r := r) (d := d) (k := 0) (Nat.zero_le d)
  simpa using h

theorem capacity_mono_rounds {r₁ r₂ d : ℕ} (hr : r₁ ≤ r₂) :
    capacity r₁ d ≤ capacity r₂ d := by
  induction hr with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (capacity_le_capacity_succ _ d)

theorem capacity_succ_eq_sup (r d : ℕ) :
    capacity (r + 1) d = (Finset.range (d + 1)).sup (fun k => (k + 1) * capacity r (d - k)) := by
  apply le_antisymm
  · rcases exists_attaining_batches (r + 1) d with ⟨ks, hsum, hprod⟩
    rw [← hprod, Fin.prod_univ_succ]
    rw [Fin.sum_univ_succ] at hsum
    have hrest : ∑ j : Fin r, ks j.succ ≤ d - ks 0 := by omega
    have hcap : ∏ j : Fin r, (ks j.succ + 1) ≤ capacity r (d - ks 0) :=
      prod_le_capacity (fun j => ks j.succ) hrest
    have hmul : (ks 0 + 1) * ∏ j : Fin r, (ks j.succ + 1) ≤
        (ks 0 + 1) * capacity r (d - ks 0) :=
      Nat.mul_le_mul_left (ks 0 + 1) hcap
    have hmem : ks 0 ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range]
      omega
    exact le_trans hmul (Finset.le_sup (f := fun k => (k + 1) * capacity r (d - k)) hmem)
  · apply Finset.sup_le
    intro k hk
    rw [Finset.mem_range] at hk
    exact mul_capacity_le_capacity_succ (by omega)

private lemma balancedFormula_le_capacity {r d : ℕ} (hr : 1 ≤ r) :
    balancedFormula r d ≤ capacity r d := by
  have hrpos : 0 < r := by omega
  have hmod : d % r < r := Nat.mod_lt d hrpos
  let k : Fin r → ℕ := fun j => if j.val < d % r then d / r + 1 else d / r
  let S : Finset (Fin r) := Finset.univ.filter (fun j => j.val < d % r)
  let T : Finset (Fin r) := Finset.univ.filter (fun j => ¬(j.val < d % r))
  have hST : S ∪ T = Finset.univ := by
    ext j
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => em (j.val < d % r)⟩
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [S, T, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hScard : S.card = d % r := by
    have himg : S.image Fin.val = Finset.range (d % r) := by
      ext x
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hx
        exact ⟨⟨x, lt_trans hx hmod⟩, hx, rfl⟩
    rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Finset.card_range]
  have hTcard : T.card = r - d % r := by
    have htot : S.card + T.card = r := by
      rw [← Finset.card_union_of_disjoint hdisj, hST, Finset.card_univ, Fintype.card_fin]
    omega
  have hsum : ∑ j : Fin r, k j = d := by
    rw [← hST, Finset.sum_union hdisj]
    have hS : ∑ j ∈ S, k j = ∑ _j ∈ S, (d / r + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [S, Finset.mem_filter] at hj
      simp [k, hj.2]
    have hT : ∑ j ∈ T, k j = ∑ _j ∈ T, (d / r) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [T, Finset.mem_filter] at hj
      simp [k, hj.2]
    rw [hS, hT, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hScard, hTcard]
    calc d % r * (d / r + 1) + (r - d % r) * (d / r)
        = d % r * (d / r) + d % r + (r - d % r) * (d / r) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (d % r + (r - d % r)) * (d / r) + d % r := by
          rw [Nat.add_mul]
          omega
      _ = r * (d / r) + d % r := by rw [Nat.add_sub_of_le (le_of_lt hmod)]
      _ = d := Nat.div_add_mod d r
  have hprod : ∏ j : Fin r, (k j + 1) = balancedFormula r d := by
    rw [← hST, Finset.prod_union hdisj]
    have hS : ∏ j ∈ S, (k j + 1) = ∏ _j ∈ S, (d / r + 2) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [S, Finset.mem_filter] at hj
      simp [k, hj.2]
    have hT : ∏ j ∈ T, (k j + 1) = ∏ _j ∈ T, (d / r + 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [T, Finset.mem_filter] at hj
      simp [k, hj.2]
    rw [hS, hT, Finset.prod_const, Finset.prod_const, hScard, hTcard]
    rfl
  rw [← hprod]
  exact prod_le_capacity k (le_of_eq hsum)

private lemma prod_le_balancedFormula_eq (r d : ℕ) (hr : 1 ≤ r) :
    ∀ E : ℕ, ∀ k : Fin r → ℕ,
      (∑ j : Fin r, k j = d) →
      (∑ j : Fin r, k j * k j ≤ E) →
      ∏ j : Fin r, (k j + 1) ≤ balancedFormula r d := by
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro k hsum hE
    by_cases hbal : ∀ i j : Fin r, k i ≤ k j + 1
    · have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      rcases exists_min_nat (Finset.univ : Finset (Fin r)) huniv_ne k with ⟨j₀, _, hmin⟩
      let m := k j₀
      have hrange : ∀ l : Fin r, k l = m ∨ k l = m + 1 := by
        intro l
        have hlo : m ≤ k l := hmin l (Finset.mem_univ l)
        have hhi : k l ≤ m + 1 := hbal l j₀
        omega
      let S : Finset (Fin r) := Finset.univ.filter (fun l => k l = m + 1)
      let T : Finset (Fin r) := Finset.univ.filter (fun l => k l = m)
      have hST : S ∪ T = Finset.univ := by
        ext l
        simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        rcases hrange l with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro l h1 h2
        simp only [S, T, Finset.mem_filter] at h1 h2
        omega
      have hj₀T : j₀ ∈ T := by
        simp [T, m]
      have hTpos : 1 ≤ T.card := Finset.card_pos.2 ⟨j₀, hj₀T⟩
      have htot : S.card + T.card = r := by
        rw [← Finset.card_union_of_disjoint hdisj, hST, Finset.card_univ, Fintype.card_fin]
      have hSlt : S.card < r := by omega
      have hsum_eq : r * m + S.card = d := by
        have hs' : ∑ l : Fin r, k l = S.card * (m + 1) + T.card * m := by
          rw [← hST, Finset.sum_union hdisj]
          have hS : ∑ l ∈ S, k l = ∑ _l ∈ S, (m + 1) := by
            apply Finset.sum_congr rfl
            intro l hl
            simp only [S, Finset.mem_filter] at hl
            exact hl.2
          have hT : ∑ l ∈ T, k l = ∑ _l ∈ T, m := by
            apply Finset.sum_congr rfl
            intro l hl
            simp only [T, Finset.mem_filter] at hl
            exact hl.2
          rw [hS, hT, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        calc r * m + S.card
            = (S.card + T.card) * m + S.card := by rw [htot]
          _ = S.card * (m + 1) + T.card * m := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
              omega
          _ = ∑ l : Fin r, k l := hs'.symm
          _ = d := hsum
      have ⟨hq, hrem⟩ := nat_div_mod_unique hSlt hsum_eq
      have hTcard : T.card = r - d % r := by omega
      have hprod : ∏ l : Fin r, (k l + 1) = balancedFormula r d := by
        rw [← hST, Finset.prod_union hdisj]
        have hS : ∏ l ∈ S, (k l + 1) = ∏ _l ∈ S, (m + 2) := by
          apply Finset.prod_congr rfl
          intro l hl
          simp only [S, Finset.mem_filter] at hl
          omega
        have hT : ∏ l ∈ T, (k l + 1) = ∏ _l ∈ T, (m + 1) := by
          apply Finset.prod_congr rfl
          intro l hl
          simp only [T, Finset.mem_filter] at hl
          omega
        rw [hS, hT, Finset.prod_const, Finset.prod_const, hTcard, ← hrem, ← hq]
        rfl
      exact le_of_eq hprod
    · push Not at hbal
      rcases hbal with ⟨i, j, hij⟩
      have hne : i ≠ j := by
        intro h
        subst h
        omega
      obtain ⟨b, hb⟩ : ∃ b, k i = b + 1 := ⟨k i - 1, by omega⟩
      have hjb : k j < b := by omega
      let k' : Fin r → ℕ := fun l =>
        if l = i then b else if l = j then k j + 1 else k l
      let U : Finset (Fin r) := (Finset.univ.erase i).erase j
      have hi : i ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i
      have hj : j ∈ (Finset.univ : Finset (Fin r)).erase i :=
        Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ j⟩
      have hi_not : i ∉ (Finset.univ : Finset (Fin r)).erase i := by simp
      have hj_not : j ∉ U := by simp [U]
      have hsum_split : ∀ f : Fin r → ℕ, ∑ l : Fin r, f l = f i + (f j + ∑ l ∈ U, f l) := by
        intro f
        rw [← Finset.insert_erase hi, Finset.sum_insert hi_not,
            ← Finset.insert_erase hj, Finset.sum_insert hj_not]
      have hprod_split : ∀ f : Fin r → ℕ, ∏ l : Fin r, f l = f i * (f j * ∏ l ∈ U, f l) := by
        intro f
        rw [← Finset.insert_erase hi, Finset.prod_insert hi_not,
            ← Finset.insert_erase hj, Finset.prod_insert hj_not]
      have hUeq : ∀ l ∈ U, k' l = k l := by
        intro l hl
        simp only [U, Finset.mem_erase] at hl
        simp [k', hl.1, hl.2.1]
      have hsum' : ∑ l : Fin r, k' l = d := by
        rw [hsum_split k', ← hsum, hsum_split k]
        have hUsum : ∑ l ∈ U, k' l = ∑ l ∈ U, k l :=
          Finset.sum_congr rfl (fun l hl => hUeq l hl)
        rw [hUsum]
        simp only [k', ↓reduceIte, hne.symm]
        omega
      have hElt : ∑ l : Fin r, k' l * k' l < ∑ l : Fin r, k l * k l := by
        rw [hsum_split (fun l => k' l * k' l), hsum_split (fun l => k l * k l)]
        have hUsq : ∑ l ∈ U, k' l * k' l = ∑ l ∈ U, k l * k l := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [hUeq l hl]
        rw [hUsq]
        simp only [k', ↓reduceIte, hne.symm, hb]
        nlinarith
      have hprod_le : ∏ l : Fin r, (k l + 1) ≤ ∏ l : Fin r, (k' l + 1) := by
        rw [hprod_split (fun l => k l + 1), hprod_split (fun l => k' l + 1)]
        have hUprod : ∏ l ∈ U, (k' l + 1) = ∏ l ∈ U, (k l + 1) := by
          apply Finset.prod_congr rfl
          intro l hl
          rw [hUeq l hl]
        rw [hUprod]
        simp only [k', ↓reduceIte, hne.symm, hb]
        have h2 : (b + 1 + 1) * (k j + 1) ≤ (b + 1) * (k j + 1 + 1) := by nlinarith
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ h2
      exact le_trans hprod_le (ih _ (lt_of_lt_of_le hElt hE) k' hsum' le_rfl)

theorem capacity_eq_balancedFormula {r d : ℕ} (hr : 1 ≤ r) :
    capacity r d = balancedFormula r d := by
  apply le_antisymm
  · rcases exists_attaining_batches r d with ⟨k, hsum, hprod⟩
    rw [← hprod]
    let z : Fin r := ⟨0, by omega⟩
    let k' : Fin r → ℕ := fun j => if j = z then k z + (d - ∑ i : Fin r, k i) else k j
    have hz : z ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ z
    have hz_not : z ∉ (Finset.univ : Finset (Fin r)).erase z := by simp
    have hsum' : ∑ j : Fin r, k' j = d := by
      rw [← Finset.insert_erase hz, Finset.sum_insert hz_not]
      have hrest : ∑ j ∈ Finset.univ.erase z, k' j = ∑ j ∈ Finset.univ.erase z, k j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_erase] at hj
        simp [k', hj.1]
      rw [hrest]
      have horig : ∑ j : Fin r, k j = k z + ∑ j ∈ Finset.univ.erase z, k j := by
        calc ∑ j : Fin r, k j
            = ∑ j ∈ insert z (Finset.univ.erase z), k j := by rw [Finset.insert_erase hz]
          _ = k z + ∑ j ∈ Finset.univ.erase z, k j := Finset.sum_insert hz_not
      simp only [k', ↓reduceIte]
      omega
    have hprod_le : ∏ j : Fin r, (k j + 1) ≤ ∏ j : Fin r, (k' j + 1) := by
      apply Finset.prod_le_prod
      intro j _
      by_cases hj : j = z
      · subst hj
        simp [k']
      · simp [k', hj]
    exact le_trans hprod_le (prod_le_balancedFormula_eq r d hr _ k' hsum' le_rfl)
  · exact balancedFormula_le_capacity hr

theorem capacity_succ_balanced (r d : ℕ) :
    capacity (r + 1) d = (d / (r + 1) + 1) * capacity r (d - d / (r + 1)) := by
  cases r with
  | zero =>
    rw [capacity_eq_balancedFormula (by omega : 1 ≤ 1), capacity_zero_left]
    have hmod1 : d % 1 = 0 := by
      have h := Nat.mod_lt d (by omega : 0 < 1)
      omega
    simp [balancedFormula, hmod1]
  | succ r' =>
    rw [capacity_eq_balancedFormula (by omega : 1 ≤ r' + 2),
        capacity_eq_balancedFormula (by omega : 1 ≤ r' + 1)]
    let q := d / (r' + 2)
    let rem := d % (r' + 2)
    have hdm : (r' + 2) * q + rem = d := Nat.div_add_mod d (r' + 2)
    have hrem_lt : rem < r' + 2 := Nat.mod_lt d (by omega)
    have hsub : (r' + 1) * q + rem = d - q := by
      have hmul : (r' + 2) * q = (r' + 1) * q + q := by ring
      have hdm' : d = ((r' + 1) * q + rem) + q := by
        calc d = (r' + 2) * q + rem := hdm.symm
          _ = ((r' + 1) * q + q) + rem := by rw [hmul]
          _ = ((r' + 1) * q + rem) + q := by ring
      calc (r' + 1) * q + rem
          = (((r' + 1) * q + rem) + q) - q := (Nat.add_sub_cancel ((r' + 1) * q + rem) q).symm
        _ = d - q := by rw [← hdm']
    by_cases hlt : rem < r' + 1
    · have ⟨hq', hrem'⟩ := nat_div_mod_unique hlt hsub
      unfold balancedFormula
      change (q + 2) ^ rem * (q + 1) ^ (r' + 2 - rem) =
          (q + 1) * (((d - q) / (r' + 1) + 2) ^ ((d - q) % (r' + 1)) *
            ((d - q) / (r' + 1) + 1) ^ (r' + 1 - (d - q) % (r' + 1)))
      rw [hq', hrem']
      have hexp : r' + 2 - rem = (r' + 1 - rem) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · have hremeq : rem = r' + 1 := by omega
      have hsub' : (r' + 1) * (q + 1) + 0 = d - q := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have ⟨hq', hrem'⟩ := nat_div_mod_unique (by omega : 0 < r' + 1) hsub'
      unfold balancedFormula
      change (q + 2) ^ rem * (q + 1) ^ (r' + 2 - rem) =
          (q + 1) * (((d - q) / (r' + 1) + 2) ^ ((d - q) % (r' + 1)) *
            ((d - q) / (r' + 1) + 1) ^ (r' + 1 - (d - q) % (r' + 1)))
      rw [hq', hrem', hremeq]
      have h1 : r' + 2 - (r' + 1) = 1 := by omega
      have h2 : r' + 1 - 0 = r' + 1 := by omega
      rw [h1, h2]
      simp only [pow_zero, pow_one, one_mul]
      have hq2 : q + 1 + 1 = q + 2 := rfl
      rw [hq2]
      exact mul_comm _ _

/-! ## Section 2: Genuine Adaptive Multi-Round Cut-Search Model -/

/-- A genuine adaptive multi-round search tree with variable batch sizes:
at each internal node, the strategy chooses an arbitrary batch size `k : ℕ`,
arbitrary cut positions `cuts : Fin k → ℕ`, and an adaptive continuation `next`
depending on the full vector of comparison answers `fun i => decide (x < cuts i)`. -/
inductive SearchTree : Type
  | leaf (guess : ℕ) : SearchTree
  | batch (k : ℕ) (cuts : Fin k → ℕ) (next : (Fin k → Bool) → SearchTree) : SearchTree

/-- Answer vector for hidden point `x` against a batch of `k` cut positions. -/
def answerBatch {k : ℕ} (cuts : Fin k → ℕ) (x : ℕ) : Fin k → Bool :=
  fun i => decide (x < cuts i)

/-- Output produced by `t` on hidden point `x`. -/
def eval : SearchTree → ℕ → ℕ
  | .leaf g, _ => g
  | .batch _ cuts next, x => eval (next (answerBatch cuts x)) x

/-- Number of rounds taken by `t` on hidden point `x`. -/
def roundsOn : SearchTree → ℕ → ℕ
  | .leaf _, _ => 0
  | .batch _ cuts next, x => 1 + roundsOn (next (answerBatch cuts x)) x

/-- Total number of questions asked by `t` along the branch taken by `x`. -/
def costOn : SearchTree → ℕ → ℕ
  | .leaf _, _ => 0
  | .batch k cuts next, x => k + costOn (next (answerBatch cuts x)) x

/-- Syntactic worst-case number of rounds over all branches of `t`. -/
def treeRounds : SearchTree → ℕ
  | .leaf _ => 0
  | .batch _ _ next => 1 + Finset.univ.sup (fun v => treeRounds (next v))

/-- Syntactic worst-case total query cost over all branches of `t`. -/
def treeCost : SearchTree → ℕ
  | .leaf _ => 0
  | .batch k _ next => k + Finset.univ.sup (fun v => treeCost (next v))

/-- Correctness on an arbitrary finite set `S` of hidden cell indices. -/
def CorrectOn (S : Finset ℕ) (t : SearchTree) : Prop :=
  ∀ x ∈ S, eval t x = x

/-- Correctness on the finite run `{0, 1, ..., m - 1}` of `m` cells. -/
def Correct (m : ℕ) (t : SearchTree) : Prop :=
  ∀ x : Fin m, eval t x.val = x.val

/-- Every cut queried anywhere in `t` is strictly internal to `(lo, hi)`. -/
def AllCutsIn (lo hi : ℕ) : SearchTree → Prop
  | .leaf _ => True
  | .batch _ cuts next =>
      (∀ i, lo < cuts i ∧ cuts i < hi) ∧ ∀ v, AllCutsIn lo hi (next v)

lemma roundsOn_le_treeRounds (t : SearchTree) (x : ℕ) :
    roundsOn t x ≤ treeRounds t := by
  induction t with
  | leaf g => simp [roundsOn, treeRounds]
  | batch k cuts next ih =>
    simp only [roundsOn, treeRounds]
    have hle : roundsOn (next (answerBatch cuts x)) x ≤
        Finset.univ.sup (fun v => treeRounds (next v)) :=
      le_trans (ih (answerBatch cuts x))
        (Finset.le_sup (f := fun v => treeRounds (next v)) (Finset.mem_univ _))
    omega

lemma costOn_le_treeCost (t : SearchTree) (x : ℕ) :
    costOn t x ≤ treeCost t := by
  induction t with
  | leaf g => simp [costOn, treeCost]
  | batch k cuts next ih =>
    simp only [costOn, treeCost]
    have hle : costOn (next (answerBatch cuts x)) x ≤
        Finset.univ.sup (fun v => treeCost (next v)) :=
      le_trans (ih (answerBatch cuts x))
        (Finset.le_sup (f := fun v => treeCost (next v)) (Finset.mem_univ _))
    omega

lemma allCutsIn_mono {lo₁ lo₂ hi₁ hi₂ : ℕ} (hlo : lo₁ ≤ lo₂) (hhi : hi₂ ≤ hi₁)
    {t : SearchTree} (ht : AllCutsIn lo₂ hi₂ t) : AllCutsIn lo₁ hi₁ t := by
  induction t with
  | leaf g => trivial
  | batch k cuts next ih =>
    rcases ht with ⟨hcuts, hnext⟩
    refine ⟨?_, ?_⟩
    · intro i
      have hi := hcuts i
      omega
    · intro v
      exact ih v (hnext v)

/-! ### Key Geometric Partition Lemma (Proved from First Principles) -/

/-- A batch of `k` arbitrary cut positions on `ℕ` induces at most `k + 1`
distinct answer vectors on any finite set `S : Finset ℕ`. -/
theorem card_image_answerBatch_le (S : Finset ℕ) :
    ∀ (k : ℕ) (cuts : Fin k → ℕ), (S.image (answerBatch cuts)).card ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro cuts
    apply card_le_one_of_forall_eq
    intro v₁ _ v₂ _
    funext i
    exact i.elim0
  | succ k ih =>
    intro cuts
    let c := cuts 0
    let cuts' : Fin k → ℕ := fun i => cuts i.succ
    let pairOf : (Fin (k + 1) → Bool) → Bool × (Fin k → Bool) :=
      fun v => (v 0, fun i => v i.succ)
    have hpair_inj : Function.Injective pairOf := by
      intro v₁ v₂ h
      have h0 : v₁ 0 = v₂ 0 := congrArg Prod.fst h
      have hs : (fun i : Fin k => v₁ i.succ) = (fun i : Fin k => v₂ i.succ) := congrArg Prod.snd h
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h0
      · intro j
        exact congrFun hs j
    let B_true : Finset (Fin k → Bool) :=
      (S.filter (fun x => x < c)).image (answerBatch cuts')
    let B_false : Finset (Fin k → Bool) :=
      (S.filter (fun x => ¬(x < c))).image (answerBatch cuts')
    have hsplit : S.image (fun x => pairOf (answerBatch cuts x)) =
        B_true.image (Prod.mk true) ∪ B_false.image (Prod.mk false) := by
      ext ⟨b, v⟩
      cases b
      · constructor
        · intro h
          rw [Finset.mem_image] at h
          rcases h with ⟨x, hx, hxeq⟩
          have hdec : decide (x < c) = false := congrArg Prod.fst hxeq
          have hv : answerBatch cuts' x = v := congrArg Prod.snd hxeq
          have hnotlt : ¬(x < c) := decide_eq_false_iff_not.1 hdec
          apply Finset.mem_union_right
          rw [Finset.mem_image]
          refine ⟨v, ?_, rfl⟩
          rw [Finset.mem_image]
          exact ⟨x, Finset.mem_filter.2 ⟨hx, hnotlt⟩, hv⟩
        · intro h
          rw [Finset.mem_union] at h
          rcases h with h1 | h2
          · rw [Finset.mem_image] at h1
            rcases h1 with ⟨_, _, hbad⟩
            exact Bool.noConfusion (congrArg Prod.fst hbad)
          · rw [Finset.mem_image] at h2
            rcases h2 with ⟨w, hw, hwv⟩
            have hweq : w = v := congrArg Prod.snd hwv
            rw [Finset.mem_image] at hw
            rcases hw with ⟨x, hx, hxw⟩
            rw [Finset.mem_filter] at hx
            rw [Finset.mem_image]
            refine ⟨x, hx.1, ?_⟩
            apply Prod.ext
            · exact decide_eq_false_iff_not.2 hx.2
            · exact hxw.trans hweq
      · constructor
        · intro h
          rw [Finset.mem_image] at h
          rcases h with ⟨x, hx, hxeq⟩
          have hdec : decide (x < c) = true := congrArg Prod.fst hxeq
          have hv : answerBatch cuts' x = v := congrArg Prod.snd hxeq
          have hlt : x < c := decide_eq_true_iff.1 hdec
          apply Finset.mem_union_left
          rw [Finset.mem_image]
          refine ⟨v, ?_, rfl⟩
          rw [Finset.mem_image]
          exact ⟨x, Finset.mem_filter.2 ⟨hx, hlt⟩, hv⟩
        · intro h
          rw [Finset.mem_union] at h
          rcases h with h1 | h2
          · rw [Finset.mem_image] at h1
            rcases h1 with ⟨w, hw, hwv⟩
            have hweq : w = v := congrArg Prod.snd hwv
            rw [Finset.mem_image] at hw
            rcases hw with ⟨x, hx, hxw⟩
            rw [Finset.mem_filter] at hx
            rw [Finset.mem_image]
            refine ⟨x, hx.1, ?_⟩
            apply Prod.ext
            · exact decide_eq_true_iff.2 hx.2
            · exact hxw.trans hweq
          · rw [Finset.mem_image] at h2
            rcases h2 with ⟨_, _, hbad⟩
            exact Bool.noConfusion (congrArg Prod.fst hbad)
    have hdisj : Disjoint (B_true.image (Prod.mk true)) (B_false.image (Prod.mk false)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, hbad⟩
      exact Bool.noConfusion (congrArg Prod.fst hbad)
    have hcard_eq : (S.image (answerBatch cuts)).card = B_true.card + B_false.card := by
      calc (S.image (answerBatch cuts)).card
          = ((S.image (answerBatch cuts)).image pairOf).card :=
            (Finset.card_image_of_injective _ hpair_inj).symm
        _ = (S.image (fun x => pairOf (answerBatch cuts x))).card := by
            rw [Finset.image_image]
            rfl
        _ = (B_true.image (Prod.mk true) ∪ B_false.image (Prod.mk false)).card := by
            rw [hsplit]
        _ = (B_true.image (Prod.mk true)).card + (B_false.image (Prod.mk false)).card :=
            Finset.card_union_of_disjoint hdisj
        _ = B_true.card + B_false.card := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
                Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    have hunion_sub : B_true ∪ B_false ⊆ S.image (answerBatch cuts') := by
      intro v hv
      rw [Finset.mem_union] at hv
      rcases hv with h1 | h2
      · rw [Finset.mem_image] at h1
        rcases h1 with ⟨x, hx, rfl⟩
        rw [Finset.mem_filter] at hx
        exact Finset.mem_image.2 ⟨x, hx.1, rfl⟩
      · rw [Finset.mem_image] at h2
        rcases h2 with ⟨x, hx, rfl⟩
        rw [Finset.mem_filter] at hx
        exact Finset.mem_image.2 ⟨x, hx.1, rfl⟩
    have hinter_le : (B_true ∩ B_false).card ≤ 1 := by
      apply card_le_one_of_forall_eq
      intro v₁ hv₁ v₂ hv₂
      rw [Finset.mem_inter] at hv₁ hv₂
      rcases Finset.mem_image.1 hv₁.1 with ⟨x₁, hx₁, hxv₁⟩
      rcases Finset.mem_image.1 hv₁.2 with ⟨y₁, hy₁, hyv₁⟩
      rcases Finset.mem_image.1 hv₂.1 with ⟨x₂, hx₂, hxv₂⟩
      rcases Finset.mem_image.1 hv₂.2 with ⟨y₂, hy₂, hyv₂⟩
      rw [Finset.mem_filter] at hx₁ hy₁ hx₂ hy₂
      funext i
      by_cases hdc : cuts' i ≤ c
      · have hy₁not : ¬(y₁ < cuts' i) := by omega
        have hy₂not : ¬(y₂ < cuts' i) := by omega
        calc v₁ i = answerBatch cuts' y₁ i := (congrFun hyv₁ i).symm
          _ = false := decide_eq_false_iff_not.2 hy₁not
          _ = answerBatch cuts' y₂ i := (decide_eq_false_iff_not.2 hy₂not).symm
          _ = v₂ i := congrFun hyv₂ i
      · have hx₁lt : x₁ < cuts' i := by omega
        have hx₂lt : x₂ < cuts' i := by omega
        calc v₁ i = answerBatch cuts' x₁ i := (congrFun hxv₁ i).symm
          _ = true := decide_eq_true_iff.2 hx₁lt
          _ = answerBatch cuts' x₂ i := (decide_eq_true_iff.2 hx₂lt).symm
          _ = v₂ i := congrFun hxv₂ i
    have hinc := Finset.card_union_add_card_inter B_true B_false
    have hunion_le : (B_true ∪ B_false).card ≤ k + 1 :=
      le_trans (Finset.card_le_card hunion_sub) (ih cuts')
    omega

/-! ## Section 3: Multi-Round Ordered-Search Lower Bound -/

/-- General lower bound on any finite set `S ⊆ ℕ`:
any adaptive cut-search tree that identifies every `x ∈ S` in at most `r` rounds
and at most `d` questions per branch satisfies `S.card ≤ F_r(d)`. -/
theorem card_le_capacity_of_correct :
    ∀ (r d : ℕ) (S : Finset ℕ) (t : SearchTree),
      CorrectOn S t →
      (∀ x ∈ S, roundsOn t x ≤ r) →
      (∀ x ∈ S, costOn t x ≤ d) →
      S.card ≤ capacity r d := by
  intro r
  induction r with
  | zero =>
    intro d S t hcorr hrounds _
    rw [capacity_zero_left]
    apply card_le_one_of_forall_eq
    intro x hx y hy
    cases t with
    | leaf g =>
      have h1 : g = x := hcorr x hx
      have h2 : g = y := hcorr y hy
      omega
    | batch k cuts next =>
      have hrx := hrounds x hx
      simp [roundsOn] at hrx
  | succ r ih =>
    intro d S t hcorr hrounds hcost
    cases t with
    | leaf g =>
      have hle1 : S.card ≤ 1 := by
        apply card_le_one_of_forall_eq
        intro x hx y hy
        have h1 : g = x := hcorr x hx
        have h2 : g = y := hcorr y hy
        omega
      exact le_trans hle1 (capacity_pos (r + 1) d)
    | batch k cuts next =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · simp
      · have hkd : k ≤ d := by
          have hc0 := hcost x₀ hx₀
          simp only [costOn] at hc0
          omega
        let V := S.image (answerBatch cuts)
        have hVcard : V.card ≤ k + 1 := card_image_answerBatch_le S k cuts
        have hfiber : ∀ v ∈ V, (S.filter (fun x => answerBatch cuts x = v)).card ≤
            capacity r (d - k) := by
          intro v _
          let Sv := S.filter (fun x => answerBatch cuts x = v)
          apply ih (d - k) Sv (next v)
          · intro x hx
            rw [Finset.mem_filter] at hx
            have hcx := hcorr x hx.1
            simp only [eval] at hcx
            rwa [hx.2] at hcx
          · intro x hx
            rw [Finset.mem_filter] at hx
            have hrx := hrounds x hx.1
            simp only [roundsOn] at hrx
            rw [hx.2] at hrx
            omega
          · intro x hx
            rw [Finset.mem_filter] at hx
            have hcx := hcost x hx.1
            simp only [costOn] at hcx
            rw [hx.2] at hcx
            omega
        calc S.card
            = ∑ v ∈ V, (S.filter (fun x => answerBatch cuts x = v)).card :=
              card_eq_sum_card_fiber S (answerBatch cuts)
          _ ≤ ∑ _v ∈ V, capacity r (d - k) := Finset.sum_le_sum hfiber
          _ = V.card * capacity r (d - k) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (k + 1) * capacity r (d - k) := Nat.mul_le_mul_right _ hVcard
          _ ≤ capacity (r + 1) d := mul_capacity_le_capacity_succ hkd

/-- Lower bound for ordered search on `m` cells (`Fin m`) under semantic
per-input round and query budgets. -/
theorem lower_bound_ordered_search {m r d : ℕ} (t : SearchTree)
    (hcorr : Correct m t)
    (hrounds : ∀ x : Fin m, roundsOn t x.val ≤ r)
    (hcost : ∀ x : Fin m, costOn t x.val ≤ d) :
    m ≤ capacity r d := by
  have hcard : (Finset.range m).card = m := Finset.card_range m
  rw [← hcard]
  apply card_le_capacity_of_correct r d (Finset.range m) t
  · intro x hx
    rw [Finset.mem_range] at hx
    exact hcorr ⟨x, hx⟩
  · intro x hx
    rw [Finset.mem_range] at hx
    exact hrounds ⟨x, hx⟩
  · intro x hx
    rw [Finset.mem_range] at hx
    exact hcost ⟨x, hx⟩

/-- Lower bound under syntactic worst-case tree bounds `treeRounds` and `treeCost`. -/
theorem lower_bound_ordered_search_tree {m r d : ℕ} (t : SearchTree)
    (hcorr : Correct m t)
    (hrounds : treeRounds t ≤ r)
    (hcost : treeCost t ≤ d) :
    m ≤ capacity r d :=
  lower_bound_ordered_search t hcorr
    (fun x => le_trans (roundsOn_le_treeRounds t x.val) hrounds)
    (fun x => le_trans (costOn_le_treeCost t x.val) hcost)

/-! ## Section 4: Attaining Balanced Subdivision Strategy (Upper Bound) -/

/-- Endpoint `j` when dividing the run `[lo, lo + m)` into `p` nearly equal pieces. -/
def subBound (lo m p j : ℕ) : ℕ :=
  lo + j * (m / p) + min j (m % p)

/-- Number of `false` answers in a batch answer vector `v : Fin k → Bool`. -/
def countFalse {k : ℕ} (v : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => v i = false)).card

/-- Explicit balanced-subdivision strategy on the run `[lo, lo + m)` using
at most `r` rounds and worst-case budget `d`. Every queried cut is strictly
internal to `(lo, lo + m)`. -/
def subdivisionTree : ℕ → ℕ → ℕ → ℕ → SearchTree
  | 0, _, lo, _ => .leaf lo
  | r + 1, d, lo, m =>
      if m ≤ 1 then
        .leaf lo
      else
        let k := min (d / (r + 1)) (m - 1)
        let cuts : Fin k → ℕ := fun i => subBound lo m (k + 1) (i.val + 1)
        .batch k cuts (fun v =>
          let j := countFalse v
          let lo' := subBound lo m (k + 1) j
          let hi' := subBound lo m (k + 1) (j + 1)
          subdivisionTree r (d - k) lo' (hi' - lo'))

private lemma subBound_zero (lo m p : ℕ) : subBound lo m p 0 = lo := by
  simp [subBound]

private lemma subBound_self {lo m p : ℕ} (hp : 1 ≤ p) : subBound lo m p p = lo + m := by
  unfold subBound
  have hmod : m % p < p := Nat.mod_lt m (by omega)
  have hmin : min p (m % p) = m % p := min_eq_right (le_of_lt hmod)
  have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
  rw [hmin]
  omega

private lemma subBound_mono {lo m p j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    subBound lo m p j₁ ≤ subBound lo m p j₂ := by
  unfold subBound
  have h1 : j₁ * (m / p) ≤ j₂ * (m / p) := Nat.mul_le_mul_right (m / p) h
  have h2 : min j₁ (m % p) ≤ min j₂ (m % p) := min_le_min_right (m % p) h
  omega

private lemma subBound_strict_step {lo m p j : ℕ} (hp : 1 ≤ p) (hm : p ≤ m) :
    subBound lo m p j + 1 ≤ subBound lo m p (j + 1) := by
  unfold subBound
  have hq : 1 ≤ m / p := by
    have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
    have hmod : m % p < p := Nat.mod_lt m (by omega)
    cases hq0 : m / p with
    | zero =>
      rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
      omega
    | succ q' =>
      exact Nat.succ_pos q'
  have hmul : (j + 1) * (m / p) = j * (m / p) + m / p := by
    rw [Nat.add_mul, Nat.one_mul]
  have hmin : min j (m % p) ≤ min (j + 1) (m % p) :=
    min_le_min_right (m % p) (Nat.le_succ j)
  omega

private lemma subBound_step_le {lo m p j cap : ℕ} (hj : j < p) (hm : m ≤ p * cap) :
    subBound lo m p (j + 1) - subBound lo m p j ≤ cap := by
  unfold subBound
  have hp : 0 < p := by omega
  have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
  have hmul : (j + 1) * (m / p) = j * (m / p) + m / p := by
    rw [Nat.add_mul, Nat.one_mul]
  have hqle : m / p ≤ cap := by
    by_contra hgt
    have h1 : p * (cap + 1) ≤ p * (m / p) := Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  by_cases hrem : j < m % p
  · have hmin1 : min (j + 1) (m % p) = j + 1 := min_eq_left (by omega)
    have hmin0 : min j (m % p) = j := min_eq_left (by omega)
    have hqlt : m / p < cap := by
      by_contra hge
      have h1 : p * cap ≤ p * (m / p) := Nat.mul_le_mul_left p (by omega)
      omega
    rw [hmul, hmin1, hmin0]
    omega
  · have hmin1 : min (j + 1) (m % p) = m % p := min_eq_right (by omega)
    have hmin0 : min j (m % p) = m % p := min_eq_right (by omega)
    rw [hmul, hmin1, hmin0]
    omega

private lemma countFalse_le {k : ℕ} (v : Fin k → Bool) : countFalse v ≤ k := by
  unfold countFalse
  calc (Finset.univ.filter (fun i : Fin k => v i = false)).card
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by rw [Finset.card_univ, Fintype.card_fin]

private lemma countFalse_locates {lo m k x : ℕ} (hlo : lo ≤ x) (hhi : x < lo + m) :
    let cuts : Fin k → ℕ := fun i => subBound lo m (k + 1) (i.val + 1)
    let j := countFalse (answerBatch cuts x)
    subBound lo m (k + 1) j ≤ x ∧ x < subBound lo m (k + 1) (j + 1) := by
  intro cuts j
  let F : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => answerBatch cuts x i = false)
  have hjdef : j = F.card := rfl
  have hjk : j ≤ k := countFalse_le (answerBatch cuts x)
  have hleft_cut : ∀ i : Fin k, i.val < j → cuts i ≤ x := by
    intro i hij
    by_contra hnot
    have hxlt : x < cuts i := by omega
    have hsub : F.image Fin.val ⊆ Finset.range i.val := by
      intro t ht
      rw [Finset.mem_image] at ht
      rcases ht with ⟨l, hl, rfl⟩
      rw [Finset.mem_range]
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hnotlt : ¬(x < cuts l) := decide_eq_false_iff_not.1 hl
      by_contra hge
      have hcut_le : cuts i ≤ cuts l := subBound_mono (by omega)
      omega
    have hle : j ≤ i.val := by
      calc j = F.card := hjdef
        _ = (F.image Fin.val).card := (Finset.card_image_of_injective F Fin.val_injective).symm
        _ ≤ (Finset.range i.val).card := Finset.card_le_card hsub
        _ = i.val := Finset.card_range i.val
    omega
  have hright_cut : ∀ i : Fin k, j ≤ i.val → x < cuts i := by
    intro i hij
    by_contra hnot
    have hcle : cuts i ≤ x := by omega
    have hsub : Finset.range (i.val + 1) ⊆ F.image Fin.val := by
      intro t ht
      rw [Finset.mem_range] at ht
      have htk : t < k := by omega
      rw [Finset.mem_image]
      refine ⟨⟨t, htk⟩, ?_, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcut_le : cuts ⟨t, htk⟩ ≤ cuts i := subBound_mono (show t + 1 ≤ i.val + 1 by omega)
      exact decide_eq_false_iff_not.2 (by omega)
    have hge : i.val + 1 ≤ j := by
      calc i.val + 1 = (Finset.range (i.val + 1)).card := (Finset.card_range _).symm
        _ ≤ (F.image Fin.val).card := Finset.card_le_card hsub
        _ = F.card := Finset.card_image_of_injective F Fin.val_injective
        _ = j := hjdef.symm
    omega
  constructor
  · cases hj0 : j with
    | zero =>
      rw [subBound_zero]
      exact hlo
    | succ j' =>
      have hj'k : j' < k := by omega
      have h := hleft_cut ⟨j', hj'k⟩ (show j' < j by omega)
      exact h
  · by_cases hjeq : j = k
    · rw [hjeq, subBound_self (by omega : 1 ≤ k + 1)]
      exact hhi
    · have hjk' : j < k := by omega
      have h := hright_cut ⟨j, hjk'⟩ le_rfl
      simpa [cuts] using h

theorem subdivisionTree_treeRounds_le :
    ∀ (r d lo m : ℕ), treeRounds (subdivisionTree r d lo m) ≤ r := by
  intro r
  induction r with
  | zero =>
    intro d lo m
    simp [subdivisionTree, treeRounds]
  | succ r ih =>
    intro d lo m
    simp only [subdivisionTree]
    split_ifs with hm
    · simp [treeRounds]
    · simp only [treeRounds]
      let k := min (d / (r + 1)) (m - 1)
      have hsup : Finset.univ.sup (fun v : Fin k → Bool =>
          treeRounds (subdivisionTree r (d - k)
            (subBound lo m (k + 1) (countFalse v))
            (subBound lo m (k + 1) (countFalse v + 1) -
              subBound lo m (k + 1) (countFalse v)))) ≤ r := by
        apply Finset.sup_le
        intro v _
        exact ih _ _ _
      change 1 + Finset.univ.sup (fun v : Fin k → Bool =>
          treeRounds (subdivisionTree r (d - k)
            (subBound lo m (k + 1) (countFalse v))
            (subBound lo m (k + 1) (countFalse v + 1) -
              subBound lo m (k + 1) (countFalse v)))) ≤ r + 1
      omega

theorem subdivisionTree_treeCost_le :
    ∀ (r d lo m : ℕ), treeCost (subdivisionTree r d lo m) ≤ d := by
  intro r
  induction r with
  | zero =>
    intro d lo m
    simp [subdivisionTree, treeCost]
  | succ r ih =>
    intro d lo m
    simp only [subdivisionTree]
    split_ifs with hm
    · simp [treeCost]
    · simp only [treeCost]
      let k := min (d / (r + 1)) (m - 1)
      have hkd : k ≤ d := le_trans (min_le_left _ _) (Nat.div_le_self d (r + 1))
      have hadd : k + (d - k) = d := Nat.add_sub_of_le hkd
      have hsup : Finset.univ.sup (fun v : Fin k → Bool =>
          treeCost (subdivisionTree r (d - k)
            (subBound lo m (k + 1) (countFalse v))
            (subBound lo m (k + 1) (countFalse v + 1) -
              subBound lo m (k + 1) (countFalse v)))) ≤ d - k := by
        apply Finset.sup_le
        intro v _
        exact ih _ _ _
      change k + Finset.univ.sup (fun v : Fin k → Bool =>
          treeCost (subdivisionTree r (d - k)
            (subBound lo m (k + 1) (countFalse v))
            (subBound lo m (k + 1) (countFalse v + 1) -
              subBound lo m (k + 1) (countFalse v)))) ≤ d
      omega

theorem subdivisionTree_cuts_internal :
    ∀ (r d lo m : ℕ), AllCutsIn lo (lo + m) (subdivisionTree r d lo m) := by
  intro r
  induction r with
  | zero =>
    intro d lo m
    simp [subdivisionTree, AllCutsIn]
  | succ r ih =>
    intro d lo m
    simp only [subdivisionTree]
    split_ifs with hm
    · simp [AllCutsIn]
    · simp only [AllCutsIn]
      let k := min (d / (r + 1)) (m - 1)
      have hk1_pos : 1 ≤ k + 1 := Nat.succ_pos k
      have hk1_le : k + 1 ≤ m := by
        have : k ≤ m - 1 := min_le_right _ _
        omega
      refine ⟨?_, ?_⟩
      · intro i
        have hlo : lo < subBound lo m (k + 1) (i.val + 1) := by
          have hstep := subBound_strict_step (lo := lo) (m := m) (p := k + 1) (j := 0)
            hk1_pos hk1_le
          rw [subBound_zero, Nat.zero_add] at hstep
          have hmono := subBound_mono (lo := lo) (m := m) (p := k + 1)
            (by omega : 1 ≤ i.val + 1)
          exact le_trans hstep hmono
        have hhi : subBound lo m (k + 1) (i.val + 1) < lo + m := by
          have hmono := subBound_mono (lo := lo) (m := m) (p := k + 1)
            (by omega : i.val + 1 ≤ k)
          have hstep := subBound_strict_step (lo := lo) (m := m) (p := k + 1) (j := k)
            hk1_pos hk1_le
          rw [subBound_self hk1_pos] at hstep
          exact le_trans (Nat.succ_le_succ hmono) hstep
        exact ⟨hlo, hhi⟩
      · intro v
        let j := countFalse v
        have hjk : j ≤ k := countFalse_le v
        let lo' := subBound lo m (k + 1) j
        let hi' := subBound lo m (k + 1) (j + 1)
        have hlo_le : lo ≤ lo' := by
          rw [← subBound_zero lo m (k + 1)]
          exact subBound_mono (Nat.zero_le j)
        have hlo'_le_hi' : lo' ≤ hi' := subBound_mono (Nat.le_succ j)
        have hhi_le : hi' ≤ lo + m := by
          rw [← subBound_self (lo := lo) (m := m) hk1_pos]
          exact subBound_mono (Nat.succ_le_succ hjk)
        have hsub : lo' + (hi' - lo') ≤ lo + m := by omega
        exact allCutsIn_mono hlo_le hsub (ih (d - k) lo' (hi' - lo'))

theorem subdivisionTree_eval_eq :
    ∀ (r d lo m x : ℕ),
      m ≤ capacity r d →
      lo ≤ x →
      x < lo + m →
      eval (subdivisionTree r d lo m) x = x := by
  intro r
  induction r with
  | zero =>
    intro d lo m x hm hlo hhi
    rw [capacity_zero_left] at hm
    simp only [subdivisionTree, eval]
    omega
  | succ r ih =>
    intro d lo m x hm hlo hhi
    simp only [subdivisionTree]
    split_ifs with hm1
    · simp only [eval]
      omega
    · simp only [eval]
      let k := min (d / (r + 1)) (m - 1)
      let cuts : Fin k → ℕ := fun i => subBound lo m (k + 1) (i.val + 1)
      let j := countFalse (answerBatch cuts x)
      let lo' := subBound lo m (k + 1) j
      let hi' := subBound lo m (k + 1) (j + 1)
      have hloc : lo' ≤ x ∧ x < hi' := countFalse_locates hlo hhi
      have hjk : j ≤ k := countFalse_le (answerBatch cuts x)
      have hm_le_prod : m ≤ (k + 1) * capacity r (d - k) := by
        by_cases hcmp : d / (r + 1) ≤ m - 1
        · have hk_eq : k = d / (r + 1) := min_eq_left hcmp
          rw [hk_eq, ← capacity_succ_balanced r d]
          exact hm
        · have hk_eq : k = m - 1 := min_eq_right (by omega)
          have hpos : 1 ≤ capacity r (d - k) := capacity_pos r (d - k)
          have hk1 : k + 1 = m := by omega
          calc m = m * 1 := (Nat.mul_one m).symm
            _ ≤ m * capacity r (d - k) := Nat.mul_le_mul_left m hpos
            _ = (k + 1) * capacity r (d - k) := by rw [hk1]
      have hpiece : hi' - lo' ≤ capacity r (d - k) :=
        subBound_step_le (by omega : j < k + 1) hm_le_prod
      have hxhi : x < lo' + (hi' - lo') := by omega
      exact ih (d - k) lo' (hi' - lo') x hpiece hloc.1 hxhi

/-- Converse (upper bound): whenever `m ≤ F_r(d)`, the explicit balanced
subdivision strategy solves `m` cells in at most `r` rounds with worst-case
cost at most `d`, using only strictly internal cuts. -/
theorem upper_bound_ordered_search {m r d : ℕ} (hm : m ≤ capacity r d) :
    ∃ t : SearchTree,
      Correct m t ∧ treeRounds t ≤ r ∧ treeCost t ≤ d ∧ AllCutsIn 0 m t := by
  refine ⟨subdivisionTree r d 0 m, ?_, ?_, ?_, ?_⟩
  · intro x
    exact subdivisionTree_eval_eq r d 0 m x.val hm (Nat.zero_le _) (by rw [Nat.zero_add]; exact
      x.isLt)
  · exact subdivisionTree_treeRounds_le r d 0 m
  · exact subdivisionTree_treeCost_le r d 0 m
  · simpa using subdivisionTree_cuts_internal r d 0 m

/-- Exact multi-round ordered-search capacity characterization (semantic cost). -/
theorem ordered_search_capacity_iff (m r d : ℕ) :
    (∃ t : SearchTree,
        Correct m t ∧
        (∀ x : Fin m, roundsOn t x.val ≤ r) ∧
        (∀ x : Fin m, costOn t x.val ≤ d)) ↔
      m ≤ capacity r d := by
  constructor
  · rintro ⟨t, hcorr, hrounds, hcost⟩
    exact lower_bound_ordered_search t hcorr hrounds hcost
  · intro hm
    rcases upper_bound_ordered_search hm with ⟨t, hcorr, hrounds, hcost, _⟩
    exact ⟨t, hcorr,
      fun x => le_trans (roundsOn_le_treeRounds t x.val) hrounds,
      fun x => le_trans (costOn_le_treeCost t x.val) hcost⟩

/-- Exact multi-round ordered-search capacity characterization (syntactic tree cost). -/
theorem ordered_search_capacity_tree_iff (m r d : ℕ) :
    (∃ t : SearchTree, Correct m t ∧ treeRounds t ≤ r ∧ treeCost t ≤ d) ↔
      m ≤ capacity r d := by
  constructor
  · rintro ⟨t, hcorr, hrounds, hcost⟩
    exact lower_bound_ordered_search_tree t hcorr hrounds hcost
  · intro hm
    rcases upper_bound_ordered_search hm with ⟨t, hcorr, hrounds, hcost, _⟩
    exact ⟨t, hcorr, hrounds, hcost⟩

end BatchCapacity


end

end Papers.circle_search
