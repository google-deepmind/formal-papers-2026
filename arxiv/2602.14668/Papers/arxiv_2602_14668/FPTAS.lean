/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.Realloc
public import Papers.arxiv_2602_14668.Chores
public import PaperLib.Optimization.GameTheory.FairDivision

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Self-Contained FPTAS for Fixed-Agent MMS, PTAS_ALG Bound, and Integral Exactness

Provides:
1. Explicit rounded dynamic-programming FPTAS constructions for:
   - 2-agent goods MMS (`exists_fptas_mms2`, `O(m²/ε)` table updates),
   - 3-agent goods MMS (`exists_fptas_mms3`, `O(m³/ε²)` table updates),
   - 3-agent chores makespan MMS (`exists_fptas_chores_mms3`, `O(m³/ε²)` updates),
     yielding the standalone FPTAS Corollary H.2 (`corollary_chores_immx_fptas`).
2. Theorem C.2 (`theorem_min_ptas` / `lem:min-ptas`): refined guarantee for the 2-agent
   `PTAS_ALG` algorithm of Babaioff–Ezra–Feige (2022), proved completely from first principles.
3. Section B.4 (`exact_mms_of_integral_approx` / `sec:fptaspolynomial`): any `(1 - 1/(10 W))`-MMS
   partition for integer-valued goods with total value `W` is an exact MMS partition.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

/-! ### Rounded Dynamic Programming Tables (1D for `n = 2`, 2D for `n = 3`) -/

section RoundedDP

variable {α : Type*}

/-- Insert `(key, val)` into an association list if `key` is not already present (deduplicating
reachable DP states so table size is bounded by the number of distinct keys). -/
private def insertKey {κ β : Type*} [DecidableEq κ] (k : κ) (val : β) :
    List (κ × β) → List (κ × β)
  | [] => [(k, val)]
  | (k', v') :: rest => if k = k' then (k', v') :: rest else (k', v') :: insertKey k val rest

private lemma mem_fst_insertKey {κ β : Type*} [DecidableEq κ] (k : κ) (val : β)
    (l : List (κ × β)) (x : κ) :
    (∃ v, (x, v) ∈ insertKey k val l) ↔ x = k ∨ ∃ v, (x, v) ∈ l := by
  induction l with
  | nil => simp [insertKey]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [insertKey]
    split_ifs with hkk'
    · subst hkk'
      constructor
      · rintro ⟨v, hv⟩
        rcases List.mem_cons.mp hv with heq | htl
        · exact Or.inl (Prod.mk.inj heq).1
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ htl⟩
      · rintro (rfl | ⟨v, hv⟩)
        · exact ⟨v', List.mem_cons_self⟩
        · exact ⟨v, hv⟩
    · constructor
      · rintro ⟨v, hv⟩
        rcases List.mem_cons.mp hv with heq | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact Or.inr ⟨v, List.mem_cons_self⟩
        · rcases (ih.mp ⟨v, htl⟩) with rfl | ⟨v₀, hv₀⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨v₀, List.mem_cons_of_mem _ hv₀⟩
      · rintro (rfl | ⟨v, hv⟩)
        · obtain ⟨v₀, hv₀⟩ := ih.mpr (Or.inl rfl)
          exact ⟨v₀, List.mem_cons_of_mem _ hv₀⟩
        · rcases List.mem_cons.mp hv with heq | htl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨v, List.mem_cons_self⟩
          · obtain ⟨v₀, hv₀⟩ := ih.mpr (Or.inr ⟨v, htl⟩)
            exact ⟨v₀, List.mem_cons_of_mem _ hv₀⟩

private lemma insertKey_prop {κ β : Type*} [DecidableEq κ] {P : κ → β → Prop}
    (k : κ) (val : β) (l : List (κ × β)) (hkv : P k val)
    (hl : ∀ p ∈ l, P p.1 p.2) :
    ∀ p ∈ insertKey k val l, P p.1 p.2 := by
  induction l with
  | nil =>
    intro p hp
    simp only [insertKey, List.mem_singleton] at hp
    simpa [hp] using hkv
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    intro p hp
    simp only [insertKey] at hp
    split_ifs at hp
    · exact hl p hp
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact hl _ List.mem_cons_self
      · exact ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) p htl

private lemma insertKey_nodup_keys {κ β : Type*} [DecidableEq κ] (k : κ) (val : β)
    (l : List (κ × β)) (hnd : (l.map Prod.fst).Nodup) :
    ((insertKey k val l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [insertKey]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [insertKey]
    split_ifs with hkk'
    · exact hnd
    · simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨x, vx⟩, hx, rfl⟩
      rcases (mem_fst_insertKey k val tl x).mp ⟨vx, hx⟩ with rfl | ⟨v₀, hv₀⟩
      · exact hkk' rfl
      · exact hnd.1 (List.mem_map.mpr ⟨(x, v₀), hv₀, rfl⟩)

/-- Deduplicate a list of `(key, val)` pairs keeping one witness per key. -/
private def dedupKeys {κ β : Type*} [DecidableEq κ] : List (κ × β) → List (κ × β)
  | [] => []
  | (k, v) :: rest => insertKey k v (dedupKeys rest)

private lemma mem_fst_dedupKeys {κ β : Type*} [DecidableEq κ] (l : List (κ × β)) (x : κ) :
    (∃ v, (x, v) ∈ dedupKeys l) ↔ (∃ v, (x, v) ∈ l) := by
  induction l with
  | nil => simp [dedupKeys]
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [dedupKeys, mem_fst_insertKey, ih]
    constructor
    · rintro (rfl | ⟨v, hv⟩)
      · exact ⟨val, List.mem_cons_self⟩
      · exact ⟨v, List.mem_cons_of_mem _ hv⟩
    · rintro ⟨v, hv⟩
      rcases List.mem_cons.mp hv with heq | htl
      · exact Or.inl (Prod.mk.inj heq).1
      · exact Or.inr ⟨v, htl⟩

private lemma dedupKeys_prop {κ β : Type*} [DecidableEq κ] {P : κ → β → Prop}
    (l : List (κ × β)) (hl : ∀ p ∈ l, P p.1 p.2) :
    ∀ p ∈ dedupKeys l, P p.1 p.2 := by
  induction l with
  | nil => intro p hp; simp [dedupKeys] at hp
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    exact insertKey_prop k val _ (hl _ List.mem_cons_self)
      (ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))

private lemma dedupKeys_nodup_keys {κ β : Type*} [DecidableEq κ] (l : List (κ × β)) :
    ((dedupKeys l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [dedupKeys]
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    exact insertKey_nodup_keys k val _ ih

/-- 1D subset-sum DP table over a list of items `L` with natural weights `w : α → ℕ`.
Each entry `(s, S)` satisfies `S ⊆ L` and `∑ g ∈ S, w g = s`. -/
private def dpTable2 [DecidableEq α] (w : α → ℕ) : List α → List (ℕ × Finset α)
  | [] => [(0, ∅)]
  | g :: rest =>
      let prev := dpTable2 w rest
      dedupKeys (prev ++ prev.map fun p ↦ (p.1 + w g, insert g p.2))

private lemma dpTable2_valid [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup) :
    ∀ p ∈ dpTable2 w L, (∀ x ∈ p.2, x ∈ L) ∧ ∑ x ∈ p.2, w x = p.1 := by
  induction L with
  | nil =>
    intro p hp
    simp only [dpTable2, List.mem_singleton] at hp
    subst hp
    simp
  | cons g rest ih =>
    rw [List.nodup_cons] at hnd
    have hprev := ih hnd.2
    dsimp only [dpTable2]
    refine dedupKeys_prop (P := fun k s ↦ (∀ x ∈ s, x ∈ g :: rest) ∧ ∑ x ∈ s, w x = k)
      _ fun p hp ↦ ?_
    rcases List.mem_append.mp hp with hp1 | hp2
    · obtain ⟨hsub, hsum⟩ := hprev p hp1
      exact ⟨fun x hx ↦ List.mem_cons_of_mem g (hsub x hx), hsum⟩
    · rcases List.mem_map.mp hp2 with ⟨q, hq, rfl⟩
      obtain ⟨hsub, hsum⟩ := hprev q hq
      have hgnot : g ∉ q.2 := fun h ↦ hnd.1 (hsub g h)
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem g (hsub x hx')
      · rw [Finset.sum_insert hgnot, hsum, add_comm]

private lemma dpTable2_complete [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup)
    (S : Finset α) (hSL : ∀ x ∈ S, x ∈ L) :
    ∃ T : Finset α, (∑ x ∈ S, w x, T) ∈ dpTable2 w L := by
  induction L generalizing S with
  | nil =>
    have hS : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; exact List.not_mem_nil (hSL x hx)
    subst hS
    exact ⟨∅, by simp [dpTable2]⟩
  | cons g rest ih =>
    rw [List.nodup_cons] at hnd
    let S' := S.erase g
    have hS'L : ∀ x ∈ S', x ∈ rest := by
      intro x hx
      have hxne : x ≠ g := Finset.ne_of_mem_erase hx
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      rcases List.mem_cons.mp (hSL x hxS) with rfl | hrest
      · exact (hxne rfl).elim
      · exact hrest
    obtain ⟨T', hT'⟩ := ih hnd.2 S' hS'L
    rw [dpTable2, mem_fst_dedupKeys]
    by_cases hgS : g ∈ S
    · refine ⟨insert g T', List.mem_append_right _ (List.mem_map.mpr ⟨(_, T'), hT', ?_⟩)⟩
      congr 1
      have hins : insert g S' = S := Finset.insert_erase hgS
      have hnot : g ∉ S' := Finset.notMem_erase g S
      rw [← hins, Finset.sum_insert hnot, add_comm]
    · have hS'eq : S' = S := Finset.erase_eq_of_notMem hgS
      rw [hS'eq] at hT'
      exact ⟨T', List.mem_append_left _ hT'⟩

private lemma dpTable2_length_le [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup)
    (W : ℕ) (hW : ∑ x ∈ L.toFinset, w x ≤ W) :
    (dpTable2 w L).length ≤ W + 1 := by
  cases L with
  | nil => simp [dpTable2]
  | cons g rest =>
    have hnd_keys : ((dpTable2 w (g :: rest)).map Prod.fst).Nodup := dedupKeys_nodup_keys _
    have hsub : ((dpTable2 w (g :: rest)).map Prod.fst).toFinset ⊆ Finset.range (W + 1) := by
      intro s hs
      rw [List.mem_toFinset, List.mem_map] at hs
      rcases hs with ⟨p, hp, rfl⟩
      obtain ⟨hsubL, hsum⟩ := dpTable2_valid w (g :: rest) hnd p hp
      rw [Finset.mem_range, Nat.lt_succ_iff, ← hsum]
      have hfin : p.2 ⊆ (g :: rest).toFinset := fun x hx ↦ List.mem_toFinset.mpr (hsubL x hx)
      exact (Finset.sum_le_sum_of_subset hfin).trans hW
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd_keys, List.length_map] at hcard
    exact hcard

/-- 2D subset-sum DP table for `n = 3` bundles: entries `((s₁, s₂), (S₁, S₂))` represent disjoint
subsets `S₁, S₂ ⊆ L` with `∑ x ∈ S₁, w x = s₁` and `∑ x ∈ S₂, w x = s₂`. -/
private def dpTable3 [DecidableEq α] (w : α → ℕ) :
    List α → List ((ℕ × ℕ) × (Finset α × Finset α))
  | [] => [((0, 0), (∅, ∅))]
  | g :: rest =>
      let prev := dpTable3 w rest
      dedupKeys
        (prev ++
         prev.map (fun p ↦ ((p.1.1 + w g, p.1.2), (insert g p.2.1, p.2.2))) ++
         prev.map (fun p ↦ ((p.1.1, p.1.2 + w g), (p.2.1, insert g p.2.2))))

private lemma dpTable3_valid [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup) :
    ∀ p ∈ dpTable3 w L,
      (∀ x ∈ p.2.1, x ∈ L) ∧ (∀ x ∈ p.2.2, x ∈ L) ∧ Disjoint p.2.1 p.2.2 ∧
      ∑ x ∈ p.2.1, w x = p.1.1 ∧ ∑ x ∈ p.2.2, w x = p.1.2 := by
  induction L with
  | nil =>
    intro p hp
    simp only [dpTable3, List.mem_singleton] at hp
    subst hp
    simp
  | cons g rest ih =>
    rw [List.nodup_cons] at hnd
    have hprev := ih hnd.2
    dsimp only [dpTable3]
    refine dedupKeys_prop (P := fun (k : ℕ × ℕ) (s : Finset α × Finset α) ↦
      (∀ x ∈ s.1, x ∈ g :: rest) ∧ (∀ x ∈ s.2, x ∈ g :: rest) ∧
      Disjoint s.1 s.2 ∧ ∑ x ∈ s.1, w x = k.1 ∧ ∑ x ∈ s.2, w x = k.2) _ fun p hp ↦ ?_
    rcases List.mem_append.mp hp with hp12 | hp3
    · rcases List.mem_append.mp hp12 with hp1 | hp2
      · obtain ⟨h1, h2, hd, hs1, hs2⟩ := hprev p hp1
        exact ⟨fun x hx ↦ List.mem_cons_of_mem g (h1 x hx),
          fun x hx ↦ List.mem_cons_of_mem g (h2 x hx), hd, hs1, hs2⟩
      · rcases List.mem_map.mp hp2 with ⟨q, hq, rfl⟩
        obtain ⟨h1, h2, hd, hs1, hs2⟩ := hprev q hq
        have hg1 : g ∉ q.2.1 := fun h ↦ hnd.1 (h1 g h)
        have hg2 : g ∉ q.2.2 := fun h ↦ hnd.1 (h2 g h)
        refine ⟨?_, fun x hx ↦ List.mem_cons_of_mem g (h2 x hx),
          Finset.disjoint_insert_left.mpr ⟨hg2, hd⟩, ?_, hs2⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem g (h1 x hx')
        · rw [Finset.sum_insert hg1, hs1, add_comm]
    · rcases List.mem_map.mp hp3 with ⟨q, hq, rfl⟩
      obtain ⟨h1, h2, hd, hs1, hs2⟩ := hprev q hq
      have hg1 : g ∉ q.2.1 := fun h ↦ hnd.1 (h1 g h)
      have hg2 : g ∉ q.2.2 := fun h ↦ hnd.1 (h2 g h)
      refine ⟨fun x hx ↦ List.mem_cons_of_mem g (h1 x hx), ?_,
        Finset.disjoint_insert_right.mpr ⟨hg1, hd⟩, hs1, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem g (h2 x hx')
      · rw [Finset.sum_insert hg2, hs2, add_comm]

private lemma dpTable3_complete [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup)
    (S₁ S₂ : Finset α) (h1L : ∀ x ∈ S₁, x ∈ L) (h2L : ∀ x ∈ S₂, x ∈ L) (hdisj : Disjoint S₁ S₂) :
    ∃ T : Finset α × Finset α, ((∑ x ∈ S₁, w x, ∑ x ∈ S₂, w x), T) ∈ dpTable3 w L := by
  induction L generalizing S₁ S₂ with
  | nil =>
    have h1 : S₁ = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; exact List.not_mem_nil (h1L x hx)
    have h2 : S₂ = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; exact List.not_mem_nil (h2L x hx)
    subst h1; subst h2
    exact ⟨(∅, ∅), by simp [dpTable3]⟩
  | cons g rest ih =>
    rw [List.nodup_cons] at hnd
    let S₁' := S₁.erase g
    let S₂' := S₂.erase g
    have h1' : ∀ x ∈ S₁', x ∈ rest := by
      intro x hx
      rcases List.mem_cons.mp (h1L x (Finset.mem_of_mem_erase hx)) with rfl | hr
      · exact (Finset.ne_of_mem_erase hx rfl).elim
      · exact hr
    have h2' : ∀ x ∈ S₂', x ∈ rest := by
      intro x hx
      rcases List.mem_cons.mp (h2L x (Finset.mem_of_mem_erase hx)) with rfl | hr
      · exact (Finset.ne_of_mem_erase hx rfl).elim
      · exact hr
    have hd' : Disjoint S₁' S₂' := hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    obtain ⟨⟨T₁, T₂⟩, hT⟩ := ih hnd.2 S₁' S₂' h1' h2' hd'
    rw [dpTable3, mem_fst_dedupKeys]
    by_cases hg1 : g ∈ S₁
    · have hg2 : g ∉ S₂ := Finset.disjoint_left.mp hdisj hg1
      have hS2eq : S₂' = S₂ := Finset.erase_eq_of_notMem hg2
      rw [hS2eq] at hT
      refine ⟨(insert g T₁, T₂), List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(_, (T₁, T₂)), hT, ?_⟩))⟩
      congr 1
      have hins : insert g S₁' = S₁ := Finset.insert_erase hg1
      have hnot : g ∉ S₁' := Finset.notMem_erase g S₁
      simp [← hins, Finset.sum_insert hnot, add_comm]
    · have hS1eq : S₁' = S₁ := Finset.erase_eq_of_notMem hg1
      rw [hS1eq] at hT
      by_cases hg2 : g ∈ S₂
      · refine ⟨(T₁, insert g T₂), List.mem_append_right _
          (List.mem_map.mpr ⟨(_, (T₁, T₂)), hT, ?_⟩)⟩
        congr 1
        have hins : insert g S₂' = S₂ := Finset.insert_erase hg2
        have hnot : g ∉ S₂' := Finset.notMem_erase g S₂
        simp [← hins, Finset.sum_insert hnot, add_comm]
      · have hS2eq : S₂' = S₂ := Finset.erase_eq_of_notMem hg2
        rw [hS2eq] at hT
        exact ⟨(T₁, T₂), List.mem_append_left _ (List.mem_append_left _ hT)⟩

private lemma dpTable3_length_le [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup)
    (W : ℕ) (hW : ∑ x ∈ L.toFinset, w x ≤ W) :
    (dpTable3 w L).length ≤ (W + 1) * (W + 1) := by
  cases L with
  | nil => simp [dpTable3]
  | cons g rest =>
    have hnd_keys : ((dpTable3 w (g :: rest)).map Prod.fst).Nodup := dedupKeys_nodup_keys _
    have hsub : ((dpTable3 w (g :: rest)).map Prod.fst).toFinset ⊆
        Finset.range (W + 1) ×ˢ Finset.range (W + 1) := by
      intro s hs
      rw [List.mem_toFinset, List.mem_map] at hs
      rcases hs with ⟨p, hp, rfl⟩
      obtain ⟨h1L, h2L, _, hs1, hs2⟩ := dpTable3_valid w (g :: rest) hnd p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range,
        Nat.lt_succ_iff, Nat.lt_succ_iff, ← hs1, ← hs2]
      have hfin1 : p.2.1 ⊆ (g :: rest).toFinset := fun x hx ↦ List.mem_toFinset.mpr (h1L x hx)
      have hfin2 : p.2.2 ⊆ (g :: rest).toFinset := fun x hx ↦ List.mem_toFinset.mpr (h2L x hx)
      exact ⟨(Finset.sum_le_sum_of_subset hfin1).trans hW,
        (Finset.sum_le_sum_of_subset hfin2).trans hW⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, List.toFinset_card_of_nodup hnd_keys,
      List.length_map] at hcard
    exact hcard

/-- Rounding inequalities for flooring scaled additive weights `w g = ⌊s * v {g}⌋`. -/
private lemma floor_sum_bounds {M : Set α} (_hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {s : ℝ} (hs : 0 ≤ s) {S : Finset α} (hSM : (S : Set α) ⊆ M) :
    s * v (S : Set α) - (S.card : ℝ) ≤ (∑ g ∈ S, Nat.floor (s * v {g}) : ℝ) ∧
    (∑ g ∈ S, Nat.floor (s * v {g}) : ℝ) ≤ s * v (S : Set α) := by
  rw [hv.sum_eq_finset hSM, Finset.mul_sum]
  constructor
  · have h1 : ∑ g ∈ S, (s * v {g} - 1) ≤ ∑ g ∈ S, (Nat.floor (s * v {g}) : ℝ) :=
      Finset.sum_le_sum fun g _ ↦ by
        have hlt := Nat.lt_floor_add_one (s * v {g})
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1
  · exact Finset.sum_le_sum fun g hg ↦
      Nat.floor_le (mul_nonneg hs (GameTheory.isNonnegOn_iff.mp hnn g (hSM hg)))

/-! ### Explicit FPTAS for 2-Agent and 3-Agent Goods MMS and 3-Agent Chores MMS -/

/-- Explicit rounded-DP FPTAS for 2-agent goods MMS: returns a 2-allocation of `M` achieving at
least `(1 - ε) * MMS(v, 2)` using a DP table of size `≤ ⌈4|M|/ε⌉ + 2` (total work `O(|M|²/ε)`). -/
theorem exists_fptas_mms2 {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Fin 2 → Set α, GameTheory.IsAllocationOn M A ∧
      (∀ j, (1 - ε) * mmsVal M 2 v ≤ v (A j)) := by
  classical
  by_cases hV0 : v M = 0
  · refine ⟨pairAlloc M ∅,
      isAllocationOn_pairAlloc_iff.mpr ⟨Set.union_empty M, Set.disjoint_empty _⟩, ?_⟩
    have hmms0 : mmsVal M 2 v ≤ 0 := by
      have hle := mmsVal_le_propShare hM 2 hv
      simpa [propShare_def, hV0] using hle
    have hmms_eq : mmsVal M 2 v = 0 := le_antisymm hmms0 (mmsVal_nonneg hM 2 hv hnn)
    intro j
    rw [hmms_eq, mul_zero]
    fin_cases j
    · simp [hV0]
    · simp [hv.empty]
  · have hVpos : 0 < v M :=
      lt_of_le_of_ne (hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
    by_cases hbig : ∃ g ∈ M, v M / 2 ≤ v {g}
    · -- Exact MMS when one good has value ≥ v(M)/2.
      rcases hbig with ⟨g, hgM, hgv⟩
      let A := pairAlloc {g} (M \ {g})
      have hA : GameTheory.IsAllocationOn M A := by
        rw [isAllocationOn_pairAlloc_iff]
        exact ⟨Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hgM),
          disjoint_sdiff_self_right⟩
      have hmms_le : mmsVal M 2 v ≤ v (M \ {g}) := by
        obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 2 v
        rw [hQeq]
        have hgQ : g ∈ ⋃ i, Q i := hQ.iUnion_eq.symm ▸ hgM
        rcases Set.mem_iUnion.mp hgQ with ⟨k, hgk⟩
        fin_cases k
        · have hsub : Q 1 ⊆ M \ {g} := fun x hx ↦
            ⟨hQ.subset 1 hx, fun hxe ↦
              Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 2) ≠ 1))
                (hxe ▸ hgk) hx⟩
          exact (GameTheory.bundleMin_le Q v 1).trans
            (hv.mono_of_isNonnegOn hnn hsub Set.sdiff_subset (hM.subset Set.sdiff_subset))
        · have hsub : Q 0 ⊆ M \ {g} := fun x hx ↦
            ⟨hQ.subset 0 hx, fun hxe ↦
              Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 2) ≠ 1))
                hx (hxe ▸ hgk)⟩
          exact (GameTheory.bundleMin_le Q v 0).trans
            (hv.mono_of_isNonnegOn hnn hsub Set.sdiff_subset (hM.subset Set.sdiff_subset))
      have hmms_nn := mmsVal_nonneg hM 2 hv hnn
      refine ⟨A, hA, fun j ↦ ?_⟩
      fin_cases j
      · have hprop := mmsVal_le_propShare hM 2 hv
        simp only [propShare_def] at hprop
        have hA0 : A 0 = {g} := by simp [A]
        simpa [hA0] using (by nlinarith : (1 - ε) * mmsVal M 2 v ≤ v {g})
      · have hA1 : A 1 = M \ {g} := by simp [A]
        simpa [hA1] using (by nlinarith : (1 - ε) * mmsVal M 2 v ≤ v (M \ {g}))
    · -- All items have value < v(M)/2, so MMS(v, 2) ≥ v(M)/4; apply rounded 1D DP.
      push Not at hbig
      have hmms_lb : v M / 4 ≤ mmsVal M 2 v := by
        let B0 := pairAlloc M ∅
        have hB0 : GameTheory.IsAllocationOn M B0 :=
          isAllocationOn_pairAlloc_iff.mpr ⟨Set.union_empty M, Set.disjoint_empty _⟩
        let P := realloc hM v B0
        have hP := realloc_isAllocationOn hM v hB0
        have hPefx := realloc_efxDominates hM hv hnn hB0
        have hPsum : v M = v (P 0) + v (P 1) := by
          simpa [Fin.sum_univ_two] using hv.sum_of_isAllocationOn hP hM
        have hlb : v M / 4 ≤ GameTheory.bundleMin P v := by
          rw [GameTheory.le_bundleMin_iff]
          have hpair : ∀ i j : Fin 2, i ≠ j → v (P i) ≤ v (P j) → v M / 4 ≤ v (P i) := by
            intro i j hij hle
            have hsum' : v (P i) + v (P j) = v M := by
              fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢ <;>
                first | exact (hij rfl).elim | linarith
            have hPj_pos : 0 < v (P j) := by linarith
            have hPj_ne : (P j).Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty] at hemp
              rw [hemp, hv.empty] at hPj_pos
              linarith
            rcases hPj_ne with ⟨g, hg⟩
            have hefx := (efxDominates_iff.mp (hPefx j i)) g hg
            rw [hv.sdiff_singleton (hP.subset j) (hP.finite hM j) hg] at hefx
            have hglt := hbig g (hP.subset j hg)
            linarith
          intro k
          fin_cases k
          · rcases le_total (v (P 0)) (v (P 1)) with h01 | h10
            · exact hpair 0 1 (by decide) h01
            · exact (hpair 1 0 (by decide) h10).trans h10
          · rcases le_total (v (P 0)) (v (P 1)) with h01 | h10
            · exact (hpair 0 1 (by decide) h01).trans h01
            · exact hpair 1 0 (by decide) h10
        exact hlb.trans (bundleMin_le_mmsVal hM hP)
      let Mf := hM.toFinset
      let L := Mf.toList
      have hLnd : L.Nodup := Finset.nodup_toList Mf
      have hLm : ∀ x, x ∈ L ↔ x ∈ M := fun x ↦ by simp [L, Mf]
      let m := Mf.card
      let K : ℕ := Nat.ceil (4 * (m : ℝ) / ε) + 1
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hK_ge : 4 * (m : ℝ) / ε ≤ (K : ℝ) := by
        have := Nat.le_ceil (4 * (m : ℝ) / ε)
        have h1 : (Nat.ceil (4 * (m : ℝ) / ε) : ℝ) ≤ (K : ℝ) := by
          dsimp only [K]; exact_mod_cast Nat.le_succ (Nat.ceil (4 * (m : ℝ) / ε))
        linarith
      let s : ℝ := (K : ℝ) / v M
      have hs_pos : 0 < s := div_pos hK_pos hVpos
      let w : α → ℕ := fun g ↦ Nat.floor (s * v {g})
      let W : ℕ := ∑ g ∈ Mf, w g
      -- Obtain exact MMS 2-partition `(Q 0, Q 1)` and look up its rounded sum in `dpTable2`.
      obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 2 v
      let Q0f : Finset α := (hQ.finite hM 0).toFinset
      have hQ0L : ∀ x ∈ Q0f, x ∈ L := fun x hx ↦
        (hLm x).mpr (hQ.subset 0 ((Set.Finite.mem_toFinset _).mp hx))
      -- Pick the table entry maximizing `min(p.1, W - p.1)`.
      have htab_ne : (dpTable2 w L).toFinset.Nonempty := by
        obtain ⟨T, hT⟩ := dpTable2_complete w L hLnd Q0f hQ0L
        exact ⟨(_, T), List.mem_toFinset.mpr hT⟩
      obtain ⟨pbest, hpbest_mem, hpbest_max⟩ :=
        Finset.exists_max_image (dpTable2 w L).toFinset
          (fun p : ℕ × Finset α ↦ min p.1 (W - p.1)) htab_ne
      rw [List.mem_toFinset] at hpbest_mem
      obtain ⟨hp_subL, hp_sum⟩ := dpTable2_valid w L hLnd pbest hpbest_mem
      have hp_subM : (pbest.2 : Set α) ⊆ M := fun x hx ↦ (hLm x).mp (hp_subL x hx)
      let S1 : Set α := (pbest.2 : Set α)
      let S2 : Set α := M \ S1
      have hS_alloc : GameTheory.IsAllocationOn M (pairAlloc S1 S2) :=
        isAllocationOn_pairAlloc_iff.mpr
          ⟨Set.union_sdiff_cancel hp_subM, disjoint_sdiff_self_right⟩
      -- Show `min (∑_{S1} w, ∑_{S2} w) ≥ min (∑_{Q0} w, ∑_{Q1} w)`.
      obtain ⟨T_opt, hT_opt⟩ := dpTable2_complete w L hLnd Q0f hQ0L
      have hopt_le : min (∑ x ∈ Q0f, w x) (W - ∑ x ∈ Q0f, w x) ≤
          min pbest.1 (W - pbest.1) :=
        hpbest_max (_, T_opt) (List.mem_toFinset.mpr hT_opt)
      let Q1f : Finset α := (hQ.finite hM 1).toFinset
      have hQ_disj : Disjoint Q0f Q1f := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        exact Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 2) ≠ 1))
          ((Set.Finite.mem_toFinset _).mp hx0) ((Set.Finite.mem_toFinset _).mp hx1)
      have hQ_union : Q0f ∪ Q1f = Mf := by
        ext x
        simp only [Finset.mem_union, Q0f, Q1f, Mf, Set.Finite.mem_toFinset]
        have hU := hQ.iUnion_eq
        constructor
        · rintro (h0 | h1)
          · exact hQ.subset 0 h0
          · exact hQ.subset 1 h1
        · intro hx
          have : x ∈ ⋃ i, Q i := hU.symm ▸ hx
          rcases Set.mem_iUnion.mp this with ⟨i, hi⟩
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr hi
      have hW_Q : ∑ x ∈ Q0f, w x + ∑ x ∈ Q1f, w x = W := by
        rw [← Finset.sum_union hQ_disj, hQ_union]
      have hW_sub_Q : W - ∑ x ∈ Q0f, w x = ∑ x ∈ Q1f, w x := by omega
      let S2f : Finset α := Mf \ pbest.2
      have hS2f_coe : (S2f : Set α) = S2 := by
        ext x; simp [S2f, S2, S1, Mf]
      have hS_sub_Mf : pbest.2 ⊆ Mf := fun x hx ↦
        (Set.Finite.mem_toFinset hM).mpr (hp_subM hx)
      have hW_S : pbest.1 + ∑ x ∈ S2f, w x = W := by
        rw [← hp_sum, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hS_sub_Mf]
      have hW_sub_S : W - pbest.1 = ∑ x ∈ S2f, w x := by omega
      -- Now convert integer lower bound back to real values.
      have hfloor_Q0 := (floor_sum_bounds hM hv hnn (le_of_lt hs_pos)
        (show (Q0f : Set α) ⊆ M by rw [Set.Finite.coe_toFinset]; exact hQ.subset 0)).1
      have hfloor_Q1 := (floor_sum_bounds hM hv hnn (le_of_lt hs_pos)
        (show (Q1f : Set α) ⊆ M by rw [Set.Finite.coe_toFinset]; exact hQ.subset 1)).1
      have hQ0_card : (Q0f.card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr
          (hQ.subset 0 ((Set.Finite.mem_toFinset _).mp hx)))
      have hQ1_card : (Q1f.card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr
          (hQ.subset 1 ((Set.Finite.mem_toFinset _).mp hx)))
      have hQ0_mms : mmsVal M 2 v ≤ v (Q0f : Set α) := by
        rw [Set.Finite.coe_toFinset, hQeq]; exact GameTheory.bundleMin_le Q v 0
      have hQ1_mms : mmsVal M 2 v ≤ v (Q1f : Set α) := by
        rw [Set.Finite.coe_toFinset, hQeq]; exact GameTheory.bundleMin_le Q v 1
      have hfloor_S1 := (floor_sum_bounds hM hv hnn (le_of_lt hs_pos) hp_subM).2
      have hfloor_S2 := (floor_sum_bounds hM hv hnn (le_of_lt hs_pos)
        (show (S2f : Set α) ⊆ M by rw [hS2f_coe]; exact Set.sdiff_subset)).2
      have hreal_opt : min ((∑ x ∈ Q0f, w x : ℕ) : ℝ) ((∑ x ∈ Q1f, w x : ℕ) : ℝ) ≤
          min ((pbest.1 : ℕ) : ℝ) ((∑ x ∈ S2f, w x : ℕ) : ℝ) := by
        rw [← hW_sub_Q, ← hW_sub_S]
        exact_mod_cast hopt_le
      have hlb_nat : s * mmsVal M 2 v - (m : ℝ) ≤
          min ((pbest.1 : ℕ) : ℝ) ((∑ x ∈ S2f, w x : ℕ) : ℝ) := by
        refine le_trans ?_ hreal_opt
        refine le_min ?_ ?_
        · have : s * mmsVal M 2 v ≤ s * v (Q0f : Set α) :=
            mul_le_mul_of_nonneg_left hQ0_mms (le_of_lt hs_pos)
          have hcast : ((∑ x ∈ Q0f, w x : ℕ) : ℝ) = ∑ x ∈ Q0f, (w x : ℝ) := by push_cast; rfl
          linarith
        · have : s * mmsVal M 2 v ≤ s * v (Q1f : Set α) :=
            mul_le_mul_of_nonneg_left hQ1_mms (le_of_lt hs_pos)
          have hcast : ((∑ x ∈ Q1f, w x : ℕ) : ℝ) = ∑ x ∈ Q1f, (w x : ℝ) := by push_cast; rfl
          linarith
      have hms_le : (m : ℝ) / s ≤ ε * mmsVal M 2 v := by
        have h1 : (m : ℝ) / s = (m : ℝ) * v M / (K : ℝ) := by
          simp only [s, div_div_eq_mul_div]
        rw [h1, div_le_iff₀ hK_pos]
        have h2 : 4 * (m : ℝ) ≤ ε * (K : ℝ) := by linarith [(div_le_iff₀ hε).mp hK_ge]
        nlinarith [hmms_lb]
      refine ⟨pairAlloc S1 S2, hS_alloc, fun j ↦ ?_⟩
      fin_cases j
      · have hres : (1 - ε) * mmsVal M 2 v ≤ v S1 := by
          have h1 : s * mmsVal M 2 v - (m : ℝ) ≤ s * v S1 := by
            have hle := hlb_nat.trans (min_le_left _ _)
            have hcast : ((pbest.1 : ℕ) : ℝ) = ∑ x ∈ pbest.2, (w x : ℝ) := by
              rw [← hp_sum]; push_cast; rfl
            rw [hcast] at hle
            exact hle.trans hfloor_S1
          have h2 : mmsVal M 2 v - (m : ℝ) / s ≤ v S1 := by
            have hdiv : (s * mmsVal M 2 v - (m : ℝ)) / s ≤ v S1 :=
              (div_le_iff₀ hs_pos).mpr (by linarith)
            have heq : (s * mmsVal M 2 v - (m : ℝ)) / s = mmsVal M 2 v - (m : ℝ) / s := by
              field_simp [ne_of_gt hs_pos]
            linarith
          linarith
        simpa using hres
      · have hres : (1 - ε) * mmsVal M 2 v ≤ v S2 := by
          have h1 : s * mmsVal M 2 v - (m : ℝ) ≤ s * v S2 := by
            have hle := hlb_nat.trans (min_le_right _ _)
            have hcast : ((∑ x ∈ S2f, w x : ℕ) : ℝ) = ∑ x ∈ S2f, (w x : ℝ) := by push_cast; rfl
            rw [hcast] at hle
            rw [← hS2f_coe]
            exact hle.trans hfloor_S2
          have h2 : mmsVal M 2 v - (m : ℝ) / s ≤ v S2 := by
            have : (s * mmsVal M 2 v - (m : ℝ)) / s = mmsVal M 2 v - (m : ℝ) / s := by
              field_simp [ne_of_gt hs_pos]
            have := (div_le_iff₀ hs_pos).mpr (by linarith : s * mmsVal M 2 v - (m : ℝ) ≤ v S2 * s)
            linarith
          linarith
        simpa using hres

/-- Explicit rounded-DP FPTAS for 3-agent goods MMS: returns a 3-allocation of `M` achieving at
least `(1 - ε) * MMS(v, 3)` using a 2D DP table of size `≤ (⌈9|M|/ε⌉ + 2)²` (`O(|M|³/ε²)`). -/
theorem exists_fptas_mms3 {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Fin 3 → Set α, GameTheory.IsAllocationOn M A ∧
      (∀ j, (1 - ε) * mmsVal M 3 v ≤ v (A j)) := by
  classical
  by_cases hV0 : v M = 0
  · refine ⟨tripleAlloc M ∅ ∅,
      isAllocationOn_tripleAlloc_iff.mpr ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    have hmms0 : mmsVal M 3 v ≤ 0 := by
      have hle := mmsVal_le_propShare hM 3 hv
      simpa [propShare_def, hV0] using hle
    have hmms_eq : mmsVal M 3 v = 0 := le_antisymm hmms0 (mmsVal_nonneg hM 3 hv hnn)
    intro j; rw [hmms_eq, mul_zero]
    fin_cases j
    · simp [hV0]
    · simp [hv.empty]
    · simp [hv.empty]
  · have hVpos : 0 < v M :=
      lt_of_le_of_ne (hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
    by_cases hbig : ∃ g ∈ M, v M / 3 ≤ v {g}
    · -- Reduce to 2-agent FPTAS on `M \ {g}`.
      rcases hbig with ⟨g, hgM, hgv⟩
      have hMg_sub : M \ {g} ⊆ M := Set.sdiff_subset
      have hMg_fin : (M \ {g}).Finite := hM.subset hMg_sub
      obtain ⟨P2, hP2, hP2_approx⟩ :=
        exists_fptas_mms2 hMg_fin (hv.mono hMg_sub)
          (GameTheory.isNonnegOn_iff.mpr fun x hx ↦
            GameTheory.isNonnegOn_iff.mp hnn x (hMg_sub hx)) hε
      have hmms3_le_mms2 : mmsVal M 3 v ≤ mmsVal (M \ {g}) 2 v := by
        obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 3 v
        rw [hQeq]
        have hgQ : g ∈ ⋃ i, Q i := hQ.iUnion_eq.symm ▸ hgM
        rcases Set.mem_iUnion.mp hgQ with ⟨k, hgk⟩
        -- Pick the other two bundles `i₁, i₂` distinct from `k`; absorb `Q k \ {g}` into `Q i₁`.
        obtain ⟨i₁, i₂, hi1k, hi2k, hi12⟩ :
            ∃ i₁ i₂ : Fin 3, i₁ ≠ k ∧ i₂ ≠ k ∧ i₁ ≠ i₂ := by
          fin_cases k
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        let B₁ := Q i₁ ∪ (Q k \ {g})
        let B₂ := Q i₂
        have hB_alloc : GameTheory.IsAllocationOn (M \ {g}) (pairAlloc B₁ B₂) := by
          rw [isAllocationOn_pairAlloc_iff]
          refine ⟨?_, ?_⟩
          · ext x
            simp only [B₁, B₂, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro ((hx1 | ⟨hxk, hxg⟩) | hx2)
              · exact ⟨hQ.subset i₁ hx1, fun hxe ↦
                  Set.disjoint_left.mp (hQ.disjoint hi1k) hx1 (hxe ▸ hgk)⟩
              · exact ⟨hQ.subset k hxk, hxg⟩
              · exact ⟨hQ.subset i₂ hx2, fun hxe ↦
                  Set.disjoint_left.mp (hQ.disjoint hi2k) hx2 (hxe ▸ hgk)⟩
            · rintro ⟨hxM, hxg⟩
              have hxQ : x ∈ ⋃ r, Q r := hQ.iUnion_eq.symm ▸ hxM
              rcases Set.mem_iUnion.mp hxQ with ⟨r, hr⟩
              have hr_all : r = k ∨ r = i₁ ∨ r = i₂ := by
                fin_cases k <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases r <;> simp_all
              rcases hr_all with rfl | rfl | rfl
              · exact Or.inl (Or.inr ⟨hr, hxg⟩)
              · exact Or.inl (Or.inl hr)
              · exact Or.inr hr
          · exact Disjoint.union_left (hQ.disjoint hi12)
              ((hQ.disjoint hi2k.symm).mono_left Set.sdiff_subset)
        have hB1_ge : GameTheory.bundleMin Q v ≤ v B₁ :=
          (GameTheory.bundleMin_le Q v i₁).trans
            (hv.mono_of_isNonnegOn hnn Set.subset_union_left
              (Set.union_subset (hQ.subset i₁) (Set.sdiff_subset.trans (hQ.subset k)))
              (hM.subset (Set.union_subset (hQ.subset i₁) (Set.sdiff_subset.trans (hQ.subset k)))))
        have hB2_ge : GameTheory.bundleMin Q v ≤ v B₂ := GameTheory.bundleMin_le Q v i₂
        exact (le_min hB1_ge hB2_ge).trans (by
          rw [← bundleMin_pairAlloc]; exact bundleMin_le_mmsVal hMg_fin hB_alloc)
      let A := tripleAlloc {g} (P2 0) (P2 1)
      have hA : GameTheory.IsAllocationOn M A := by
        rw [isAllocationOn_tripleAlloc_iff]
        have hP2U : P2 0 ∪ P2 1 = M \ {g} := by
          rw [← hP2.iUnion_eq]; ext x
          simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two]
        refine ⟨?_, ?_, ?_, hP2.disjoint (by decide : (0 : Fin 2) ≠ 1)⟩
        · rw [Set.union_assoc, hP2U, Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hgM)]
        · exact disjoint_sdiff_self_right.mono_right (hP2.subset 0)
        · exact disjoint_sdiff_self_right.mono_right (hP2.subset 1)
      have hmms_nn := mmsVal_nonneg hM 3 hv hnn
      have h1e_le : 1 - ε ≤ 1 := by linarith
      refine ⟨A, hA, fun j ↦ ?_⟩
      fin_cases j
      · have hprop := mmsVal_le_propShare hM 3 hv
        simp only [propShare_def] at hprop
        simpa [A] using (by nlinarith : (1 - ε) * mmsVal M 3 v ≤ v {g})
      · have hres : (1 - ε) * mmsVal M 3 v ≤ v (P2 0) := by
          by_cases h1e : 0 ≤ 1 - ε
          · exact (mul_le_mul_of_nonneg_left hmms3_le_mms2 h1e).trans (hP2_approx 0)
          · have hnn0 : 0 ≤ v (P2 0) :=
              hv.nonneg_of_isNonnegOn hnn ((hP2.subset 0).trans hMg_sub)
                (hM.subset ((hP2.subset 0).trans hMg_sub))
            nlinarith
        simpa [A] using hres
      · have hres : (1 - ε) * mmsVal M 3 v ≤ v (P2 1) := by
          by_cases h1e : 0 ≤ 1 - ε
          · exact (mul_le_mul_of_nonneg_left hmms3_le_mms2 h1e).trans (hP2_approx 1)
          · have hnn1 : 0 ≤ v (P2 1) :=
              hv.nonneg_of_isNonnegOn hnn ((hP2.subset 1).trans hMg_sub)
                (hM.subset ((hP2.subset 1).trans hMg_sub))
            nlinarith
        simpa [A] using hres
    · -- All items have value < v(M)/3, so MMS(v, 3) ≥ v(M)/9; apply rounded 2D DP.
      push Not at hbig
      have hmms_lb : v M / 9 ≤ mmsVal M 3 v := by
        let B0 := tripleAlloc M ∅ ∅
        have hB0 : GameTheory.IsAllocationOn M B0 :=
          isAllocationOn_tripleAlloc_iff.mpr ⟨by simp, by simp, by simp, by simp⟩
        let P := realloc hM v B0
        have hP := realloc_isAllocationOn hM v hB0
        have hPefx := realloc_efxDominates hM hv hnn hB0
        have hPsum : v M = v (P 0) + v (P 1) + v (P 2) := by
          simpa [Fin.sum_univ_three, add_assoc] using hv.sum_of_isAllocationOn hP hM
        obtain ⟨kmin, hkmin⟩ := GameTheory.exists_eq_bundleMin P v
        have hgap : ∀ j : Fin 3, v (P j) ≤ v (P kmin) + v M / 3 := by
          intro j
          by_cases hemp : (P j).Nonempty
          · rcases hemp with ⟨g, hg⟩
            have hefx := (efxDominates_iff.mp (hPefx j kmin)) g hg
            rw [hv.sdiff_singleton (hP.subset j) (hP.finite hM j) hg] at hefx
            have hglt := hbig g (hP.subset j hg)
            linarith
          · rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, hv.empty]
            have hnn_k := hv.nonneg_of_isNonnegOn hnn (hP.subset kmin) (hP.finite hM kmin)
            linarith
        have hsum_le : v M ≤ 3 * v (P kmin) + 2 * (v M / 3) := by
          have h0 := hgap 0; have h1 := hgap 1; have h2 := hgap 2
          fin_cases kmin <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1 h2 ⊢ <;>
            linarith
        have hmin_ge : v M / 9 ≤ GameTheory.bundleMin P v := by
          rw [← hkmin]; linarith
        exact hmin_ge.trans (bundleMin_le_mmsVal hM hP)
      let Mf := hM.toFinset
      let L := Mf.toList
      have hLnd : L.Nodup := Finset.nodup_toList Mf
      have hLm : ∀ x, x ∈ L ↔ x ∈ M := fun x ↦ by simp [L, Mf]
      let m := Mf.card
      let K : ℕ := Nat.ceil (9 * (m : ℝ) / ε) + 1
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hK_ge : 9 * (m : ℝ) / ε ≤ (K : ℝ) := by
        have := Nat.le_ceil (9 * (m : ℝ) / ε)
        have h1 : (Nat.ceil (9 * (m : ℝ) / ε) : ℝ) ≤ (K : ℝ) := by
          dsimp only [K]; exact_mod_cast Nat.le_succ (Nat.ceil (9 * (m : ℝ) / ε))
        linarith
      let s : ℝ := (K : ℝ) / v M
      have hs_pos : 0 < s := div_pos hK_pos hVpos
      let w : α → ℕ := fun g ↦ Nat.floor (s * v {g})
      let W : ℕ := ∑ g ∈ Mf, w g
      obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 3 v
      let Q0f : Finset α := (hQ.finite hM 0).toFinset
      let Q1f : Finset α := (hQ.finite hM 1).toFinset
      let Q2f : Finset α := (hQ.finite hM 2).toFinset
      have hQ0L : ∀ x ∈ Q0f, x ∈ L := fun x hx ↦
        (hLm x).mpr (hQ.subset 0 ((Set.Finite.mem_toFinset _).mp hx))
      have hQ1L : ∀ x ∈ Q1f, x ∈ L := fun x hx ↦
        (hLm x).mpr (hQ.subset 1 ((Set.Finite.mem_toFinset _).mp hx))
      have hQ01_disj : Disjoint Q0f Q1f := by
        rw [Finset.disjoint_left]; intro x hx0 hx1
        exact Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 3) ≠ 1))
          ((Set.Finite.mem_toFinset _).mp hx0) ((Set.Finite.mem_toFinset _).mp hx1)
      have hQ02_disj : Disjoint Q0f Q2f := by
        rw [Finset.disjoint_left]; intro x hx0 hx2
        exact Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 3) ≠ 2))
          ((Set.Finite.mem_toFinset _).mp hx0) ((Set.Finite.mem_toFinset _).mp hx2)
      have hQ12_disj : Disjoint Q1f Q2f := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact Set.disjoint_left.mp (hQ.disjoint (by decide : (1 : Fin 3) ≠ 2))
          ((Set.Finite.mem_toFinset _).mp hx1) ((Set.Finite.mem_toFinset _).mp hx2)
      have hQ_union : Q0f ∪ Q1f ∪ Q2f = Mf := by
        ext x; simp only [Finset.mem_union, Q0f, Q1f, Q2f, Mf, Set.Finite.mem_toFinset]
        constructor
        · rintro ((h | h) | h)
          · exact hQ.subset 0 h
          · exact hQ.subset 1 h
          · exact hQ.subset 2 h
        · intro hx
          have : x ∈ ⋃ i, Q i := hQ.iUnion_eq.symm ▸ hx
          rcases Set.mem_iUnion.mp this with ⟨i, hi⟩
          fin_cases i
          · exact Or.inl (Or.inl hi)
          · exact Or.inl (Or.inr hi)
          · exact Or.inr hi
      have hW_Q : ∑ x ∈ Q0f, w x + ∑ x ∈ Q1f, w x + ∑ x ∈ Q2f, w x = W := by
        rw [← Finset.sum_union hQ01_disj,
          ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hQ02_disj, hQ12_disj⟩), hQ_union]
      have htab_ne : (dpTable3 w L).toFinset.Nonempty := by
        obtain ⟨T, hT⟩ := dpTable3_complete w L hLnd Q0f Q1f hQ0L hQ1L hQ01_disj
        exact ⟨(_, T), List.mem_toFinset.mpr hT⟩
      obtain ⟨pbest, hpbest_mem, hpbest_max⟩ :=
        Finset.exists_max_image (dpTable3 w L).toFinset
          (fun p : (ℕ × ℕ) × (Finset α × Finset α) ↦
            min p.1.1 (min p.1.2 (W - p.1.1 - p.1.2))) htab_ne
      rw [List.mem_toFinset] at hpbest_mem
      obtain ⟨hp1L, hp2L, hpdisj, hps1, hps2⟩ := dpTable3_valid w L hLnd pbest hpbest_mem
      have hp1M : pbest.2.1 ⊆ Mf :=
        fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr ((hLm x).mp (hp1L x hx))
      have hp2M : pbest.2.2 ⊆ Mf :=
        fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr ((hLm x).mp (hp2L x hx))
      let S3f : Finset α := Mf \ (pbest.2.1 ∪ pbest.2.2)
      have hW_S : pbest.1.1 + pbest.1.2 + ∑ x ∈ S3f, w x = W := by
        rw [← hps1, ← hps2, ← Finset.sum_union hpdisj,
          ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.union_subset hp1M hp2M)]
      let S1 : Set α := (pbest.2.1 : Set α)
      let S2 : Set α := (pbest.2.2 : Set α)
      let S3 : Set α := (S3f : Set α)
      have hS_alloc : GameTheory.IsAllocationOn M (tripleAlloc S1 S2 S3) := by
        rw [isAllocationOn_tripleAlloc_iff]
        refine ⟨?_, Finset.disjoint_coe.mpr hpdisj,
          Finset.disjoint_coe.mpr (Finset.disjoint_sdiff.mono_left Finset.subset_union_left),
          Finset.disjoint_coe.mpr (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)⟩
        ext x; simp only [S1, S2, S3, S3f, Finset.mem_coe, Set.mem_union, Finset.mem_sdiff,
          Finset.mem_union, Mf, Set.Finite.mem_toFinset]
        constructor
        · rintro ((h | h) | ⟨h, _⟩)
          · exact (hLm x).mp (hp1L x h)
          · exact (hLm x).mp (hp2L x h)
          · exact h
        · intro hx
          by_cases h12 : x ∈ pbest.2.1 ∨ x ∈ pbest.2.2
          · exact Or.inl h12
          · exact Or.inr ⟨hx, h12⟩
      obtain ⟨T_opt, hT_opt⟩ := dpTable3_complete w L hLnd Q0f Q1f hQ0L hQ1L hQ01_disj
      have hopt_le : min (∑ x ∈ Q0f, w x) (min (∑ x ∈ Q1f, w x) (∑ x ∈ Q2f, w x)) ≤
          min pbest.1.1 (min pbest.1.2 (∑ x ∈ S3f, w x)) := by
        have hraw := hpbest_max (_, T_opt) (List.mem_toFinset.mpr hT_opt)
        have hq : W - ∑ x ∈ Q0f, w x - ∑ x ∈ Q1f, w x = ∑ x ∈ Q2f, w x := by omega
        have hs' : W - pbest.1.1 - pbest.1.2 = ∑ x ∈ S3f, w x := by omega
        simpa [hq, hs'] using hraw
      have hreal_opt :
          min ((∑ x ∈ Q0f, w x : ℕ) : ℝ)
            (min ((∑ x ∈ Q1f, w x : ℕ) : ℝ) ((∑ x ∈ Q2f, w x : ℕ) : ℝ)) ≤
          min ((pbest.1.1 : ℕ) : ℝ)
            (min ((pbest.1.2 : ℕ) : ℝ) ((∑ x ∈ S3f, w x : ℕ) : ℝ)) := by
        exact_mod_cast hopt_le
      have hQ_bound : ∀ (Qf : Finset α) (j : Fin 3), (Qf : Set α) = Q j →
          s * mmsVal M 3 v - (m : ℝ) ≤ ((∑ x ∈ Qf, w x : ℕ) : ℝ) := by
        intro Qf j hQf
        have hsubM : (Qf : Set α) ⊆ M := hQf ▸ hQ.subset j
        have hfl := (floor_sum_bounds hM hv hnn (le_of_lt hs_pos) hsubM).1
        have hcard : (Qf.card : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast
            Finset.card_le_card (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (hsubM hx))
        have hmmsj : mmsVal M 3 v ≤ v (Qf : Set α) := by
          rw [hQf, hQeq]; exact GameTheory.bundleMin_le Q v j
        have hmul := mul_le_mul_of_nonneg_left hmmsj (le_of_lt hs_pos)
        have hcast : ((∑ x ∈ Qf, w x : ℕ) : ℝ) = ∑ x ∈ Qf, (w x : ℝ) := by push_cast; rfl
        linarith
      have hlb_nat : s * mmsVal M 3 v - (m : ℝ) ≤
          min ((pbest.1.1 : ℕ) : ℝ)
            (min ((pbest.1.2 : ℕ) : ℝ) ((∑ x ∈ S3f, w x : ℕ) : ℝ)) :=
        (le_min (hQ_bound Q0f 0 (Set.Finite.coe_toFinset _))
          (le_min (hQ_bound Q1f 1 (Set.Finite.coe_toFinset _))
            (hQ_bound Q2f 2 (Set.Finite.coe_toFinset _)))).trans hreal_opt
      have hms_le : (m : ℝ) / s ≤ ε * mmsVal M 3 v := by
        have h1 : (m : ℝ) / s = (m : ℝ) * v M / (K : ℝ) := by simp only [s, div_div_eq_mul_div]
        rw [h1, div_le_iff₀ hK_pos]
        have h2 : 9 * (m : ℝ) ≤ ε * (K : ℝ) := by linarith [(div_le_iff₀ hε).mp hK_ge]
        nlinarith [hmms_lb]
      have hfinish : ∀ (Sf : Finset α), (Sf : Set α) ⊆ M →
          s * mmsVal M 3 v - (m : ℝ) ≤ ((∑ x ∈ Sf, w x : ℕ) : ℝ) →
          (1 - ε) * mmsVal M 3 v ≤ v (Sf : Set α) := by
        intro Sf hSf hle
        have hfl := (floor_sum_bounds hM hv hnn (le_of_lt hs_pos) hSf).2
        have hcast : ((∑ x ∈ Sf, w x : ℕ) : ℝ) = ∑ x ∈ Sf, (w x : ℝ) := by push_cast; rfl
        have h1 : s * mmsVal M 3 v - (m : ℝ) ≤ v (Sf : Set α) * s := by linarith
        have h2 : (s * mmsVal M 3 v - (m : ℝ)) / s ≤ v (Sf : Set α) := (div_le_iff₀ hs_pos).mpr h1
        have h3 : (s * mmsVal M 3 v - (m : ℝ)) / s = mmsVal M 3 v - (m : ℝ) / s := by
          field_simp [ne_of_gt hs_pos]
        linarith
      refine ⟨tripleAlloc S1 S2 S3, hS_alloc, fun j ↦ ?_⟩
      fin_cases j
      · simpa [S1] using hfinish pbest.2.1 (fun x hx ↦ (hLm x).mp (hp1L x hx))
          (by rw [hps1]; exact hlb_nat.trans (min_le_left _ _))
      · simpa [S2] using hfinish pbest.2.2 (fun x hx ↦ (hLm x).mp (hp2L x hx))
          (by rw [hps2]; exact hlb_nat.trans ((min_le_right _ _).trans (min_le_left _ _)))
      · simpa [S3] using
          hfinish S3f (fun x hx ↦ (Set.Finite.mem_toFinset hM).mp (Finset.mem_sdiff.mp hx).1)
            (hlb_nat.trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- Explicit rounded-DP FPTAS for 3-agent chores makespan (`MMS(c, 3)`): returns a 3-allocation of
`M` where every bundle has cost at most `(1 + ε) * mmsChoresVal M 3 c` (`O(|M|³/ε²)`). -/
theorem exists_fptas_chores_mms3 {M : Set α} (hM : M.Finite) {c : Set α → ℝ}
    (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Fin 3 → Set α, GameTheory.IsAllocationOn M A ∧
      (∀ j, c (A j) ≤ (1 + ε) * mmsChoresVal M 3 c) := by
  classical
  by_cases hV0 : c M = 0
  · refine ⟨tripleAlloc M ∅ ∅,
      isAllocationOn_tripleAlloc_iff.mpr ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    have hmms_nn := mmsChoresVal_nonneg hM 3 hc hnn
    intro j
    fin_cases j
    · simpa [hV0] using (by nlinarith : (0 : ℝ) ≤ (1 + ε) * mmsChoresVal M 3 c)
    · simpa [hc.empty] using (by nlinarith : (0 : ℝ) ≤ (1 + ε) * mmsChoresVal M 3 c)
    · simpa [hc.empty] using (by nlinarith : (0 : ℝ) ≤ (1 + ε) * mmsChoresVal M 3 c)
  · have hVpos : 0 < c M :=
      lt_of_le_of_ne (hc.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
    have hmms_lb : c M / 3 ≤ mmsChoresVal M 3 c := by
      simpa [propShare_def] using propShare_le_mmsChoresVal hM 3 hc
    let Mf := hM.toFinset
    let L := Mf.toList
    have hLnd : L.Nodup := Finset.nodup_toList Mf
    have hLm : ∀ x, x ∈ L ↔ x ∈ M := fun x ↦ by simp [L, Mf]
    let m := Mf.card
    let K : ℕ := Nat.ceil (3 * (m : ℝ) / ε) + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hK_ge : 3 * (m : ℝ) / ε ≤ (K : ℝ) := by
      have := Nat.le_ceil (3 * (m : ℝ) / ε)
      have h1 : (Nat.ceil (3 * (m : ℝ) / ε) : ℝ) ≤ (K : ℝ) := by
        dsimp only [K]; exact_mod_cast Nat.le_succ (Nat.ceil (3 * (m : ℝ) / ε))
      linarith
    let s : ℝ := (K : ℝ) / c M
    have hs_pos : 0 < s := div_pos hK_pos hVpos
    let w : α → ℕ := fun g ↦ Nat.floor (s * c {g})
    let W : ℕ := ∑ g ∈ Mf, w g
    obtain ⟨Q, hQ, hQeq⟩ := exists_chores_mms_partition hM 3 c
    let Q0f : Finset α := (hQ.finite hM 0).toFinset
    let Q1f : Finset α := (hQ.finite hM 1).toFinset
    let Q2f : Finset α := (hQ.finite hM 2).toFinset
    have hQ0L : ∀ x ∈ Q0f, x ∈ L := fun x hx ↦
      (hLm x).mpr (hQ.subset 0 ((Set.Finite.mem_toFinset _).mp hx))
    have hQ1L : ∀ x ∈ Q1f, x ∈ L := fun x hx ↦
      (hLm x).mpr (hQ.subset 1 ((Set.Finite.mem_toFinset _).mp hx))
    have hQ01_disj : Disjoint Q0f Q1f := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      exact Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 3) ≠ 1))
        ((Set.Finite.mem_toFinset _).mp hx0) ((Set.Finite.mem_toFinset _).mp hx1)
    have hQ02_disj : Disjoint Q0f Q2f := by
      rw [Finset.disjoint_left]; intro x hx0 hx2
      exact Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 3) ≠ 2))
        ((Set.Finite.mem_toFinset _).mp hx0) ((Set.Finite.mem_toFinset _).mp hx2)
    have hQ12_disj : Disjoint Q1f Q2f := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact Set.disjoint_left.mp (hQ.disjoint (by decide : (1 : Fin 3) ≠ 2))
        ((Set.Finite.mem_toFinset _).mp hx1) ((Set.Finite.mem_toFinset _).mp hx2)
    have hQ_union : Q0f ∪ Q1f ∪ Q2f = Mf := by
      ext x; simp only [Finset.mem_union, Q0f, Q1f, Q2f, Mf, Set.Finite.mem_toFinset]
      constructor
      · rintro ((h | h) | h)
        · exact hQ.subset 0 h
        · exact hQ.subset 1 h
        · exact hQ.subset 2 h
      · intro hx
        have : x ∈ ⋃ i, Q i := hQ.iUnion_eq.symm ▸ hx
        rcases Set.mem_iUnion.mp this with ⟨i, hi⟩
        fin_cases i
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
    have hW_Q : ∑ x ∈ Q0f, w x + ∑ x ∈ Q1f, w x + ∑ x ∈ Q2f, w x = W := by
      rw [← Finset.sum_union hQ01_disj,
        ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hQ02_disj, hQ12_disj⟩), hQ_union]
    have htab_ne : (dpTable3 w L).toFinset.Nonempty := by
      obtain ⟨T, hT⟩ := dpTable3_complete w L hLnd Q0f Q1f hQ0L hQ1L hQ01_disj
      exact ⟨(_, T), List.mem_toFinset.mpr hT⟩
    obtain ⟨pbest, hpbest_mem, hpbest_min⟩ :=
      Finset.exists_min_image (dpTable3 w L).toFinset
        (fun p : (ℕ × ℕ) × (Finset α × Finset α) ↦
          max p.1.1 (max p.1.2 (W - p.1.1 - p.1.2))) htab_ne
    rw [List.mem_toFinset] at hpbest_mem
    obtain ⟨hp1L, hp2L, hpdisj, hps1, hps2⟩ := dpTable3_valid w L hLnd pbest hpbest_mem
    have hp1M : pbest.2.1 ⊆ Mf := fun x hx ↦
      (Set.Finite.mem_toFinset hM).mpr ((hLm x).mp (hp1L x hx))
    have hp2M : pbest.2.2 ⊆ Mf := fun x hx ↦
      (Set.Finite.mem_toFinset hM).mpr ((hLm x).mp (hp2L x hx))
    let S3f : Finset α := Mf \ (pbest.2.1 ∪ pbest.2.2)
    have hW_S : pbest.1.1 + pbest.1.2 + ∑ x ∈ S3f, w x = W := by
      rw [← hps1, ← hps2, ← Finset.sum_union hpdisj,
        ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.union_subset hp1M hp2M)]
    let S1 : Set α := (pbest.2.1 : Set α)
    let S2 : Set α := (pbest.2.2 : Set α)
    let S3 : Set α := (S3f : Set α)
    have hS_alloc : GameTheory.IsAllocationOn M (tripleAlloc S1 S2 S3) := by
      rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨?_, Finset.disjoint_coe.mpr hpdisj,
        Finset.disjoint_coe.mpr (Finset.disjoint_sdiff.mono_left Finset.subset_union_left),
        Finset.disjoint_coe.mpr (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)⟩
      ext x; simp only [S1, S2, S3, S3f, Finset.mem_coe, Set.mem_union, Finset.mem_sdiff,
        Finset.mem_union, Mf, Set.Finite.mem_toFinset]
      constructor
      · rintro ((h | h) | ⟨h, _⟩)
        · exact (hLm x).mp (hp1L x h)
        · exact (hLm x).mp (hp2L x h)
        · exact h
      · intro hx
        by_cases h12 : x ∈ pbest.2.1 ∨ x ∈ pbest.2.2
        · exact Or.inl h12
        · exact Or.inr ⟨hx, h12⟩
    obtain ⟨T_opt, hT_opt⟩ := dpTable3_complete w L hLnd Q0f Q1f hQ0L hQ1L hQ01_disj
    have hopt_le : max pbest.1.1 (max pbest.1.2 (∑ x ∈ S3f, w x)) ≤
        max (∑ x ∈ Q0f, w x) (max (∑ x ∈ Q1f, w x) (∑ x ∈ Q2f, w x)) := by
      have hraw := hpbest_min (_, T_opt) (List.mem_toFinset.mpr hT_opt)
      have hq : W - ∑ x ∈ Q0f, w x - ∑ x ∈ Q1f, w x = ∑ x ∈ Q2f, w x := by omega
      have hs' : W - pbest.1.1 - pbest.1.2 = ∑ x ∈ S3f, w x := by omega
      simpa [hq, hs'] using hraw
    have hreal_opt :
        max ((pbest.1.1 : ℕ) : ℝ)
          (max ((pbest.1.2 : ℕ) : ℝ) ((∑ x ∈ S3f, w x : ℕ) : ℝ)) ≤
        max ((∑ x ∈ Q0f, w x : ℕ) : ℝ)
          (max ((∑ x ∈ Q1f, w x : ℕ) : ℝ) ((∑ x ∈ Q2f, w x : ℕ) : ℝ)) := by
      exact_mod_cast hopt_le
    have hQ_ub : ∀ (Qf : Finset α) (j : Fin 3), (Qf : Set α) = Q j →
        ((∑ x ∈ Qf, w x : ℕ) : ℝ) ≤ s * mmsChoresVal M 3 c := by
      intro Qf j hQf
      have hsubM : (Qf : Set α) ⊆ M := hQf ▸ hQ.subset j
      have hfl := (floor_sum_bounds hM hc hnn (le_of_lt hs_pos) hsubM).2
      have hmmsj : c (Qf : Set α) ≤ mmsChoresVal M 3 c := by
        rw [hQf, hQeq]; exact le_bundleMax Q c j
      have hmul := mul_le_mul_of_nonneg_left hmmsj (le_of_lt hs_pos)
      have hcast : ((∑ x ∈ Qf, w x : ℕ) : ℝ) = ∑ x ∈ Qf, (w x : ℝ) := by push_cast; rfl
      linarith
    have hub_nat :
        max ((pbest.1.1 : ℕ) : ℝ)
          (max ((pbest.1.2 : ℕ) : ℝ) ((∑ x ∈ S3f, w x : ℕ) : ℝ)) ≤
        s * mmsChoresVal M 3 c :=
      hreal_opt.trans (max_le (hQ_ub Q0f 0 (Set.Finite.coe_toFinset _))
        (max_le (hQ_ub Q1f 1 (Set.Finite.coe_toFinset _))
          (hQ_ub Q2f 2 (Set.Finite.coe_toFinset _))))
    have hms_le : (m : ℝ) / s ≤ ε * mmsChoresVal M 3 c := by
      have h1 : (m : ℝ) / s = (m : ℝ) * c M / (K : ℝ) := by simp only [s, div_div_eq_mul_div]
      rw [h1, div_le_iff₀ hK_pos]
      have h2 : 3 * (m : ℝ) ≤ ε * (K : ℝ) := by linarith [(div_le_iff₀ hε).mp hK_ge]
      nlinarith [hmms_lb]
    have hfinish : ∀ (Sf : Finset α), (Sf : Set α) ⊆ M →
        ((∑ x ∈ Sf, w x : ℕ) : ℝ) ≤ s * mmsChoresVal M 3 c →
        c (Sf : Set α) ≤ (1 + ε) * mmsChoresVal M 3 c := by
      intro Sf hSf hle
      have hfl := (floor_sum_bounds hM hc hnn (le_of_lt hs_pos) hSf).1
      have hcard : (Sf.card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (hSf hx))
      have hcast : ((∑ x ∈ Sf, w x : ℕ) : ℝ) = ∑ x ∈ Sf, (w x : ℝ) := by push_cast; rfl
      have h1 : c (Sf : Set α) * s ≤ s * mmsChoresVal M 3 c + (m : ℝ) := by linarith
      have h2 : c (Sf : Set α) ≤ (s * mmsChoresVal M 3 c + (m : ℝ)) / s :=
        (le_div_iff₀ hs_pos).mpr h1
      have h3 : (s * mmsChoresVal M 3 c + (m : ℝ)) / s = mmsChoresVal M 3 c + (m : ℝ) / s := by
        field_simp [ne_of_gt hs_pos]
      linarith
    refine ⟨tripleAlloc S1 S2 S3, hS_alloc, fun j ↦ ?_⟩
    fin_cases j
    · simpa [S1] using hfinish pbest.2.1 (fun x hx ↦ (hLm x).mp (hp1L x hx))
        (by rw [hps1]; exact (le_max_left _ _).trans hub_nat)
    · simpa [S2] using hfinish pbest.2.2 (fun x hx ↦ (hLm x).mp (hp2L x hx))
        (by rw [hps2]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hub_nat)
    · simpa [S3] using
        hfinish S3f (fun x hx ↦ (Set.Finite.mem_toFinset hM).mp (Finset.mem_sdiff.mp hx).1)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hub_nat)

/-- Corollary H.2 (`cor:chores-immx-fptas`, unconditional FPTAS version): for any `ε > 0` and
three agents with additive chore cost functions, the rounded-DP FPTAS combined with the 3-agent
chores IMMX construction yields a `(1 + ε)-IMMX` allocation. -/
theorem corollary_chores_immx_fptas {M : Set α} (hM : M.Finite)
    {c : Fin 3 → Set α → ℝ}
    (hc : ∀ i, GameTheory.IsAdditiveOn M (c i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (c i))
    {d s ch : Fin 3} (hds : d ≠ s) (hdch : d ≠ ch) (hsch : s ≠ ch)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Fin 3 → Set α, GameTheory.IsAllocationOn M X ∧
      c d (X d) ≤ (1 + ε) * mmsChoresVal M 3 (c d) ∧
      c ch (X ch) ≤ propShare M 3 (c ch) ∧
      (c s (X s) ≤ propShare M 3 (c s) ∨ IsChoresEFXSatisfied (c s) X s) ∧
      IsChoresEpsIMMX M 3 c ε X := by
  obtain ⟨P, hP, hP_approx⟩ := exists_fptas_chores_mms3 hM (hc d) (hnn d) hε
  exact corollary_chores_immx_approx hM hc hnn hds hdch hsch (le_of_lt hε) hP hP_approx

end RoundedDP

/-! ### Theorem C.2 (`lem:min-ptas`): Refined Guarantee of 2-Agent `PTAS_ALG` -/

section PTASAlgRefined

variable {α : Type*}

/-- Suffix-of-tail family `F_{m, 2}` for a non-increasing sorted list `w` of `M` and top-`k`
cutoff: a 2-partition `(B₁, B₂)` of `M` belongs to `ptasFamily w k` if `B₁ ∩ tail` is a suffix
of `w.drop k`. -/
def ptasFamily (w : List α) (k : ℕ) : Set (Fin 2 → Set α) :=
  {A | GameTheory.IsAllocationOn {x | x ∈ w} A ∧
    ∃ (U : Set α) (r : ℕ), U ⊆ {x | x ∈ w.take k} ∧
      A 0 = U ∪ {x | x ∈ (w.drop k).drop r}}

lemma mem_ptasFamily_isAllocationOn {w : List α} {k : ℕ} {A : Fin 2 → Set α}
    (hA : A ∈ ptasFamily w k) : GameTheory.IsAllocationOn {x | x ∈ w} A := hA.1

/-- The share value `PTAS(ε)_i = max_{(B₁, B₂) ∈ F_{m, 2}} min(v(B₁), v(B₂))`. -/
noncomputable def ptasVal {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (k : ℕ) : ℝ :=
  GameTheory.maximinShare (ptasFamily (sortedItems hM v) k) v

/-- Theorem C.2 (`lem:min-ptas`, Appendix C.4): In the 2-agent additive setting, for `ε > 0` and
`k = ⌈3 / (2ε)⌉`, the share `PTAS(ε)_i` (attained by a partition in `F_{m, 2}`) satisfies
`PTAS(ε)_i ≥ min(MMS_i, PROP_i * (1 - 1/(k+1))) ≥ min(MMS_i, PROP_i * (1 - ε))`. -/
theorem theorem_min_ptas {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {ε : ℝ} (hε : 0 < ε) :
    let k : ℕ := Nat.ceil (3 / (2 * ε))
    ∃ A ∈ ptasFamily (sortedItems hM v) k,
      min (mmsVal M 2 v) (propShare M 2 v * (1 - 1 / ((k : ℝ) + 1))) ≤
        GameTheory.bundleMin A v ∧
      min (mmsVal M 2 v) (propShare M 2 v * (1 - ε)) ≤
        min (mmsVal M 2 v) (propShare M 2 v * (1 - 1 / ((k : ℝ) + 1))) ∧
      GameTheory.bundleMin A v ≤ ptasVal hM v k := by
  classical
  intro k
  let w := sortedItems hM v
  have hwM : {x | x ∈ w} = M := Set.ext (mem_sortedItems_iff hM v)
  have hw_nd : w.Nodup := sortedItems_nodup hM v
  have hw_pw : w.Pairwise (fun x y ↦ v {y} ≤ v {x}) := sortedItems_pairwise hM v
  let Z : Set α := {x | x ∈ w.take k}
  let S : Set α := {x | x ∈ w.drop k}
  have hZ_sub : Z ⊆ M := fun x hx ↦ (mem_sortedItems_iff hM v x).mp (List.mem_of_mem_take hx)
  have hS_sub : S ⊆ M := fun x hx ↦ (mem_sortedItems_iff hM v x).mp (List.mem_of_mem_drop hx)
  have hZS_union : Z ∪ S = M := by
    rw [← hwM]; ext x
    simp only [Z, S, Set.mem_union, Set.mem_ofPred_eq, ← List.mem_append, List.take_append_drop]
  have hZS_disj : Disjoint Z S := by
    rw [Set.disjoint_left]
    intro x hxZ hxS
    have hnd_app : (w.take k ++ w.drop k).Nodup := by rwa [List.take_append_drop]
    exact (List.nodup_append.mp hnd_app).2.2 x hxZ x hxS rfl
  have hfam_fin : (ptasFamily w k).Finite :=
    (allocs_finite hM).subset fun A hA ↦ mem_allocs_iff.mpr (by simpa [hwM] using hA.1)
  -- Second inequality: `1 - ε ≤ 1 - 1/(k+1)` since `k ≥ 3/(2ε)`.
  have hk_ineq : 1 - ε ≤ 1 - 1 / ((k : ℝ) + 1) := by
    have hk_ge : 3 / (2 * ε) ≤ (k : ℝ) := Nat.le_ceil _
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinv : 1 / ((k : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ hk1_pos]
      have h32 : 3 / 2 ≤ ε * (k : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hk_ge
        linarith
      nlinarith
    linarith
  have hprop_nn : 0 ≤ propShare M 2 v := by
    rw [propShare_def]
    exact div_nonneg (hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (by norm_num)
  have hsec_ineq :
      min (mmsVal M 2 v) (propShare M 2 v * (1 - ε)) ≤
        min (mmsVal M 2 v) (propShare M 2 v * (1 - 1 / ((k : ℝ) + 1))) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_left hk_ineq hprop_nn)
  -- Pick `U* ⊆ Z` maximizing `v U` subject to `v U ≤ v M / 2`.
  let Zf : Finset α := (hM.subset hZ_sub).toFinset
  let cands := Zf.powerset.filter (fun U : Finset α ↦ v (U : Set α) ≤ v M / 2)
  have hcands_ne : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp only [Finset.coe_empty, hv.empty]
    linarith [hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM]
  obtain ⟨Uf, hUf_mem, hUf_max⟩ := Finset.exists_max_image cands (fun U ↦ v (U : Set α)) hcands_ne
  have hUf_subZ : (Uf : Set α) ⊆ Z := by
    intro x hx
    exact (Set.Finite.mem_toFinset _).mp
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hUf_mem).1 hx)
  have hUf_le : v (Uf : Set α) ≤ v M / 2 := (Finset.mem_filter.mp hUf_mem).2
  let U : Set α := (Uf : Set α)
  -- Helper to construct the `F_{m, 2}` partition for any suffix index `r`.
  let mkPart : ℕ → (Fin 2 → Set α) := fun r ↦
    let B0 := U ∪ {x | x ∈ (w.drop k).drop r}
    pairAlloc B0 (M \ B0)
  have hmk_mem : ∀ r, mkPart r ∈ ptasFamily w k := by
    intro r
    have hB0_sub : U ∪ {x | x ∈ (w.drop k).drop r} ⊆ M :=
      Set.union_subset (hUf_subZ.trans hZ_sub)
        (fun x hx ↦ hS_sub (List.mem_of_mem_drop hx))
    refine ⟨?_, U, r, hUf_subZ, by simp [mkPart]⟩
    rw [hwM, isAllocationOn_pairAlloc_iff]
    exact ⟨Set.union_sdiff_cancel hB0_sub, disjoint_sdiff_self_right⟩
  by_cases hfull : v (U ∪ S) ≤ v M / 2
  · -- Case 1: `r = 0`, `B0 = U ∪ S` already beats `MMS(v, 2)`.
    have hA_eq : (mkPart 0) 0 = U ∪ S := by simp [mkPart, S]
    have hUS_sub : U ∪ S ⊆ M := Set.union_subset (hUf_subZ.trans hZ_sub) hS_sub
    have hmms_le : mmsVal M 2 v ≤ v (U ∪ S) := by
      obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 2 v
      rw [hQeq]
      have hQsum : v M = v (Q 0) + v (Q 1) := by
        simpa [Fin.sum_univ_two] using hv.sum_of_isAllocationOn hQ hM
      obtain ⟨j, hj_le⟩ : ∃ j : Fin 2, v (Q j) ≤ v M / 2 := by
        rcases le_total (v (Q 0)) (v (Q 1)) with h01 | h10
        · exact ⟨0, by linarith⟩
        · exact ⟨1, by linarith⟩
      let QjZ : Finset α :=
        ((hQ.finite hM j).subset (Set.inter_subset_left (t := Z))).toFinset
      have hQjZ_mem : QjZ ∈ cands := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro x hx
          exact (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp hx).2
        · have hsub : (QjZ : Set α) ⊆ Q j := by
            rw [Set.Finite.coe_toFinset]; exact Set.inter_subset_left
          exact (hv.mono_of_isNonnegOn hnn hsub (hQ.subset j) (hQ.finite hM j)).trans hj_le
      have hleU : v (Q j ∩ Z) ≤ v U := by
        have := hUf_max QjZ hQjZ_mem
        simpa [QjZ, U] using this
      have hQj_decomp : Q j = (Q j ∩ Z) ∪ (Q j ∩ S) := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff]
        constructor
        · intro hx
          have : x ∈ Z ∪ S := hZS_union.symm ▸ hQ.subset j hx
          exact this.elim (fun hz ↦ Or.inl ⟨hx, hz⟩) (fun hs ↦ Or.inr ⟨hx, hs⟩)
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hQj_val : v (Q j) = v (Q j ∩ Z) + v (Q j ∩ S) := by
        conv_lhs => rw [hQj_decomp]
        exact hv.union (Set.inter_subset_right.trans hZ_sub) (Set.inter_subset_right.trans hS_sub)
          (hM.subset (Set.inter_subset_right.trans hZ_sub))
          (hM.subset (Set.inter_subset_right.trans hS_sub))
          (hZS_disj.mono Set.inter_subset_right Set.inter_subset_right)
      have hUS_val : v (U ∪ S) = v U + v S :=
        hv.union (hUf_subZ.trans hZ_sub) hS_sub (hM.subset (hUf_subZ.trans hZ_sub))
          (hM.subset hS_sub) (hZS_disj.mono_left hUf_subZ)
      have hS_ge : v (Q j ∩ S) ≤ v S :=
        hv.mono_of_isNonnegOn hnn Set.inter_subset_right hS_sub (hM.subset hS_sub)
      exact (GameTheory.bundleMin_le Q v j).trans (by linarith)
    refine ⟨mkPart 0, hmk_mem 0, ?_, hsec_ineq,
      GameTheory.bundleMin_le_maximinShare hfam_fin (hmk_mem 0)⟩
    refine (min_le_left _ _).trans ?_
    rw [GameTheory.le_bundleMin_iff]
    intro j
    fin_cases j
    · simpa [hA_eq] using hmms_le
    · have hsum : v (U ∪ S) + v (M \ (U ∪ S)) = v M := by
        rw [← hv.union hUS_sub Set.sdiff_subset (hM.subset hUS_sub) (hM.subset Set.sdiff_subset)
          disjoint_sdiff_self_right, Set.union_sdiff_cancel hUS_sub]
      have hA1 : mkPart 0 1 = M \ (U ∪ S) := by simp [mkPart, S]
      simpa [hA1] using (by linarith : mmsVal M 2 v ≤ v (M \ (U ∪ S)))
  · -- Case 2: `v (U ∪ S) > v M / 2`. Note `S` is nonempty so `w.length > k`, hence `k ≤ w.length`.
    push Not at hfull
    let tail := w.drop k
    have htail_len : 0 < tail.length := by
      by_contra h0
      have hnil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hS_emp : S = ∅ := by simp [S, tail, hnil]
      rw [hS_emp, Set.union_empty] at hfull
      linarith
    have hk_le_len : k ≤ w.length := by
      have : tail.length = w.length - k := List.length_drop
      omega
    -- Every `e ∈ S` has `v {e} ≤ v M / (k + 1)` since `w` is sorted non-increasingly.
    have he_ub : ∀ e ∈ S, v {e} ≤ v M / ((k : ℝ) + 1) := by
      intro e heS
      have hZcard : (w.take k).length = k := List.length_take_of_le hk_le_len
      have hZ_ge : ∀ x ∈ Z, v {e} ≤ v {x} := by
        intro x hxZ
        rcases List.getElem_of_mem hxZ with ⟨ix, hix, hgetx⟩
        rcases List.getElem_of_mem heS with ⟨ie, hie, hgete⟩
        have hix_w : ix < w.length := lt_of_lt_of_le hix (by omega)
        have hie_w : k + ie < w.length := by
          have : (w.drop k).length = w.length - k := List.length_drop
          omega
        have hpw := List.pairwise_iff_getElem.mp hw_pw ix (k + ie) hix_w hie_w (by omega)
        have hx_eq : w[ix] = x := by rw [← hgetx, List.getElem_take]
        have he_eq : w[k + ie] = e := by rw [← hgete, List.getElem_drop]
        rwa [hx_eq, he_eq] at hpw
      have hZ_sum : (k : ℝ) * v {e} ≤ v Z := by
        have hZfin := hM.subset hZ_sub
        rw [(GameTheory.isAdditiveOn_iff.mp hv) hZ_sub hZfin]
        have hcardZ : hZfin.toFinset.card = k := by
          have hset : hZfin.toFinset = (w.take k).toFinset := by
            ext x; simp [Z]
          rw [hset, List.toFinset_card_of_nodup (hw_nd.take), hZcard]
        have hsum_ge : ∑ _x ∈ hZfin.toFinset, v {e} ≤ ∑ x ∈ hZfin.toFinset, v {x} :=
          Finset.sum_le_sum fun x hx ↦ hZ_ge x ((Set.Finite.mem_toFinset _).mp hx)
        simpa [Finset.sum_const, nsmul_eq_mul, hcardZ] using hsum_ge
      have he_notZ : e ∉ Z := fun h ↦ Set.disjoint_left.mp hZS_disj h heS
      have hZe_sub : insert e Z ⊆ M := Set.insert_subset (hS_sub heS) hZ_sub
      have hZe_val : v (insert e Z) = v {e} + v Z :=
        hv.insert_of_notMem hZ_sub (hM.subset hZ_sub) (hS_sub heS) he_notZ
      have hZe_le_M : v (insert e Z) ≤ v M := hv.mono_of_isNonnegOn hnn hZe_sub Set.Subset.rfl hM
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
    -- Sweep suffix index `r` from `0` to `tail.length`; at `r = 0`, `v (B0 0) > v M / 2`, while at
    -- `r = tail.length`, `v (B0 tail.length) = v U ≤ v M / 2`. Find largest `r` with `v > v M / 2`.
    let f : ℕ → ℝ := fun r ↦ v (U ∪ {x | x ∈ tail.drop r})
    have hf0 : v M / 2 < f 0 := by simpa [f, tail, S] using hfull
    have hfn : f tail.length ≤ v M / 2 := by
      have : tail.drop tail.length = [] := List.drop_eq_nil_of_le le_rfl
      simpa [f, this] using hUf_le
    -- Find `r < tail.length` with `v M / 2 < f r` and `f (r + 1) ≤ v M / 2`.
    have hex_r : ∃ r < tail.length, v M / 2 < f r ∧ f (r + 1) ≤ v M / 2 := by
      let idx := (Finset.range tail.length).filter (fun r ↦ v M / 2 < f r)
      have hne : idx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htail_len, hf0⟩⟩
      obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image idx id hne
      have hr_lt : r < tail.length := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
      have hr_gt : v M / 2 < f r := (Finset.mem_filter.mp hr_mem).2
      refine ⟨r, hr_lt, hr_gt, ?_⟩
      by_cases hlast : r + 1 = tail.length
      · rw [hlast]; exact hfn
      · have hlt' : r + 1 < tail.length := by omega
        by_contra hgt'
        push Not at hgt'
        have hmem' : r + 1 ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', hgt'⟩
        have hle' := hr_max (r + 1) hmem'
        dsimp only [id] at hle'
        omega
    rcases hex_r with ⟨r, hr_lt, hfr_gt, hfr1_le⟩
    set e := tail[r]
    have heS : e ∈ S := List.getElem_mem hr_lt
    have hdrop_eq : tail.drop r = e :: tail.drop (r + 1) := List.drop_eq_getElem_cons hr_lt
    have he_not_in : e ∉ U ∪ {x | x ∈ tail.drop (r + 1)} := by
      rintro (heU | hed)
      · exact Set.disjoint_left.mp hZS_disj (hUf_subZ heU) heS
      · have hnd_drop : (tail.drop r).Nodup := hw_nd.drop.drop
        rw [hdrop_eq, List.nodup_cons] at hnd_drop
        exact hnd_drop.1 hed
    have hstep_set : U ∪ {x | x ∈ tail.drop r} = insert e (U ∪ {x | x ∈ tail.drop (r + 1)}) := by
      ext x
      simp only [hdrop_eq, List.mem_cons, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
      tauto
    have hsub_r1 : U ∪ {x | x ∈ tail.drop (r + 1)} ⊆ M :=
      Set.union_subset (hUf_subZ.trans hZ_sub) (fun x hx ↦ hS_sub (List.mem_of_mem_drop hx))
    have hfr_eq : f r = v {e} + f (r + 1) := by
      dsimp only [f]
      rw [hstep_set]
      exact hv.insert_of_notMem hsub_r1 (hM.subset hsub_r1) (hS_sub heS) he_not_in
    -- Compare `mkPart r` (min = `v M - f r`) and `mkPart (r + 1)` (min = `f (r + 1)`).
    have hsum_mins : (v M - f r) + f (r + 1) = v M - v {e} := by linarith
    have hbound : propShare M 2 v * (1 - 1 / ((k : ℝ) + 1)) ≤ max (v M - f r) (f (r + 1)) := by
      have he_le := he_ub e heS
      simp only [propShare_def]
      have hhalf : (v M - v {e}) / 2 ≤ max (v M - f r) (f (r + 1)) := by
        rcases le_total (v M - f r) (f (r + 1)) with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      have hmul : v M / 2 * (1 - 1 / ((k : ℝ) + 1)) = (v M - v M / ((k : ℝ) + 1)) / 2 := by ring
      linarith
    have hmin_mk : ∀ t, GameTheory.bundleMin (mkPart t) v = min (f t) (v M - f t) := by
      intro t
      have hsub : U ∪ {x | x ∈ tail.drop t} ⊆ M :=
        Set.union_subset (hUf_subZ.trans hZ_sub) (fun x hx ↦ hS_sub (List.mem_of_mem_drop hx))
      have hsum : f t + v (M \ (U ∪ {x | x ∈ tail.drop t})) = v M := by
        dsimp only [f]
        rw [← hv.union hsub Set.sdiff_subset (hM.subset hsub) (hM.subset Set.sdiff_subset)
          disjoint_sdiff_self_right, Set.union_sdiff_cancel hsub]
      have hdiff : v (M \ (U ∪ {x | x ∈ tail.drop t})) = v M - f t := by linarith
      dsimp only [mkPart]
      rw [bundleMin_pairAlloc]
      change min (f t) (v (M \ (U ∪ {x | x ∈ tail.drop t}))) = min (f t) (v M - f t)
      rw [hdiff]
    rcases le_total (v M - f r) (f (r + 1)) with hle | hle
    · refine ⟨mkPart (r + 1), hmk_mem (r + 1), ?_, hsec_ineq,
        GameTheory.bundleMin_le_maximinShare hfam_fin (hmk_mem (r + 1))⟩
      rw [hmin_mk (r + 1)]
      have hmin1 : min (f (r + 1)) (v M - f (r + 1)) = f (r + 1) := min_eq_left (by linarith)
      rw [hmin1]
      rw [max_eq_right hle] at hbound
      exact (min_le_right _ _).trans hbound
    · refine ⟨mkPart r, hmk_mem r, ?_, hsec_ineq,
        GameTheory.bundleMin_le_maximinShare hfam_fin (hmk_mem r)⟩
      rw [hmin_mk r]
      have hmin0 : min (f r) (v M - f r) = v M - f r := min_eq_right (by linarith)
      rw [hmin0]
      rw [max_eq_left hle] at hbound
      exact (min_le_right _ _).trans hbound

end PTASAlgRefined

/-! ### Section B.4 (`sec:fptaspolynomial`): Integral Valuations Yield Exact MMS via FPTAS -/

section IntegralExactMMS

variable {α : Type*}

/-- Section B.4 (`sec:fptaspolynomial`): If all item values are nonnegative integers with total
value `W = v M > 0`, then any `(1 - 1 / (10 * W))`-approximate MMS partition is an **exact** MMS
partition (because the additive error is strictly less than `1`). -/
theorem exact_mms_of_integral_approx {M : Set α} (hM : M.Finite) {n : ℕ} [NeZero n]
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (_hnn : GameTheory.IsNonnegOn M v)
    (hint : ∀ g ∈ M, ∃ k : ℕ, v {g} = (k : ℝ))
    (hWpos : 0 < v M) {A : Fin n → Set α} (hA : GameTheory.IsAllocationOn M A)
    (happrox : ∀ j, (1 - 1 / (10 * v M)) * mmsVal M n v ≤ v (A j)) :
    ∀ j, mmsVal M n v ≤ v (A j) := by
  have hint_sub : ∀ S : Set α, S ⊆ M → ∃ k : ℕ, v S = (k : ℝ) := by
    intro S hSM
    have hSf := hM.subset hSM
    rw [(GameTheory.isAdditiveOn_iff.mp hv) hSM hSf]
    have hchoose : ∀ g ∈ hSf.toFinset, ∃ k : ℕ, v {g} = (k : ℝ) :=
      fun g hg ↦ hint g (hSM ((Set.Finite.mem_toFinset _).mp hg))
    classical
    refine ⟨∑ g ∈ hSf.toFinset, if h : g ∈ M then Classical.choose (hint g h) else 0, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hgM : g ∈ M := hSM ((Set.Finite.mem_toFinset _).mp hg)
    simp only [hgM, ↓reduceDIte]
    exact Classical.choose_spec (hint g hgM)
  obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM n v
  obtain ⟨kQ, hkQ⟩ := GameTheory.exists_eq_bundleMin Q v
  obtain ⟨m_int, hm_int⟩ := hint_sub (Q kQ) (hQ.subset kQ)
  have hmms_int : mmsVal M n v = (m_int : ℝ) := by rw [hQeq, ← hkQ, hm_int]
  have hmms_le_W : mmsVal M n v ≤ v M := by
    have h1 := mmsVal_le_propShare hM n hv
    simp only [propShare_def] at h1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
    have hdiv : v M / (n : ℝ) ≤ v M := div_le_self (le_of_lt hWpos) hn_ge1
    exact h1.trans hdiv
  have herr : (1 / (10 * v M)) * mmsVal M n v < 1 := by
    have h1 : (1 / (10 * v M)) * mmsVal M n v ≤ (1 / (10 * v M)) * v M :=
      mul_le_mul_of_nonneg_left hmms_le_W (by positivity)
    have h2 : (1 / (10 * v M)) * v M = 1 / 10 := by field_simp [ne_of_gt hWpos]
    linarith
  intro j
  obtain ⟨a_int, ha_int⟩ := hint_sub (A j) (hA.subset j)
  have hge := happrox j
  rw [hmms_int, ha_int] at hge ⊢
  have hgt : (m_int : ℝ) - 1 < (a_int : ℝ) := by
    rw [hmms_int] at herr
    linarith
  have hnat : m_int ≤ a_int := by
    by_contra hlt
    push Not at hlt
    have hle : a_int + 1 ≤ m_int := hlt
    have hleR : (a_int : ℝ) + 1 ≤ (m_int : ℝ) := by exact_mod_cast hle
    linarith
  exact_mod_cast hnat

end IntegralExactMMS

end Papers.arxiv_2602_14668
