/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
import Papers.arxiv_2602_14668.Realloc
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

Provides explicit, public polynomial-time algorithms with proved table/family size bounds:
1. Rounded dynamic-programming tables (`dpTable2`, `dpTable3`) with named entry structures
   (`DP2Entry`, `DP3Key`, `DP3Entry`) and polynomial size bounds (`dpTable2_length_le`,
   `dpTable3_length_le`).
2. Explicit FPTAS algorithms and guarantees:
   - `fptasMMS2` / `fptasMMS2_spec`: 2-agent goods MMS, table size `≤ ⌈4|M|/ε⌉ + 2`.
   - `fptasMMS3` / `fptasMMS3_spec`: 3-agent goods MMS, table size `≤ (⌈9|M|/ε⌉ + 2)²`.
   - `fptasChoresMMS3` / `fptasChoresMMS3_spec`: 3-agent chores MMS, table size
     `≤ (⌈3|M|/ε⌉ + 2)²`, yielding Corollary H.2 (`corollary_chores_immx_fptas`).
3. Theorem C.2 (`theorem_min_ptas` / `lem:min-ptas`): explicit search `ptasBestPartition` over
   the finite family `ptasFamilyList` (size `≤ 2^k * (|M| + 1)`), proving the refined guarantee
   for 2-agent `PTAS_ALG`.
4. Section B.4 (`exact_mms_of_integral_approx` / `sec:fptaspolynomial`): any `(1 - 1/(10 W))`-MMS
   partition for integer-valued goods with total value `W` is an exact MMS partition.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

/-! ### Named DP Structures, Deduplication, and List Selection -/

section DPPrimitives

variable {α κ E : Type*}

/-- Entry of the 1D subset-sum DP table (`n = 2`): rounded weight sum and witness bundle. -/
structure DP2Entry (α : Type*) where
  /-- Rounded integer weight sum of `bundle`. -/
  sum : ℕ
  /-- Subset of items achieving rounded sum `sum`. -/
  bundle : Finset α

/-- Key of the 2D subset-sum DP table (`n = 3`): rounded weight sums of the first two bundles. -/
structure DP3Key where
  /-- Rounded integer weight sum of the first bundle. -/
  sum1 : ℕ
  /-- Rounded integer weight sum of the second bundle. -/
  sum2 : ℕ
  deriving DecidableEq

/-- Entry of the 2D subset-sum DP table (`n = 3`): key plus two disjoint witness bundles. -/
structure DP3Entry (α : Type*) where
  /-- Rounded sum key `(sum1, sum2)` for deduplication. -/
  key : DP3Key
  /-- First witness bundle in the 3-way partition. -/
  bundle1 : Finset α
  /-- Second witness bundle, disjoint from `bundle1`. -/
  bundle2 : Finset α

/-- Insert entry `e` into a list if no existing entry has the same key. -/
def insertByKey [DecidableEq κ] (key : E → κ) (e : E) : List E → List E
  | [] => [e]
  | hd :: tl => if key e = key hd then hd :: tl else hd :: insertByKey key e tl

/-- Deduplicate a list by key, keeping one witness per distinct key. -/
def dedupByKey [DecidableEq κ] (key : E → κ) : List E → List E
  | [] => []
  | hd :: tl => insertByKey key hd (dedupByKey key tl)

/-- Deterministic argmax over a list by a natural-number score. -/
def listArgMax (score : E → ℕ) : List E → Option E
  | [] => none
  | hd :: tl => some (tl.foldl (fun best cur ↦ if score best < score cur then cur else best) hd)

/-- Deterministic argmin over a list by a natural-number score. -/
def listArgMin (score : E → ℕ) : List E → Option E
  | [] => none
  | hd :: tl => some (tl.foldl (fun best cur ↦ if score cur < score best then cur else best) hd)

private lemma mem_key_insertByKey [DecidableEq κ] (key : E → κ) (e : E) (l : List E) (x : κ) :
    (∃ a ∈ insertByKey key e l, key a = x) ↔ x = key e ∨ ∃ a ∈ l, key a = x := by
  induction l with
  | nil => simp [insertByKey, eq_comm]
  | cons hd tl ih =>
    simp only [insertByKey]
    split_ifs with heq
    · constructor
      · rintro ⟨a, ha, rfl⟩
        rcases List.mem_cons.mp ha with rfl | htl
        · exact Or.inl heq.symm
        · exact Or.inr ⟨a, List.mem_cons_of_mem _ htl, rfl⟩
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨hd, List.mem_cons_self, heq.symm⟩
        · exact ⟨a, ha, rfl⟩
    · constructor
      · rintro ⟨a, ha, rfl⟩
        rcases List.mem_cons.mp ha with rfl | htl
        · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
        · rcases ih.mp ⟨a, htl, rfl⟩ with hk | ⟨b, hb, hbk⟩
          · exact Or.inl hk
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hbk⟩
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · obtain ⟨b, hb, hbk⟩ := ih.mpr (Or.inl rfl)
          exact ⟨b, List.mem_cons_of_mem _ hb, hbk⟩
        · rcases List.mem_cons.mp ha with rfl | htl
          · exact ⟨a, List.mem_cons_self, rfl⟩
          · obtain ⟨b, hb, hbk⟩ := ih.mpr (Or.inr ⟨a, htl, rfl⟩)
            exact ⟨b, List.mem_cons_of_mem _ hb, hbk⟩

private lemma insertByKey_prop [DecidableEq κ] (key : E → κ) {P : E → Prop} (e : E) (l : List E)
    (he : P e) (hl : ∀ a ∈ l, P a) : ∀ a ∈ insertByKey key e l, P a := by
  induction l with
  | nil => intro a ha; simp only [insertByKey, List.mem_singleton] at ha; rwa [ha]
  | cons hd tl ih =>
    intro a ha; simp only [insertByKey] at ha
    split_ifs at ha
    · exact hl a ha
    · rcases List.mem_cons.mp ha with rfl | htl
      · exact hl _ List.mem_cons_self
      · exact ih (fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)) a htl

private lemma insertByKey_nodup [DecidableEq κ] (key : E → κ) (e : E) (l : List E)
    (hnd : (l.map key).Nodup) : ((insertByKey key e l).map key).Nodup := by
  induction l with
  | nil => simp [insertByKey]
  | cons hd tl ih =>
    simp only [insertByKey]
    split_ifs with heq
    · exact hnd
    · simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨fun hmem ↦ ?_, ih hnd.2⟩
      rcases List.mem_map.mp hmem with ⟨a, ha, hak⟩
      rcases (mem_key_insertByKey key e tl (key hd)).mp ⟨a, ha, hak⟩ with hk | ⟨b, hb, hbk⟩
      · exact heq hk.symm
      · exact hnd.1 (List.mem_map.mpr ⟨b, hb, hbk⟩)

private lemma mem_key_dedupByKey [DecidableEq κ] (key : E → κ) (l : List E) (x : κ) :
    (∃ a ∈ dedupByKey key l, key a = x) ↔ (∃ a ∈ l, key a = x) := by
  induction l with
  | nil => simp [dedupByKey]
  | cons hd tl ih =>
    simp only [dedupByKey, mem_key_insertByKey, ih]
    constructor
    · rintro (rfl | ⟨a, ha, h⟩)
      · exact ⟨hd, List.mem_cons_self, rfl⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, h⟩
    · rintro ⟨a, ha, rfl⟩
      rcases List.mem_cons.mp ha with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr ⟨a, htl, rfl⟩

private lemma dedupByKey_prop [DecidableEq κ] (key : E → κ) {P : E → Prop} (l : List E)
    (hl : ∀ a ∈ l, P a) : ∀ a ∈ dedupByKey key l, P a := by
  induction l with
  | nil => intro a ha; simp [dedupByKey] at ha
  | cons hd tl ih =>
    exact insertByKey_prop key hd _ (hl _ List.mem_cons_self)
      (ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb))

private lemma dedupByKey_nodup [DecidableEq κ] (key : E → κ) (l : List E) :
    ((dedupByKey key l).map key).Nodup := by
  induction l with
  | nil => simp [dedupByKey]
  | cons hd tl ih => exact insertByKey_nodup key hd _ ih

private lemma foldl_argMax_spec (score : E → ℕ) (tl : List E) (acc : E) :
    let best := tl.foldl (fun b c ↦ if score b < score c then c else b) acc
    (best = acc ∨ best ∈ tl) ∧ score acc ≤ score best ∧ ∀ x ∈ tl, score x ≤ score best := by
  induction tl generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    let acc' := if score acc < score hd then hd else acc
    obtain ⟨hmem, hge, hall⟩ := ih acc'
    have hacc_le : score acc ≤ score acc' := by dsimp only [acc']; split_ifs <;> omega
    have hhd_le : score hd ≤ score acc' := by dsimp only [acc']; split_ifs <;> omega
    refine ⟨?_, hacc_le.trans hge, fun x hx ↦ ?_⟩
    · rcases hmem with h | htl
      · rw [h]; dsimp only [acc']; split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ htl)
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact hhd_le.trans hge
      · exact hall x htl

private lemma foldl_argMin_spec (score : E → ℕ) (tl : List E) (acc : E) :
    let best := tl.foldl (fun b c ↦ if score c < score b then c else b) acc
    (best = acc ∨ best ∈ tl) ∧ score best ≤ score acc ∧ ∀ x ∈ tl, score best ≤ score x := by
  induction tl generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    let acc' := if score hd < score acc then hd else acc
    obtain ⟨hmem, hle, hall⟩ := ih acc'
    have hacc_ge : score acc' ≤ score acc := by dsimp only [acc']; split_ifs <;> omega
    have hhd_ge : score acc' ≤ score hd := by dsimp only [acc']; split_ifs <;> omega
    refine ⟨?_, hle.trans hacc_ge, fun x hx ↦ ?_⟩
    · rcases hmem with h | htl
      · rw [h]; dsimp only [acc']; split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ htl)
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact hle.trans hhd_ge
      · exact hall x htl

private lemma listArgMax_spec (score : E → ℕ) {l : List E} (hne : l ≠ []) :
    ∃ e ∈ l, listArgMax score l = some e ∧ ∀ x ∈ l, score x ≤ score e := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    obtain ⟨hmem, hge, hall⟩ := foldl_argMax_spec score tl hd
    refine ⟨_, ?_, rfl, fun x hx ↦ ?_⟩
    · rcases hmem with h | htl
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ htl
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact hge
      · exact hall x htl

private lemma listArgMin_spec (score : E → ℕ) {l : List E} (hne : l ≠ []) :
    ∃ e ∈ l, listArgMin score l = some e ∧ ∀ x ∈ l, score e ≤ score x := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    obtain ⟨hmem, hle, hall⟩ := foldl_argMin_spec score tl hd
    refine ⟨_, ?_, rfl, fun x hx ↦ ?_⟩
    · rcases hmem with h | htl
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ htl
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact hle
      · exact hall x htl

end DPPrimitives

/-! ### Public Rounded Dynamic Programming Tables (`dpTable2`, `dpTable3`) -/

section RoundedDPTables

variable {α : Type*}

/-- 1D subset-sum DP table over a list `L` with natural weights `w : α → ℕ`.
Each entry `e : DP2Entry α` satisfies `e.bundle ⊆ L` and `∑ x ∈ e.bundle, w x = e.sum`. -/
def dpTable2 [DecidableEq α] (w : α → ℕ) : List α → List (DP2Entry α)
  | [] => [⟨0, ∅⟩]
  | g :: rest =>
      let prev := dpTable2 w rest
      dedupByKey DP2Entry.sum
        (prev ++ prev.map fun e ↦ ⟨e.sum + w g, insert g e.bundle⟩)

lemma dpTable2_valid [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup) :
    ∀ e ∈ dpTable2 w L, (∀ x ∈ e.bundle, x ∈ L) ∧ ∑ x ∈ e.bundle, w x = e.sum := by
  induction L with
  | nil =>
    intro e he; simp only [dpTable2, List.mem_singleton] at he; subst he; simp
  | cons g rest ih =>
    rw [List.nodup_cons] at hnd
    have hprev := ih hnd.2
    dsimp only [dpTable2]
    refine dedupByKey_prop DP2Entry.sum _ fun e he ↦ ?_
    rcases List.mem_append.mp he with he1 | he2
    · obtain ⟨hsub, hsum⟩ := hprev e he1
      exact ⟨fun x hx ↦ List.mem_cons_of_mem g (hsub x hx), hsum⟩
    · rcases List.mem_map.mp he2 with ⟨q, hq, rfl⟩
      obtain ⟨hsub, hsum⟩ := hprev q hq
      have hgnot : g ∉ q.bundle := fun h ↦ hnd.1 (hsub g h)
      refine ⟨fun x hx ↦ ?_, by rw [Finset.sum_insert hgnot, hsum, add_comm]⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem g (hsub x hx')

lemma dpTable2_complete [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup)
    (S : Finset α) (hSL : ∀ x ∈ S, x ∈ L) :
    ∃ e ∈ dpTable2 w L, e.sum = ∑ x ∈ S, w x := by
  induction L generalizing S with
  | nil =>
    have hS : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      exact fun hx ↦ List.not_mem_nil (hSL x hx)
    subst hS; exact ⟨⟨0, ∅⟩, by simp [dpTable2], by simp⟩
  | cons g rest ih =>
    rw [List.nodup_cons] at hnd
    let S' := S.erase g
    have hS'L : ∀ x ∈ S', x ∈ rest := fun x hx ↦ by
      rcases List.mem_cons.mp (hSL x (Finset.mem_of_mem_erase hx)) with rfl | hr
      · exact (Finset.ne_of_mem_erase hx rfl).elim
      · exact hr
    obtain ⟨e', he', he'sum⟩ := ih hnd.2 S' hS'L
    rw [dpTable2, mem_key_dedupByKey]
    by_cases hgS : g ∈ S
    · refine ⟨⟨e'.sum + w g, insert g e'.bundle⟩,
        List.mem_append_right _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_⟩
      have hins : insert g S' = S := Finset.insert_erase hgS
      rw [he'sum, ← hins, Finset.sum_insert (Finset.notMem_erase g S), add_comm]
    · dsimp only [S'] at he'sum; rw [Finset.erase_eq_of_notMem hgS] at he'sum
      exact ⟨e', List.mem_append_left _ he', he'sum⟩

/-- Polynomial table-size bound for 1D DP: `|dpTable2 w L| ≤ W + 1` when total weight is `≤ W`. -/
theorem dpTable2_length_le [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup)
    (W : ℕ) (hW : ∑ x ∈ L.toFinset, w x ≤ W) :
    (dpTable2 w L).length ≤ W + 1 := by
  cases L with
  | nil => simp [dpTable2]
  | cons g rest =>
    have hnd_keys : ((dpTable2 w (g :: rest)).map DP2Entry.sum).Nodup := dedupByKey_nodup _ _
    have hsub : ((dpTable2 w (g :: rest)).map DP2Entry.sum).toFinset ⊆ Finset.range (W + 1) := by
      intro s hs
      rw [List.mem_toFinset, List.mem_map] at hs
      rcases hs with ⟨e, he, rfl⟩
      obtain ⟨hsubL, hsum⟩ := dpTable2_valid w (g :: rest) hnd e he
      rw [Finset.mem_range, Nat.lt_succ_iff, ← hsum]
      exact (Finset.sum_le_sum_of_subset fun x hx ↦ List.mem_toFinset.mpr (hsubL x hx)).trans hW
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_range, List.toFinset_card_of_nodup hnd_keys, List.length_map] at hcard

/-- 2D subset-sum DP table for `n = 3` bundles: each entry `e : DP3Entry α` represents disjoint
subsets `e.bundle1, e.bundle2 ⊆ L` with sums `e.key.sum1` and `e.key.sum2`. -/
def dpTable3 [DecidableEq α] (w : α → ℕ) : List α → List (DP3Entry α)
  | [] => [⟨⟨0, 0⟩, ∅, ∅⟩]
  | g :: rest =>
      let prev := dpTable3 w rest
      dedupByKey DP3Entry.key
        (prev ++
         prev.map (fun e ↦ ⟨⟨e.key.sum1 + w g, e.key.sum2⟩, insert g e.bundle1, e.bundle2⟩) ++
         prev.map (fun e ↦ ⟨⟨e.key.sum1, e.key.sum2 + w g⟩, e.bundle1, insert g e.bundle2⟩))

lemma dpTable3_valid [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup) :
    ∀ e ∈ dpTable3 w L,
      (∀ x ∈ e.bundle1, x ∈ L) ∧ (∀ x ∈ e.bundle2, x ∈ L) ∧ Disjoint e.bundle1 e.bundle2 ∧
      ∑ x ∈ e.bundle1, w x = e.key.sum1 ∧ ∑ x ∈ e.bundle2, w x = e.key.sum2 := by
  induction L with
  | nil =>
    intro e he; simp only [dpTable3, List.mem_singleton] at he; subst he; simp
  | cons g rest ih =>
    rw [List.nodup_cons] at hnd
    have hprev := ih hnd.2
    dsimp only [dpTable3]
    refine dedupByKey_prop DP3Entry.key _ fun e he ↦ ?_
    rcases List.mem_append.mp he with he12 | he3
    · rcases List.mem_append.mp he12 with he1 | he2
      · obtain ⟨h1, h2, hd, hs1, hs2⟩ := hprev e he1
        exact ⟨fun x hx ↦ List.mem_cons_of_mem g (h1 x hx),
          fun x hx ↦ List.mem_cons_of_mem g (h2 x hx), hd, hs1, hs2⟩
      · rcases List.mem_map.mp he2 with ⟨q, hq, rfl⟩
        obtain ⟨h1, h2, hd, hs1, hs2⟩ := hprev q hq
        have hg1 : g ∉ q.bundle1 := fun h ↦ hnd.1 (h1 g h)
        have hg2 : g ∉ q.bundle2 := fun h ↦ hnd.1 (h2 g h)
        refine ⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ List.mem_cons_self)
            (fun h ↦ List.mem_cons_of_mem g (h1 x h)),
          fun x hx ↦ List.mem_cons_of_mem g (h2 x hx),
          Finset.disjoint_insert_left.mpr ⟨hg2, hd⟩,
          by rw [Finset.sum_insert hg1, hs1, add_comm], hs2⟩
    · rcases List.mem_map.mp he3 with ⟨q, hq, rfl⟩
      obtain ⟨h1, h2, hd, hs1, hs2⟩ := hprev q hq
      have hg1 : g ∉ q.bundle1 := fun h ↦ hnd.1 (h1 g h)
      have hg2 : g ∉ q.bundle2 := fun h ↦ hnd.1 (h2 g h)
      refine ⟨fun x hx ↦ List.mem_cons_of_mem g (h1 x hx),
        fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ List.mem_cons_self)
          (fun h ↦ List.mem_cons_of_mem g (h2 x h)),
        Finset.disjoint_insert_right.mpr ⟨hg1, hd⟩,
        hs1, by rw [Finset.sum_insert hg2, hs2, add_comm]⟩

lemma dpTable3_complete [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup)
    (S₁ S₂ : Finset α) (h1L : ∀ x ∈ S₁, x ∈ L) (h2L : ∀ x ∈ S₂, x ∈ L) (hdisj : Disjoint S₁ S₂) :
    ∃ e ∈ dpTable3 w L, e.key = ⟨∑ x ∈ S₁, w x, ∑ x ∈ S₂, w x⟩ := by
  induction L generalizing S₁ S₂ with
  | nil =>
    have h1 : S₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ List.not_mem_nil (h1L x hx)
    have h2 : S₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ List.not_mem_nil (h2L x hx)
    subst h1; subst h2; exact ⟨⟨⟨0, 0⟩, ∅, ∅⟩, by simp [dpTable3], by simp⟩
  | cons g rest ih =>
    rw [List.nodup_cons] at hnd
    let S₁' := S₁.erase g; let S₂' := S₂.erase g
    have h1' : ∀ x ∈ S₁', x ∈ rest := fun x hx ↦
      (List.mem_cons.mp (h1L x (Finset.mem_of_mem_erase hx))).elim
        (fun h ↦ (Finset.ne_of_mem_erase hx h).elim) id
    have h2' : ∀ x ∈ S₂', x ∈ rest := fun x hx ↦
      (List.mem_cons.mp (h2L x (Finset.mem_of_mem_erase hx))).elim
        (fun h ↦ (Finset.ne_of_mem_erase hx h).elim) id
    obtain ⟨e', he', he'k⟩ :=
      ih hnd.2 S₁' S₂' h1' h2' (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    rw [dpTable3, mem_key_dedupByKey]
    by_cases hg1 : g ∈ S₁
    · have hS2eq : S₂' = S₂ := Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hdisj hg1)
      refine ⟨⟨⟨e'.key.sum1 + w g, e'.key.sum2⟩, insert g e'.bundle1, e'.bundle2⟩,
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e', he', rfl⟩)), ?_⟩
      rw [he'k, hS2eq]
      rw [← Finset.insert_erase hg1, Finset.sum_insert (Finset.notMem_erase g S₁), add_comm]
    · have hS1eq : S₁' = S₁ := Finset.erase_eq_of_notMem hg1
      by_cases hg2 : g ∈ S₂
      · refine ⟨⟨⟨e'.key.sum1, e'.key.sum2 + w g⟩, e'.bundle1, insert g e'.bundle2⟩,
          List.mem_append_right _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_⟩
        rw [he'k, hS1eq]
        rw [← Finset.insert_erase hg2, Finset.sum_insert (Finset.notMem_erase g S₂), add_comm]
      · dsimp only [S₂'] at he'k
        rw [hS1eq, Finset.erase_eq_of_notMem hg2] at he'k
        exact ⟨e', List.mem_append_left _ (List.mem_append_left _ he'), he'k⟩

/-- Polynomial table-size bound for 2D DP: `|dpTable3 w L| ≤ (W + 1)²` when total weight `≤ W`. -/
theorem dpTable3_length_le [DecidableEq α] (w : α → ℕ) (L : List α) (hnd : L.Nodup)
    (W : ℕ) (hW : ∑ x ∈ L.toFinset, w x ≤ W) :
    (dpTable3 w L).length ≤ (W + 1) ^ 2 := by
  cases L with
  | nil =>
      simp only [dpTable3, List.length_singleton]
      exact Nat.one_le_pow 2 (W + 1) (Nat.succ_pos W)
  | cons g rest =>
    have hnd_keys : ((dpTable3 w (g :: rest)).map DP3Entry.key).Nodup := dedupByKey_nodup _ _
    let toPair : DP3Key → ℕ × ℕ := fun k ↦ (k.sum1, k.sum2)
    have hinj : Function.Injective toPair := fun a b h ↦ by
      cases a; cases b; cases h; rfl
    have hnd_pairs : ((dpTable3 w (g :: rest)).map (toPair ∘ DP3Entry.key)).Nodup := by
      rw [← List.map_map]; exact hnd_keys.map hinj
    have hsub : ((dpTable3 w (g :: rest)).map (toPair ∘ DP3Entry.key)).toFinset ⊆
        Finset.range (W + 1) ×ˢ Finset.range (W + 1) := by
      intro p hp
      rw [List.mem_toFinset, List.mem_map] at hp
      rcases hp with ⟨e, he, rfl⟩
      obtain ⟨h1L, h2L, _, hs1, hs2⟩ := dpTable3_valid w (g :: rest) hnd e he
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, Nat.lt_succ_iff, Nat.lt_succ_iff]
      dsimp only [toPair, Function.comp_apply]
      rw [← hs1, ← hs2]
      exact ⟨(Finset.sum_le_sum_of_subset fun x hx ↦ List.mem_toFinset.mpr (h1L x hx)).trans hW,
        (Finset.sum_le_sum_of_subset fun x hx ↦ List.mem_toFinset.mpr (h2L x hx)).trans hW⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, List.toFinset_card_of_nodup hnd_pairs,
      List.length_map, ← sq] at hcard
    exact hcard

end RoundedDPTables

/-! ### Shared Scaling and Rounding Lemmas -/

section RoundingHelpers

variable {α : Type*}

private lemma floor_sum_bounds {M : Set α} {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {s : ℝ} (hs : 0 ≤ s) {S : Finset α} (hSM : (S : Set α) ⊆ M) :
    s * v (S : Set α) - (S.card : ℝ) ≤ (∑ g ∈ S, Nat.floor (s * v {g}) : ℝ) ∧
    (∑ g ∈ S, Nat.floor (s * v {g}) : ℝ) ≤ s * v (S : Set α) := by
  rw [hv.sum_eq_finset hSM, Finset.mul_sum]
  constructor
  · have h1 : ∑ g ∈ S, (s * v {g} - 1) ≤ ∑ g ∈ S, (Nat.floor (s * v {g}) : ℝ) :=
      Finset.sum_le_sum fun g _ ↦ by linarith [Nat.lt_floor_add_one (s * v {g})]
    rwa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  · exact Finset.sum_le_sum fun g hg ↦
      Nat.floor_le (mul_nonneg hs (GameTheory.isNonnegOn_iff.mp hnn g (hSM hg)))

private lemma scaled_weight_sum_le {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) (K : ℕ) :
    ∑ g ∈ hM.toFinset, Nat.floor (((K : ℝ) / v M) * v {g}) ≤ K := by
  by_cases hV0 : v M = 0
  · simp [hV0]
  · have hVpos : 0 < v M :=
      lt_of_le_of_ne (hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
    have hs : 0 ≤ (K : ℝ) / v M := div_nonneg (Nat.cast_nonneg K) (le_of_lt hVpos)
    have hfl := (floor_sum_bounds hv hnn hs (Set.Finite.coe_toFinset hM).subset).2
    rw [Set.Finite.coe_toFinset, div_mul_cancel₀ _ hV0] at hfl
    exact_mod_cast hfl

private lemma rounded_good_bundle_approx {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {s T ε : ℝ} (hs : 0 < s) (hms : (hM.toFinset.card : ℝ) / s ≤ ε * T)
    {Sf : Finset α} (hSf : (Sf : Set α) ⊆ M)
    (hle : s * T - (hM.toFinset.card : ℝ) ≤ ((∑ g ∈ Sf, Nat.floor (s * v {g}) : ℕ) : ℝ)) :
    (1 - ε) * T ≤ v (Sf : Set α) := by
  have hfl := (floor_sum_bounds hv hnn (le_of_lt hs) hSf).2
  have hcast : ((∑ g ∈ Sf, Nat.floor (s * v {g}) : ℕ) : ℝ) =
      ∑ g ∈ Sf, (Nat.floor (s * v {g}) : ℝ) := by push_cast; rfl
  have hdiv : (s * T - (hM.toFinset.card : ℝ)) / s ≤ v (Sf : Set α) :=
    (div_le_iff₀ hs).mpr (by linarith)
  have heq : (s * T - (hM.toFinset.card : ℝ)) / s = T - (hM.toFinset.card : ℝ) / s := by
    field_simp [ne_of_gt hs]
  linarith

private lemma rounded_chore_bundle_approx {M : Set α} (hM : M.Finite) {c : Set α → ℝ}
    (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c)
    {s T ε : ℝ} (hs : 0 < s) (hms : (hM.toFinset.card : ℝ) / s ≤ ε * T)
    {Sf : Finset α} (hSf : (Sf : Set α) ⊆ M)
    (hle : ((∑ g ∈ Sf, Nat.floor (s * c {g}) : ℕ) : ℝ) ≤ s * T) :
    c (Sf : Set α) ≤ (1 + ε) * T := by
  have hfl := (floor_sum_bounds hc hnn (le_of_lt hs) hSf).1
  have hcard : (Sf.card : ℝ) ≤ (hM.toFinset.card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (hSf hx)
  have hcast : ((∑ g ∈ Sf, Nat.floor (s * c {g}) : ℕ) : ℝ) =
      ∑ g ∈ Sf, (Nat.floor (s * c {g}) : ℝ) := by push_cast; rfl
  have hdiv : c (Sf : Set α) ≤ (s * T + (hM.toFinset.card : ℝ)) / s :=
    (le_div_iff₀ hs).mpr (by linarith)
  have heq : (s * T + (hM.toFinset.card : ℝ)) / s = T + (hM.toFinset.card : ℝ) / s := by
    field_simp [ne_of_gt hs]
  linarith

private lemma mms2_le_of_big_item {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {g : α} (hgM : g ∈ M) : mmsVal M 2 v ≤ v (M \ {g}) := by
  obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 2 v
  rw [hQeq]
  rcases Set.mem_iUnion.mp (hQ.iUnion_eq.symm ▸ hgM) with ⟨k, hgk⟩
  let other : Fin 2 := if k = 0 then 1 else 0
  have hne : k ≠ other := by dsimp only [other]; fin_cases k <;> decide
  have hsub : Q other ⊆ M \ {g} := fun x hx ↦
    ⟨hQ.subset other hx, fun hxe ↦ Set.disjoint_left.mp (hQ.disjoint hne) (hxe ▸ hgk) hx⟩
  exact (GameTheory.bundleMin_le Q v other).trans
    (hv.mono_of_isNonnegOn hnn hsub Set.sdiff_subset (hM.subset Set.sdiff_subset))

private lemma mms2_ge_quarter_of_small_items {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hVpos : 0 < v M) (hsmall : ∀ g ∈ M, v {g} < v M / 2) :
    v M / 4 ≤ mmsVal M 2 v := by
  have hB0 : GameTheory.IsAllocationOn M (pairAlloc M ∅) :=
    isAllocationOn_pairAlloc_iff.mpr ⟨Set.union_empty M, Set.disjoint_empty _⟩
  let P := realloc hM v (pairAlloc M ∅)
  have hP := realloc_isAllocationOn hM v hB0
  have hPefx := realloc_efxDominates hM hv hnn hB0
  have hPsum : v M = v (P 0) + v (P 1) := by
    simpa [Fin.sum_univ_two] using hv.sum_of_isAllocationOn hP hM
  have hpair : ∀ i j : Fin 2, i ≠ j → v (P i) ≤ v (P j) → v M / 4 ≤ v (P i) := by
    intro i j hij hle
    have hsum' : v (P i) + v (P j) = v M := by
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢ <;>
        first | exact (hij rfl).elim | linarith
    have hPj_ne : (P j).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, hv.empty] at hsum' hle; linarith
    rcases hPj_ne with ⟨g, hg⟩
    have hefx := (efxDominates_iff.mp (hPefx j i)) g hg
    rw [hv.sdiff_singleton (hP.subset j) (hP.finite hM j) hg] at hefx
    linarith [hsmall g (hP.subset j hg)]
  have hlb : v M / 4 ≤ GameTheory.bundleMin P v := by
    rw [GameTheory.le_bundleMin_iff]; intro k
    rcases le_total (v (P 0)) (v (P 1)) with h01 | h10
    · fin_cases k
      · exact hpair 0 1 (by decide) h01
      · exact (hpair 0 1 (by decide) h01).trans h01
    · fin_cases k
      · exact (hpair 1 0 (by decide) h10).trans h10
      · exact hpair 1 0 (by decide) h10
  exact hlb.trans (bundleMin_le_mmsVal hM hP)

private lemma mms3_le_mms2_sdiff {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {g : α} (hgM : g ∈ M) : mmsVal M 3 v ≤ mmsVal (M \ {g}) 2 v := by
  obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 3 v
  rw [hQeq]
  rcases Set.mem_iUnion.mp (hQ.iUnion_eq.symm ▸ hgM) with ⟨k, hgk⟩
  let i₁ : Fin 3 := if k = 0 then 1 else 0
  let i₂ : Fin 3 := if k = 2 then 1 else 2
  have hdist : i₁ ≠ k ∧ i₂ ≠ k ∧ i₁ ≠ i₂ := by dsimp only [i₁, i₂]; fin_cases k <;> decide
  obtain ⟨hi1k, hi2k, hi12⟩ := hdist
  let B₁ := Q i₁ ∪ (Q k \ {g}); let B₂ := Q i₂
  have hB_alloc : GameTheory.IsAllocationOn (M \ {g}) (pairAlloc B₁ B₂) := by
    rw [isAllocationOn_pairAlloc_iff]
    refine ⟨?_, Disjoint.union_left (hQ.disjoint hi12)
        ((hQ.disjoint hi2k.symm).mono_left Set.sdiff_subset)⟩
    ext x; simp only [B₁, B₂, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ((hx1 | ⟨hxk, hxg⟩) | hx2)
      · exact ⟨hQ.subset i₁ hx1, fun h ↦ Set.disjoint_left.mp (hQ.disjoint hi1k) hx1 (h ▸ hgk)⟩
      · exact ⟨hQ.subset k hxk, hxg⟩
      · exact ⟨hQ.subset i₂ hx2, fun h ↦ Set.disjoint_left.mp (hQ.disjoint hi2k) hx2 (h ▸ hgk)⟩
    · rintro ⟨hxM, hxg⟩
      rcases Set.mem_iUnion.mp (hQ.iUnion_eq.symm ▸ hxM) with ⟨r, hr⟩
      have hr_all : r = k ∨ r = i₁ ∨ r = i₂ := by
        dsimp only [i₁, i₂]; fin_cases k <;> fin_cases r <;> simp_all
      rcases hr_all with rfl | rfl | rfl
      · exact Or.inl (Or.inr ⟨hr, hxg⟩)
      · exact Or.inl (Or.inl hr)
      · exact Or.inr hr
  have hB1_sub : B₁ ⊆ M := Set.union_subset (hQ.subset i₁) (Set.sdiff_subset.trans (hQ.subset k))
  have hB1_ge : GameTheory.bundleMin Q v ≤ v B₁ :=
    (GameTheory.bundleMin_le Q v i₁).trans
      (hv.mono_of_isNonnegOn hnn Set.subset_union_left hB1_sub (hM.subset hB1_sub))
  exact (le_min hB1_ge (GameTheory.bundleMin_le Q v i₂)).trans (by
    rw [← bundleMin_pairAlloc]; exact bundleMin_le_mmsVal (hM.subset Set.sdiff_subset) hB_alloc)

private lemma mms3_ge_ninth_of_small_items {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hsmall : ∀ g ∈ M, v {g} < v M / 3) :
    v M / 9 ≤ mmsVal M 3 v := by
  have hB0 : GameTheory.IsAllocationOn M (tripleAlloc M ∅ ∅) :=
    isAllocationOn_tripleAlloc_iff.mpr ⟨by simp, by simp, by simp, by simp⟩
  let P := realloc hM v (tripleAlloc M ∅ ∅)
  have hP := realloc_isAllocationOn hM v hB0
  have hPefx := realloc_efxDominates hM hv hnn hB0
  have hPsum : v M = v (P 0) + v (P 1) + v (P 2) := by
    simpa [Fin.sum_univ_three, add_assoc] using hv.sum_of_isAllocationOn hP hM
  obtain ⟨kmin, hkmin⟩ := GameTheory.exists_eq_bundleMin P v
  have hgap : ∀ j : Fin 3, v (P j) ≤ v (P kmin) + v M / 3 := fun j ↦ by
    by_cases hemp : (P j).Nonempty
    · rcases hemp with ⟨g, hg⟩
      have hefx := (efxDominates_iff.mp (hPefx j kmin)) g hg
      rw [hv.sdiff_singleton (hP.subset j) (hP.finite hM j) hg] at hefx
      linarith [hsmall g (hP.subset j hg)]
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, hv.empty]
      linarith [hv.nonneg_of_isNonnegOn hnn (hP.subset kmin) (hP.finite hM kmin),
        hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM]
  have hsum_le : v M ≤ 3 * v (P kmin) + 2 * (v M / 3) := by
    have h0 := hgap 0; have h1 := hgap 1; have h2 := hgap 2
    fin_cases kmin <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1 h2 ⊢ <;>
      linarith
  exact (by rw [← hkmin]; linarith : v M / 9 ≤ GameTheory.bundleMin P v).trans
    (bundleMin_le_mmsVal hM hP)

end RoundingHelpers

/-! ### Explicit FPTAS Algorithms and Guarantees -/

section ExplicitFPTAS

variable {α : Type*}

/-- Rounded natural weights for the 2-agent goods FPTAS (`K = ⌈4|M|/ε⌉ + 1`). -/
noncomputable def fptasMMS2Weights {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (ε : ℝ) :
    α → ℕ :=
  let K : ℕ := Nat.ceil (4 * (hM.toFinset.card : ℝ) / ε) + 1
  fun g ↦ Nat.floor (((K : ℝ) / v M) * v {g})

/-- 1D DP table built by the 2-agent goods FPTAS. -/
noncomputable def fptasMMS2Table {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (ε : ℝ) :
    List (DP2Entry α) := by
  classical
  exact dpTable2 (fptasMMS2Weights hM v ε) hM.toFinset.toList

/-- Explicit 2-agent goods MMS FPTAS algorithm. -/
noncomputable def fptasMMS2 {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (ε : ℝ) :
    Fin 2 → Set α := by
  classical
  by_cases hV0 : v M = 0
  · exact pairAlloc M ∅
  · by_cases hbig : ∃ g ∈ M, v M / 2 ≤ v {g}
    · let g := hbig.choose
      exact pairAlloc {g} (M \ {g})
    · let W : ℕ := ∑ g ∈ hM.toFinset, fptasMMS2Weights hM v ε g
      match listArgMax (fun e : DP2Entry α ↦ min e.sum (W - e.sum)) (fptasMMS2Table hM v ε) with
      | some e => exact pairAlloc (e.bundle : Set α) (M \ (e.bundle : Set α))
      | none => exact pairAlloc M ∅

private lemma fptasMMS2Table_length_le {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) (ε : ℝ) :
    (fptasMMS2Table hM v ε).length ≤ Nat.ceil (4 * (hM.toFinset.card : ℝ) / ε) + 2 := by
  classical
  dsimp only [fptasMMS2Table]
  have hsum : ∑ x ∈ hM.toFinset.toList.toFinset, fptasMMS2Weights hM v ε x ≤
      Nat.ceil (4 * (hM.toFinset.card : ℝ) / ε) + 1 := by
    rw [Finset.toList_toFinset]
    exact scaled_weight_sum_le hM hv hnn _
  exact dpTable2_length_le _ _ (Finset.nodup_toList _) _ hsum

private lemma fptasMMS2_dp_branch {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {ε : ℝ} (hε : 0 < ε) (hVpos : 0 < v M) (hsmall : ∀ g ∈ M, v {g} < v M / 2) :
    let W := ∑ g ∈ hM.toFinset, fptasMMS2Weights hM v ε g
    let A := match listArgMax (fun e : DP2Entry α ↦ min e.sum (W - e.sum))
        (fptasMMS2Table hM v ε) with
      | some e => pairAlloc (e.bundle : Set α) (M \ (e.bundle : Set α))
      | none => pairAlloc M ∅
    GameTheory.IsAllocationOn M A ∧ ∀ j, (1 - ε) * mmsVal M 2 v ≤ v (A j) := by
  classical
  intro W A
  let Mf := hM.toFinset; let L := Mf.toList; let w := fptasMMS2Weights hM v ε
  have hLnd : L.Nodup := Finset.nodup_toList Mf
  have hLm : ∀ x, x ∈ L ↔ x ∈ M := fun x ↦ by simp [L, Mf]
  obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 2 v
  let Q0f : Finset α := (hQ.finite hM 0).toFinset
  let Q1f : Finset α := (hQ.finite hM 1).toFinset
  obtain ⟨eopt, heopt_mem, heopt_sum⟩ := dpTable2_complete w L hLnd Q0f fun x hx ↦
    (hLm x).mpr (hQ.subset 0 ((Set.Finite.mem_toFinset _).mp hx))
  have htab_ne : fptasMMS2Table hM v ε ≠ [] := fun h ↦ by
    dsimp only [fptasMMS2Table] at h; rw [h] at heopt_mem; exact List.not_mem_nil heopt_mem
  obtain ⟨eb, heb_mem, heb_eq, heb_max⟩ :=
    listArgMax_spec (fun e : DP2Entry α ↦ min e.sum (W - e.sum)) htab_ne
  have hA_eq : A = pairAlloc (eb.bundle : Set α) (M \ (eb.bundle : Set α)) := by
    dsimp only [A]; rw [heb_eq]
  obtain ⟨hbL, hbsum⟩ := dpTable2_valid w L hLnd eb (by simpa [fptasMMS2Table] using heb_mem)
  have hbM : (eb.bundle : Set α) ⊆ M := fun x hx ↦ (hLm x).mp (hbL x hx)
  refine ⟨hA_eq ▸ isAllocationOn_pairAlloc_iff.mpr
    ⟨Set.union_sdiff_cancel hbM, disjoint_sdiff_self_right⟩, ?_⟩
  let K : ℕ := Nat.ceil (4 * (Mf.card : ℝ) / ε) + 1
  let s : ℝ := (K : ℝ) / v M
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hK_pos hVpos
  have hW_Q : ∑ x ∈ Q0f, w x + ∑ x ∈ Q1f, w x = W := by
    have hdisj : Disjoint Q0f Q1f := Finset.disjoint_left.mpr fun x h0 h1 ↦
      Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 2) ≠ 1))
        ((Set.Finite.mem_toFinset _).mp h0) ((Set.Finite.mem_toFinset _).mp h1)
    have hunion : Q0f ∪ Q1f = Mf := by
      ext x; simp only [Finset.mem_union, Q0f, Q1f, Mf, Set.Finite.mem_toFinset]
      refine ⟨fun h ↦ h.elim (fun h0 ↦ hQ.subset 0 h0) (fun h1 ↦ hQ.subset 1 h1), fun hx ↦ ?_⟩
      rcases Set.mem_iUnion.mp (hQ.iUnion_eq.symm ▸ hx) with ⟨i, hi⟩
      fin_cases i; exacts [Or.inl hi, Or.inr hi]
    rw [← Finset.sum_union hdisj, hunion]
  let S2f : Finset α := Mf \ eb.bundle
  have hW_S : eb.sum + ∑ x ∈ S2f, w x = W := by
    rw [← hbsum, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (hbM hx)]
  have hopt_le : min (∑ x ∈ Q0f, w x) (∑ x ∈ Q1f, w x) ≤ min eb.sum (∑ x ∈ S2f, w x) := by
    have hraw := heb_max eopt (by simpa [fptasMMS2Table] using heopt_mem)
    rw [heopt_sum] at hraw
    have h1 : W - ∑ x ∈ Q0f, w x = ∑ x ∈ Q1f, w x := by omega
    have h2 : W - eb.sum = ∑ x ∈ S2f, w x := by omega
    rwa [h1, h2] at hraw
  have hQb : ∀ (Qf : Finset α) (j : Fin 2), (Qf : Set α) = Q j →
      s * mmsVal M 2 v - (Mf.card : ℝ) ≤ ((∑ x ∈ Qf, w x : ℕ) : ℝ) := by
    intro Qf j hQf
    have hsub : (Qf : Set α) ⊆ M := hQf ▸ hQ.subset j
    have hfl := (floor_sum_bounds hv hnn (le_of_lt hs_pos) hsub).1
    have hcard : (Qf.card : ℝ) ≤ (Mf.card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (hsub hx)
    have hmmsj : mmsVal M 2 v ≤ v (Qf : Set α) := by
      rw [hQf, hQeq]; exact GameTheory.bundleMin_le Q v j
    have hcast : ((∑ x ∈ Qf, w x : ℕ) : ℝ) = ∑ g ∈ Qf, (Nat.floor (s * v {g}) : ℝ) := by
      dsimp only [w, fptasMMS2Weights, K, s]; push_cast; rfl
    nlinarith [mul_le_mul_of_nonneg_left hmmsj (le_of_lt hs_pos)]
  have hlb_nat : s * mmsVal M 2 v - (Mf.card : ℝ) ≤
      min ((eb.sum : ℕ) : ℝ) ((∑ x ∈ S2f, w x : ℕ) : ℝ) :=
    (le_min (hQb Q0f 0 (Set.Finite.coe_toFinset _)) (hQb Q1f 1 (Set.Finite.coe_toFinset _))).trans
      (by exact_mod_cast hopt_le)
  have hms_le : (Mf.card : ℝ) / s ≤ ε * mmsVal M 2 v := by
    have h1 : (Mf.card : ℝ) / s = (Mf.card : ℝ) * v M / (K : ℝ) := by
      simp only [s, div_div_eq_mul_div]
    have hK_ge : 4 * (Mf.card : ℝ) / ε ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [K]; exact_mod_cast Nat.le_succ _)
    rw [h1, div_le_iff₀ hK_pos]
    have h2 : 4 * (Mf.card : ℝ) ≤ ε * (K : ℝ) := by linarith [(div_le_iff₀ hε).mp hK_ge]
    nlinarith [mms2_ge_quarter_of_small_items hM hv hnn hVpos hsmall]
  intro j; rw [hA_eq]; fin_cases j
  · simp only [Fin.zero_eta, pairAlloc_zero]
    have hbsum' : ∑ g ∈ eb.bundle, Nat.floor (s * v {g}) = eb.sum := hbsum
    exact rounded_good_bundle_approx hM hv hnn hs_pos hms_le hbM
      (by rw [hbsum']; exact hlb_nat.trans (min_le_left _ _))
  · simp only [Fin.mk_one, pairAlloc_one]
    have hcoe : (S2f : Set α) = M \ (eb.bundle : Set α) := by ext x; simp [S2f, Mf]
    rw [← hcoe]
    exact rounded_good_bundle_approx hM hv hnn hs_pos hms_le (hcoe ▸ Set.sdiff_subset)
      (hlb_nat.trans (min_le_right _ _))

/-- Explicit rounded-DP FPTAS theorem for 2-agent goods MMS: `fptasMMS2 hM v ε` is a 2-allocation
achieving `(1 - ε) * MMS(v, 2)` on both bundles, with DP table size `≤ ⌈4|M|/ε⌉ + 2`. -/
theorem fptasMMS2_spec {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {ε : ℝ} (hε : 0 < ε) :
    let A := fptasMMS2 hM v ε
    GameTheory.IsAllocationOn M A ∧
      (∀ j, (1 - ε) * mmsVal M 2 v ≤ v (A j)) ∧
      (fptasMMS2Table hM v ε).length ≤ Nat.ceil (4 * (hM.toFinset.card : ℝ) / ε) + 2 := by
  classical
  refine ⟨?_, ?_, fptasMMS2Table_length_le hM hv hnn ε⟩
  · dsimp only [fptasMMS2]; split_ifs with hV0 hbig
    · exact isAllocationOn_pairAlloc_iff.mpr ⟨Set.union_empty M, Set.disjoint_empty _⟩
    · exact isAllocationOn_pairAlloc_iff.mpr
        ⟨Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hbig.choose_spec.1),
          disjoint_sdiff_self_right⟩
    · push Not at hbig
      have hVpos : 0 < v M :=
        lt_of_le_of_ne (hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
      exact (fptasMMS2_dp_branch hM hv hnn hε hVpos hbig).1
  · dsimp only [fptasMMS2]; split_ifs with hV0 hbig
    · have hmms_eq : mmsVal M 2 v = 0 := le_antisymm
        (by simpa [propShare_def, hV0] using mmsVal_le_propShare hM 2 hv)
        (mmsVal_nonneg hM 2 hv hnn)
      intro j; rw [hmms_eq, mul_zero]; fin_cases j <;> simp [hV0, hv.empty]
    · obtain ⟨hgM, hgv⟩ := hbig.choose_spec
      have hmms_le := mms2_le_of_big_item hM hv hnn hgM
      have hprop := mmsVal_le_propShare hM 2 hv
      simp only [propShare_def] at hprop
      have hmms_nn := mmsVal_nonneg hM 2 hv hnn
      intro j; fin_cases j
      · simp only [Fin.zero_eta, pairAlloc_zero]; nlinarith
      · simp only [Fin.mk_one, pairAlloc_one]; nlinarith
    · push Not at hbig
      have hVpos : 0 < v M :=
        lt_of_le_of_ne (hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
      exact (fptasMMS2_dp_branch hM hv hnn hε hVpos hbig).2

/-- Rounded natural weights for the 3-agent goods FPTAS (`K = ⌈9|M|/ε⌉ + 1`). -/
noncomputable def fptasMMS3Weights {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (ε : ℝ) :
    α → ℕ :=
  let K : ℕ := Nat.ceil (9 * (hM.toFinset.card : ℝ) / ε) + 1
  fun g ↦ Nat.floor (((K : ℝ) / v M) * v {g})

/-- 2D DP table built by the 3-agent goods FPTAS. -/
noncomputable def fptasMMS3Table {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (ε : ℝ) :
    List (DP3Entry α) := by
  classical
  exact dpTable3 (fptasMMS3Weights hM v ε) hM.toFinset.toList

/-- Explicit 3-agent goods MMS FPTAS algorithm. -/
noncomputable def fptasMMS3 {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (ε : ℝ) :
    Fin 3 → Set α := by
  classical
  by_cases hV0 : v M = 0
  · exact tripleAlloc M ∅ ∅
  · by_cases hbig : ∃ g ∈ M, v M / 3 ≤ v {g}
    · let g := hbig.choose
      let P2 := fptasMMS2 (hM.subset (Set.sdiff_subset (t := {g}))) v ε
      exact tripleAlloc {g} (P2 0) (P2 1)
    · let Mf := hM.toFinset
      let W : ℕ := ∑ g ∈ Mf, fptasMMS3Weights hM v ε g
      match listArgMax (fun e : DP3Entry α ↦
          min e.key.sum1 (min e.key.sum2 (W - e.key.sum1 - e.key.sum2)))
          (fptasMMS3Table hM v ε) with
      | some e =>
          exact tripleAlloc (e.bundle1 : Set α) (e.bundle2 : Set α)
            (M \ ((e.bundle1 : Set α) ∪ (e.bundle2 : Set α)))
      | none => exact tripleAlloc M ∅ ∅

private lemma fptasMMS3Table_length_le {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) (ε : ℝ) :
    (fptasMMS3Table hM v ε).length ≤ (Nat.ceil (9 * (hM.toFinset.card : ℝ) / ε) + 2) ^ 2 := by
  classical
  dsimp only [fptasMMS3Table]
  have hsum : ∑ x ∈ hM.toFinset.toList.toFinset, fptasMMS3Weights hM v ε x ≤
      Nat.ceil (9 * (hM.toFinset.card : ℝ) / ε) + 1 := by
    rw [Finset.toList_toFinset]
    exact scaled_weight_sum_le hM hv hnn _
  exact dpTable3_length_le _ _ (Finset.nodup_toList _) _ hsum

private lemma finset_triple_alloc_of_dp3 [DecidableEq α] {M : Set α} (hM : M.Finite)
    {B1 B2 : Finset α} (h1M : (B1 : Set α) ⊆ M) (h2M : (B2 : Set α) ⊆ M)
    (hdisj : Disjoint B1 B2) :
    GameTheory.IsAllocationOn M
      (tripleAlloc (B1 : Set α) (B2 : Set α) ((hM.toFinset \ (B1 ∪ B2) : Finset α) : Set α)) := by
  rw [isAllocationOn_tripleAlloc_iff]
  refine ⟨?_, Finset.disjoint_coe.mpr hdisj,
    Finset.disjoint_coe.mpr (Finset.disjoint_sdiff.mono_left Finset.subset_union_left),
    Finset.disjoint_coe.mpr (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)⟩
  ext x; simp only [Finset.mem_coe, Set.mem_union, Finset.mem_sdiff, Finset.mem_union,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ((h | h) | ⟨h, _⟩); exacts [h1M h, h2M h, h]
  · intro hx; by_cases h12 : x ∈ B1 ∨ x ∈ B2; exacts [Or.inl h12, Or.inr ⟨hx, h12⟩]

private lemma finset_triple_weight_sum {M : Set α} (hM : M.Finite)
    {Q : Fin 3 → Set α} (hQ : GameTheory.IsAllocationOn M Q) (w : α → ℕ) :
    ∑ x ∈ (hQ.finite hM 0).toFinset, w x + ∑ x ∈ (hQ.finite hM 1).toFinset, w x +
      ∑ x ∈ (hQ.finite hM 2).toFinset, w x = ∑ x ∈ hM.toFinset, w x := by
  classical
  have hd : ∀ i j : Fin 3, i ≠ j →
      Disjoint (hQ.finite hM i).toFinset (hQ.finite hM j).toFinset := fun i j hij ↦
    Finset.disjoint_left.mpr fun x hi hj ↦ Set.disjoint_left.mp (hQ.disjoint hij)
      ((Set.Finite.mem_toFinset _).mp hi) ((Set.Finite.mem_toFinset _).mp hj)
  have hu : (hQ.finite hM 0).toFinset ∪ (hQ.finite hM 1).toFinset ∪ (hQ.finite hM 2).toFinset =
      hM.toFinset := by
    ext x; simp only [Finset.mem_union, Set.Finite.mem_toFinset]
    constructor
    · rintro ((h | h) | h); exacts [hQ.subset 0 h, hQ.subset 1 h, hQ.subset 2 h]
    · intro hx; rcases Set.mem_iUnion.mp (hQ.iUnion_eq.symm ▸ hx) with ⟨i, hi⟩
      fin_cases i; exacts [Or.inl (Or.inl hi), Or.inl (Or.inr hi), Or.inr hi]
  rw [← Finset.sum_union (hd 0 1 (by decide)),
    ← Finset.sum_union
      (Finset.disjoint_union_left.mpr ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩), hu]

private lemma fptasMMS3_dp_branch {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {ε : ℝ} (hε : 0 < ε) (hVpos : 0 < v M) (hsmall : ∀ g ∈ M, v {g} < v M / 3) :
    open scoped Classical in
    let Mf := hM.toFinset
    let W := ∑ g ∈ Mf, fptasMMS3Weights hM v ε g
    let A := match listArgMax (fun e : DP3Entry α ↦
        min e.key.sum1 (min e.key.sum2 (W - e.key.sum1 - e.key.sum2)))
        (fptasMMS3Table hM v ε) with
      | some e => tripleAlloc (e.bundle1 : Set α) (e.bundle2 : Set α)
          (M \ ((e.bundle1 : Set α) ∪ (e.bundle2 : Set α)))
      | none => tripleAlloc M ∅ ∅
    GameTheory.IsAllocationOn M A ∧ ∀ j, (1 - ε) * mmsVal M 3 v ≤ v (A j) := by
  classical
  intro Mf W A
  let L := Mf.toList; let w := fptasMMS3Weights hM v ε
  have hLnd : L.Nodup := Finset.nodup_toList Mf
  have hLm : ∀ x, x ∈ L ↔ x ∈ M := fun x ↦ by simp [L, Mf]
  obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 3 v
  let Q0f := (hQ.finite hM 0).toFinset
  let Q1f := (hQ.finite hM 1).toFinset
  let Q2f := (hQ.finite hM 2).toFinset
  have hQ01 : Disjoint Q0f Q1f := Finset.disjoint_left.mpr fun x h0 h1 ↦
    Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 3) ≠ 1))
      ((Set.Finite.mem_toFinset _).mp h0) ((Set.Finite.mem_toFinset _).mp h1)
  obtain ⟨eopt, heopt_mem, heopt_k⟩ := dpTable3_complete w L hLnd Q0f Q1f
    (fun x hx ↦ (hLm x).mpr (hQ.subset 0 ((Set.Finite.mem_toFinset _).mp hx)))
    (fun x hx ↦ (hLm x).mpr (hQ.subset 1 ((Set.Finite.mem_toFinset _).mp hx))) hQ01
  have htab_ne : fptasMMS3Table hM v ε ≠ [] := fun h ↦ by
    dsimp only [fptasMMS3Table] at h; rw [h] at heopt_mem; exact List.not_mem_nil heopt_mem
  obtain ⟨eb, heb_mem, heb_eq, heb_max⟩ := listArgMax_spec
    (fun e : DP3Entry α ↦ min e.key.sum1 (min e.key.sum2 (W - e.key.sum1 - e.key.sum2))) htab_ne
  let S3f : Finset α := Mf \ (eb.bundle1 ∪ eb.bundle2)
  have hS3_coe : (S3f : Set α) = M \ ((eb.bundle1 : Set α) ∪ (eb.bundle2 : Set α)) := by
    ext x; simp [S3f, Mf]
  have hA_eq : A = tripleAlloc (eb.bundle1 : Set α) (eb.bundle2 : Set α) (S3f : Set α) := by
    dsimp only [A]; rw [heb_eq, hS3_coe]
  obtain ⟨h1L, h2L, hdisj, hs1, hs2⟩ :=
    dpTable3_valid w L hLnd eb (by simpa [fptasMMS3Table] using heb_mem)
  have h1M : (eb.bundle1 : Set α) ⊆ M := fun x hx ↦ (hLm x).mp (h1L x hx)
  have h2M : (eb.bundle2 : Set α) ⊆ M := fun x hx ↦ (hLm x).mp (h2L x hx)
  have h3M : (S3f : Set α) ⊆ M :=
    fun x hx ↦ (Set.Finite.mem_toFinset hM).mp (Finset.mem_sdiff.mp hx).1
  refine ⟨hA_eq ▸ finset_triple_alloc_of_dp3 hM h1M h2M hdisj, ?_⟩
  let K : ℕ := Nat.ceil (9 * (Mf.card : ℝ) / ε) + 1
  let s : ℝ := (K : ℝ) / v M
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hK_pos hVpos
  have hW_Q : ∑ x ∈ Q0f, w x + ∑ x ∈ Q1f, w x + ∑ x ∈ Q2f, w x = W :=
    finset_triple_weight_sum hM hQ w
  have hW_S : eb.key.sum1 + eb.key.sum2 + ∑ x ∈ S3f, w x = W := by
    rw [← hs1, ← hs2, ← Finset.sum_union hdisj, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.union_subset
        (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (h1M hx))
        (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (h2M hx)))]
  have hopt_le : min (∑ x ∈ Q0f, w x) (min (∑ x ∈ Q1f, w x) (∑ x ∈ Q2f, w x)) ≤
      min eb.key.sum1 (min eb.key.sum2 (∑ x ∈ S3f, w x)) := by
    have hraw := heb_max eopt (by simpa [fptasMMS3Table] using heopt_mem)
    rw [heopt_k] at hraw
    dsimp only [] at hraw
    have hq : W - ∑ x ∈ Q0f, w x - ∑ x ∈ Q1f, w x = ∑ x ∈ Q2f, w x := by omega
    have hs' : W - eb.key.sum1 - eb.key.sum2 = ∑ x ∈ S3f, w x := by omega
    rwa [hq, hs'] at hraw
  have hQb : ∀ (Qf : Finset α) (j : Fin 3), (Qf : Set α) = Q j →
      s * mmsVal M 3 v - (Mf.card : ℝ) ≤ ((∑ x ∈ Qf, w x : ℕ) : ℝ) := fun Qf j hQf ↦ by
    have hsub : (Qf : Set α) ⊆ M := hQf ▸ hQ.subset j
    have hfl := (floor_sum_bounds hv hnn (le_of_lt hs_pos) hsub).1
    have hcard : (Qf.card : ℝ) ≤ (Mf.card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (hsub hx)
    have hmmsj : mmsVal M 3 v ≤ v (Qf : Set α) := by
      rw [hQf, hQeq]; exact GameTheory.bundleMin_le Q v j
    have hcast : ((∑ x ∈ Qf, w x : ℕ) : ℝ) = ∑ g ∈ Qf, (Nat.floor (s * v {g}) : ℝ) := by
      dsimp only [w, fptasMMS3Weights, K, s]; push_cast; rfl
    nlinarith [mul_le_mul_of_nonneg_left hmmsj (le_of_lt hs_pos)]
  have hlb_nat : s * mmsVal M 3 v - (Mf.card : ℝ) ≤
      min ((eb.key.sum1 : ℕ) : ℝ)
        (min ((eb.key.sum2 : ℕ) : ℝ) ((∑ x ∈ S3f, w x : ℕ) : ℝ)) :=
    (le_min (hQb Q0f 0 (Set.Finite.coe_toFinset _))
      (le_min (hQb Q1f 1 (Set.Finite.coe_toFinset _))
        (hQb Q2f 2 (Set.Finite.coe_toFinset _)))).trans (by exact_mod_cast hopt_le)
  have hms_le : (Mf.card : ℝ) / s ≤ ε * mmsVal M 3 v := by
    have h1 : (Mf.card : ℝ) / s = (Mf.card : ℝ) * v M / (K : ℝ) := by
      simp only [s, div_div_eq_mul_div]
    have hK_ge : 9 * (Mf.card : ℝ) / ε ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [K]; exact_mod_cast Nat.le_succ _)
    rw [h1, div_le_iff₀ hK_pos]
    have h2 : 9 * (Mf.card : ℝ) ≤ ε * (K : ℝ) := by linarith [(div_le_iff₀ hε).mp hK_ge]
    nlinarith [mms3_ge_ninth_of_small_items hM hv hnn hsmall]
  intro j; rw [hA_eq]; fin_cases j
  · simp only [Fin.zero_eta, tripleAlloc_zero]
    have hs1' : ∑ g ∈ eb.bundle1, Nat.floor (s * v {g}) = eb.key.sum1 := hs1
    exact rounded_good_bundle_approx hM hv hnn hs_pos hms_le h1M
      (by rw [hs1']; exact hlb_nat.trans (min_le_left _ _))
  · simp only [Fin.mk_one, tripleAlloc_one]
    have hs2' : ∑ g ∈ eb.bundle2, Nat.floor (s * v {g}) = eb.key.sum2 := hs2
    exact rounded_good_bundle_approx hM hv hnn hs_pos hms_le h2M
      (by rw [hs2']; exact hlb_nat.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · simp only [Fin.reduceFinMk, tripleAlloc_two]
    exact rounded_good_bundle_approx hM hv hnn hs_pos hms_le h3M
      (hlb_nat.trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- Explicit rounded-DP FPTAS theorem for 3-agent goods MMS: `fptasMMS3 hM v ε` is a 3-allocation
achieving `(1 - ε) * MMS(v, 3)` on every bundle, with DP table size `≤ (⌈9|M|/ε⌉ + 2)²`. -/
theorem fptasMMS3_spec {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {ε : ℝ} (hε : 0 < ε) :
    let A := fptasMMS3 hM v ε
    GameTheory.IsAllocationOn M A ∧
      (∀ j, (1 - ε) * mmsVal M 3 v ≤ v (A j)) ∧
      (fptasMMS3Table hM v ε).length ≤ (Nat.ceil (9 * (hM.toFinset.card : ℝ) / ε) + 2) ^ 2 := by
  classical
  refine ⟨?_, ?_, fptasMMS3Table_length_le hM hv hnn ε⟩
  · dsimp only [fptasMMS3]; split_ifs with hV0 hbig
    · exact isAllocationOn_tripleAlloc_iff.mpr ⟨by simp, by simp, by simp, by simp⟩
    · obtain ⟨hgM, _⟩ := hbig.choose_spec
      have hMg_sub : M \ {hbig.choose} ⊆ M := Set.sdiff_subset
      obtain ⟨hP2, _, _⟩ := fptasMMS2_spec (hM.subset hMg_sub) (hv.mono hMg_sub)
        (GameTheory.isNonnegOn_iff.mpr fun x hx ↦
          GameTheory.isNonnegOn_iff.mp hnn x (hMg_sub hx)) hε
      have hP2U : fptasMMS2 (hM.subset hMg_sub) v ε 0 ∪ fptasMMS2 (hM.subset hMg_sub) v ε 1 =
          M \ {hbig.choose} := by
        ext x
        have hu := Set.ext_iff.mp hP2.iUnion_eq x
        simpa only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two] using hu
      rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨by
          rw [Set.union_assoc, hP2U, Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hgM)],
        disjoint_sdiff_self_right.mono_right (hP2.subset 0),
        disjoint_sdiff_self_right.mono_right (hP2.subset 1),
        hP2.disjoint (by decide : (0 : Fin 2) ≠ 1)⟩
    · push Not at hbig
      have hVpos : 0 < v M :=
        lt_of_le_of_ne (hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
      exact (fptasMMS3_dp_branch hM hv hnn hε hVpos hbig).1
  · dsimp only [fptasMMS3]; split_ifs with hV0 hbig
    · have hmms_eq : mmsVal M 3 v = 0 := le_antisymm
        (by simpa [propShare_def, hV0] using mmsVal_le_propShare hM 3 hv)
        (mmsVal_nonneg hM 3 hv hnn)
      intro j; rw [hmms_eq, mul_zero]; fin_cases j <;> simp [hV0, hv.empty]
    · obtain ⟨hgM, hgv⟩ := hbig.choose_spec
      have hMg_sub : M \ {hbig.choose} ⊆ M := Set.sdiff_subset
      obtain ⟨hP2, hP2_approx, _⟩ := fptasMMS2_spec (hM.subset hMg_sub) (hv.mono hMg_sub)
        (GameTheory.isNonnegOn_iff.mpr fun x hx ↦
          GameTheory.isNonnegOn_iff.mp hnn x (hMg_sub hx)) hε
      have hmms_red := mms3_le_mms2_sdiff hM hv hnn hgM
      have hmms_nn := mmsVal_nonneg hM 3 hv hnn
      have hprop := mmsVal_le_propShare hM 3 hv
      simp only [propShare_def] at hprop
      have hP2_step : ∀ k : Fin 2,
          (1 - ε) * mmsVal M 3 v ≤ v (fptasMMS2 (hM.subset hMg_sub) v ε k) := fun k ↦ by
        by_cases h1e : 0 ≤ 1 - ε
        · exact (mul_le_mul_of_nonneg_left hmms_red h1e).trans (hP2_approx k)
        · have hnnk := hv.nonneg_of_isNonnegOn hnn ((hP2.subset k).trans hMg_sub)
            (hM.subset ((hP2.subset k).trans hMg_sub))
          nlinarith
      intro j; fin_cases j
      · simp only [Fin.zero_eta, tripleAlloc_zero]; nlinarith
      · simp only [Fin.mk_one, tripleAlloc_one]; exact hP2_step 0
      · simp only [Fin.reduceFinMk, tripleAlloc_two]; exact hP2_step 1
    · push Not at hbig
      have hVpos : 0 < v M :=
        lt_of_le_of_ne (hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
      exact (fptasMMS3_dp_branch hM hv hnn hε hVpos hbig).2

/-- Rounded natural weights for the 3-agent chores FPTAS (`K = ⌈3|M|/ε⌉ + 1`). -/
noncomputable def fptasChoresMMS3Weights {M : Set α} (hM : M.Finite) (c : Set α → ℝ) (ε : ℝ) :
    α → ℕ :=
  let K : ℕ := Nat.ceil (3 * (hM.toFinset.card : ℝ) / ε) + 1
  fun g ↦ Nat.floor (((K : ℝ) / c M) * c {g})

/-- 2D DP table built by the 3-agent chores FPTAS. -/
noncomputable def fptasChoresMMS3Table {M : Set α} (hM : M.Finite) (c : Set α → ℝ) (ε : ℝ) :
    List (DP3Entry α) := by
  classical
  exact dpTable3 (fptasChoresMMS3Weights hM c ε) hM.toFinset.toList

/-- Explicit 3-agent chores makespan MMS FPTAS algorithm. -/
noncomputable def fptasChoresMMS3 {M : Set α} (hM : M.Finite) (c : Set α → ℝ) (ε : ℝ) :
    Fin 3 → Set α := by
  classical
  by_cases hV0 : c M = 0
  · exact tripleAlloc M ∅ ∅
  · let Mf := hM.toFinset
    let W : ℕ := ∑ g ∈ Mf, fptasChoresMMS3Weights hM c ε g
    match listArgMin (fun e : DP3Entry α ↦
        max e.key.sum1 (max e.key.sum2 (W - e.key.sum1 - e.key.sum2)))
        (fptasChoresMMS3Table hM c ε) with
    | some e =>
        exact tripleAlloc (e.bundle1 : Set α) (e.bundle2 : Set α)
          (M \ ((e.bundle1 : Set α) ∪ (e.bundle2 : Set α)))
    | none => exact tripleAlloc M ∅ ∅

private lemma fptasChoresMMS3Table_length_le {M : Set α} (hM : M.Finite) {c : Set α → ℝ}
    (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c) (ε : ℝ) :
    (fptasChoresMMS3Table hM c ε).length ≤
      (Nat.ceil (3 * (hM.toFinset.card : ℝ) / ε) + 2) ^ 2 := by
  classical
  dsimp only [fptasChoresMMS3Table]
  have hsum : ∑ x ∈ hM.toFinset.toList.toFinset, fptasChoresMMS3Weights hM c ε x ≤
      Nat.ceil (3 * (hM.toFinset.card : ℝ) / ε) + 1 := by
    rw [Finset.toList_toFinset]
    exact scaled_weight_sum_le hM hc hnn _
  exact dpTable3_length_le _ _ (Finset.nodup_toList _) _ hsum

private lemma fptasChoresMMS3_dp_branch {M : Set α} (hM : M.Finite)
    {c : Set α → ℝ} (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c)
    {ε : ℝ} (hε : 0 < ε) (hVpos : 0 < c M) :
    open scoped Classical in
    let Mf := hM.toFinset
    let W := ∑ g ∈ Mf, fptasChoresMMS3Weights hM c ε g
    let A := match listArgMin (fun e : DP3Entry α ↦
        max e.key.sum1 (max e.key.sum2 (W - e.key.sum1 - e.key.sum2)))
        (fptasChoresMMS3Table hM c ε) with
      | some e => tripleAlloc (e.bundle1 : Set α) (e.bundle2 : Set α)
          (M \ ((e.bundle1 : Set α) ∪ (e.bundle2 : Set α)))
      | none => tripleAlloc M ∅ ∅
    GameTheory.IsAllocationOn M A ∧ ∀ j, c (A j) ≤ (1 + ε) * mmsChoresVal M 3 c := by
  classical
  intro Mf W A
  let L := Mf.toList; let w := fptasChoresMMS3Weights hM c ε
  have hLnd : L.Nodup := Finset.nodup_toList Mf
  have hLm : ∀ x, x ∈ L ↔ x ∈ M := fun x ↦ by simp [L, Mf]
  obtain ⟨Q, hQ, hQeq⟩ := exists_chores_mms_partition hM 3 c
  let Q0f := (hQ.finite hM 0).toFinset
  let Q1f := (hQ.finite hM 1).toFinset
  let Q2f := (hQ.finite hM 2).toFinset
  have hQ01 : Disjoint Q0f Q1f := Finset.disjoint_left.mpr fun x h0 h1 ↦
    Set.disjoint_left.mp (hQ.disjoint (by decide : (0 : Fin 3) ≠ 1))
      ((Set.Finite.mem_toFinset _).mp h0) ((Set.Finite.mem_toFinset _).mp h1)
  obtain ⟨eopt, heopt_mem, heopt_k⟩ := dpTable3_complete w L hLnd Q0f Q1f
    (fun x hx ↦ (hLm x).mpr (hQ.subset 0 ((Set.Finite.mem_toFinset _).mp hx)))
    (fun x hx ↦ (hLm x).mpr (hQ.subset 1 ((Set.Finite.mem_toFinset _).mp hx))) hQ01
  have htab_ne : fptasChoresMMS3Table hM c ε ≠ [] := fun h ↦ by
    dsimp only [fptasChoresMMS3Table] at h; rw [h] at heopt_mem; exact List.not_mem_nil heopt_mem
  obtain ⟨eb, heb_mem, heb_eq, heb_min⟩ := listArgMin_spec
    (fun e : DP3Entry α ↦ max e.key.sum1 (max e.key.sum2 (W - e.key.sum1 - e.key.sum2))) htab_ne
  let S3f : Finset α := Mf \ (eb.bundle1 ∪ eb.bundle2)
  have hS3_coe : (S3f : Set α) = M \ ((eb.bundle1 : Set α) ∪ (eb.bundle2 : Set α)) := by
    ext x; simp [S3f, Mf]
  have hA_eq : A = tripleAlloc (eb.bundle1 : Set α) (eb.bundle2 : Set α) (S3f : Set α) := by
    dsimp only [A]; rw [heb_eq, hS3_coe]
  obtain ⟨h1L, h2L, hdisj, hs1, hs2⟩ :=
    dpTable3_valid w L hLnd eb (by simpa [fptasChoresMMS3Table] using heb_mem)
  have h1M : (eb.bundle1 : Set α) ⊆ M := fun x hx ↦ (hLm x).mp (h1L x hx)
  have h2M : (eb.bundle2 : Set α) ⊆ M := fun x hx ↦ (hLm x).mp (h2L x hx)
  have h3M : (S3f : Set α) ⊆ M :=
    fun x hx ↦ (Set.Finite.mem_toFinset hM).mp (Finset.mem_sdiff.mp hx).1
  refine ⟨hA_eq ▸ finset_triple_alloc_of_dp3 hM h1M h2M hdisj, ?_⟩
  let K : ℕ := Nat.ceil (3 * (Mf.card : ℝ) / ε) + 1
  let s : ℝ := (K : ℝ) / c M
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hK_pos hVpos
  have hW_Q : ∑ x ∈ Q0f, w x + ∑ x ∈ Q1f, w x + ∑ x ∈ Q2f, w x = W :=
    finset_triple_weight_sum hM hQ w
  have hW_S : eb.key.sum1 + eb.key.sum2 + ∑ x ∈ S3f, w x = W := by
    rw [← hs1, ← hs2, ← Finset.sum_union hdisj, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.union_subset
        (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (h1M hx))
        (fun x hx ↦ (Set.Finite.mem_toFinset hM).mpr (h2M hx)))]
  have hopt_le : max eb.key.sum1 (max eb.key.sum2 (∑ x ∈ S3f, w x)) ≤
      max (∑ x ∈ Q0f, w x) (max (∑ x ∈ Q1f, w x) (∑ x ∈ Q2f, w x)) := by
    have hraw := heb_min eopt (by simpa [fptasChoresMMS3Table] using heopt_mem)
    rw [heopt_k] at hraw
    dsimp only [] at hraw
    have hq : W - ∑ x ∈ Q0f, w x - ∑ x ∈ Q1f, w x = ∑ x ∈ Q2f, w x := by omega
    have hs' : W - eb.key.sum1 - eb.key.sum2 = ∑ x ∈ S3f, w x := by omega
    rwa [hq, hs'] at hraw
  have hQb : ∀ (Qf : Finset α) (j : Fin 3), (Qf : Set α) = Q j →
      ((∑ x ∈ Qf, w x : ℕ) : ℝ) ≤ s * mmsChoresVal M 3 c := fun Qf j hQf ↦ by
    have hfl := (floor_sum_bounds hc hnn (le_of_lt hs_pos) (hQf ▸ hQ.subset j)).2
    have hmmsj : c (Qf : Set α) ≤ mmsChoresVal M 3 c := by rw [hQf, hQeq]; exact le_bundleMax Q c j
    have hcast : ((∑ x ∈ Qf, w x : ℕ) : ℝ) = ∑ g ∈ Qf, (Nat.floor (s * c {g}) : ℝ) := by
      dsimp only [w, fptasChoresMMS3Weights, K, s]; push_cast; rfl
    nlinarith [mul_le_mul_of_nonneg_left hmmsj (le_of_lt hs_pos)]
  have hopt_real :
      max ((eb.key.sum1 : ℕ) : ℝ) (max ((eb.key.sum2 : ℕ) : ℝ) ((∑ x ∈ S3f, w x : ℕ) : ℝ)) ≤
      max ((∑ x ∈ Q0f, w x : ℕ) : ℝ)
        (max ((∑ x ∈ Q1f, w x : ℕ) : ℝ) ((∑ x ∈ Q2f, w x : ℕ) : ℝ)) := by
    exact_mod_cast hopt_le
  have hub_nat :
      max ((eb.key.sum1 : ℕ) : ℝ)
        (max ((eb.key.sum2 : ℕ) : ℝ) ((∑ x ∈ S3f, w x : ℕ) : ℝ)) ≤ s * mmsChoresVal M 3 c :=
    hopt_real.trans
      (max_le (hQb Q0f 0 (Set.Finite.coe_toFinset _))
        (max_le (hQb Q1f 1 (Set.Finite.coe_toFinset _))
          (hQb Q2f 2 (Set.Finite.coe_toFinset _))))
  have hms_le : (Mf.card : ℝ) / s ≤ ε * mmsChoresVal M 3 c := by
    have h1 : (Mf.card : ℝ) / s = (Mf.card : ℝ) * c M / (K : ℝ) := by
      simp only [s, div_div_eq_mul_div]
    have hK_ge : 3 * (Mf.card : ℝ) / ε ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [K]; exact_mod_cast Nat.le_succ _)
    have hlb : c M / 3 ≤ mmsChoresVal M 3 c := by
      simpa [propShare_def] using propShare_le_mmsChoresVal hM 3 hc
    rw [h1, div_le_iff₀ hK_pos]
    have h2 : 3 * (Mf.card : ℝ) ≤ ε * (K : ℝ) := by linarith [(div_le_iff₀ hε).mp hK_ge]
    nlinarith
  intro j; rw [hA_eq]; fin_cases j
  · simp only [Fin.zero_eta, tripleAlloc_zero]
    have hs1' : ∑ g ∈ eb.bundle1, Nat.floor (s * c {g}) = eb.key.sum1 := hs1
    exact rounded_chore_bundle_approx hM hc hnn hs_pos hms_le h1M
      (by rw [hs1']; exact (le_max_left _ _).trans hub_nat)
  · simp only [Fin.mk_one, tripleAlloc_one]
    have hs2' : ∑ g ∈ eb.bundle2, Nat.floor (s * c {g}) = eb.key.sum2 := hs2
    exact rounded_chore_bundle_approx hM hc hnn hs_pos hms_le h2M
      (by rw [hs2']; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hub_nat)
  · simp only [Fin.reduceFinMk, tripleAlloc_two]
    exact rounded_chore_bundle_approx hM hc hnn hs_pos hms_le h3M
      (((le_max_right _ _).trans (le_max_right _ _)).trans hub_nat)

/-- Explicit rounded-DP FPTAS theorem for 3-agent chores MMS: `fptasChoresMMS3 hM c ε` achieves
cost `≤ (1 + ε) * MMS(c, 3)` on every bundle, with DP table size `≤ (⌈3|M|/ε⌉ + 2)²`. -/
theorem fptasChoresMMS3_spec {M : Set α} (hM : M.Finite) {c : Set α → ℝ}
    (hc : GameTheory.IsAdditiveOn M c) (hnn : GameTheory.IsNonnegOn M c)
    {ε : ℝ} (hε : 0 < ε) :
    let A := fptasChoresMMS3 hM c ε
    GameTheory.IsAllocationOn M A ∧
      (∀ j, c (A j) ≤ (1 + ε) * mmsChoresVal M 3 c) ∧
      (fptasChoresMMS3Table hM c ε).length ≤
        (Nat.ceil (3 * (hM.toFinset.card : ℝ) / ε) + 2) ^ 2 := by
  classical
  refine ⟨?_, ?_, fptasChoresMMS3Table_length_le hM hc hnn ε⟩
  · dsimp only [fptasChoresMMS3]; split_ifs with hV0
    · exact isAllocationOn_tripleAlloc_iff.mpr ⟨by simp, by simp, by simp, by simp⟩
    · have hVpos : 0 < c M :=
        lt_of_le_of_ne (hc.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
      exact (fptasChoresMMS3_dp_branch hM hc hnn hε hVpos).1
  · dsimp only [fptasChoresMMS3]; split_ifs with hV0
    · have hmms_nn := mmsChoresVal_nonneg hM 3 hc hnn
      intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        tripleAlloc_zero, tripleAlloc_one, tripleAlloc_two, hV0, hc.empty] <;> nlinarith
    · have hVpos : 0 < c M :=
        lt_of_le_of_ne (hc.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (Ne.symm hV0)
      exact (fptasChoresMMS3_dp_branch hM hc hnn hε hVpos).2

/-- Corollary H.2 (`cor:chores-immx-fptas`, explicit FPTAS algorithm): running `fptasChoresMMS3`
for the divider and passing the result into `choresThreeAgentAlloc` yields a `(1 + ε)-IMMX`
allocation with DP table size `≤ (⌈3|M|/ε⌉ + 2)²`. -/
theorem corollary_chores_immx_fptas {M : Set α} (hM : M.Finite)
    {c : Fin 3 → Set α → ℝ}
    (hc : ∀ i, GameTheory.IsAdditiveOn M (c i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (c i))
    {d s ch : Fin 3} (hds : d ≠ s) (hdch : d ≠ ch) (hsch : s ≠ ch)
    {ε : ℝ} (hε : 0 < ε) :
    let P := fptasChoresMMS3 hM (c d) ε
    let X := choresThreeAgentAlloc hM c d s ch P
    GameTheory.IsAllocationOn M X ∧
      c d (X d) ≤ (1 + ε) * mmsChoresVal M 3 (c d) ∧
      c ch (X ch) ≤ propShare M 3 (c ch) ∧
      (c s (X s) ≤ propShare M 3 (c s) ∨ IsChoresEFXSatisfied (c s) X s) ∧
      IsChoresEpsIMMX M 3 c ε X ∧
      (fptasChoresMMS3Table hM (c d) ε).length ≤
        (Nat.ceil (3 * (hM.toFinset.card : ℝ) / ε) + 2) ^ 2 := by
  obtain ⟨hP, hP_approx, htab⟩ := fptasChoresMMS3_spec hM (hc d) (hnn d) hε
  obtain ⟨hX, hd_ok, hch_ok, hs_ok, himmx⟩ :=
    corollary_chores_immx_approx hM hc hnn hds hdch hsch (le_of_lt hε) hP hP_approx
  exact ⟨hX, hd_ok, hch_ok, hs_ok, himmx, htab⟩

end ExplicitFPTAS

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
  have hint_sub : ∀ S : Set α, S ⊆ M → ∃ k : ℕ, v S = (k : ℝ) := fun S hSM ↦ by
    classical
    have hSf := hM.subset hSM
    rw [(GameTheory.isAdditiveOn_iff.mp hv) hSM hSf]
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
    exact h1.trans
      (div_le_self (le_of_lt hWpos) (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)))
  have herr : (1 / (10 * v M)) * mmsVal M n v < 1 := by
    have h1 : (1 / (10 * v M)) * mmsVal M n v ≤ (1 / (10 * v M)) * v M :=
      mul_le_mul_of_nonneg_left hmms_le_W (by positivity)
    have h2 : (1 / (10 * v M)) * v M = 1 / 10 := by field_simp [ne_of_gt hWpos]
    linarith
  intro j
  obtain ⟨a_int, ha_int⟩ := hint_sub (A j) (hA.subset j)
  have hge := happrox j
  rw [hmms_int, ha_int] at hge ⊢
  rw [hmms_int] at herr
  have hnat : m_int ≤ a_int := by
    by_contra hlt; push Not at hlt
    have hleR : (a_int : ℝ) + 1 ≤ (m_int : ℝ) := by exact_mod_cast (hlt : a_int + 1 ≤ m_int)
    linarith
  exact_mod_cast hnat

end IntegralExactMMS

end Papers.arxiv_2602_14668
