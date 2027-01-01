/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.TreeFrontier

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared preprocessing of dependency lists

The preprocessing in Remark 5.2 first groups scope entries by variable. Each entry then
visits the constraints incident to its variable. Repeated encounters of the same pair are
charged before deduplication. The resulting table can be shared by all recursive calls.
The second part implements the active adjacency lists used by the search, counting also
the visits to inactive constraints when the family is restricted.
-/

public section

open Finset

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

/-- Open each constraint scope once and enumerate its variable and constraint pairs. -/
@[expose] noncomputable def scopeRows (Φ : CSPFormula V Q C) :
    List C → List (V × C) × ℕ
  | [] => ([], 0)
  | c :: L =>
    let r := scopeRows Φ L
    ((Φ.vbl c).toList.map (fun v => (v, c)) ++ r.1, r.2 + 1)

omit [DecidableEq V] [DecidableEq C] in
lemma scopeRows_val (Φ : CSPFormula V Q C) (L : List C) :
    (scopeRows Φ L).1 = L.flatMap fun c => (Φ.vbl c).toList.map (fun v => (v, c)) := by
  induction L <;> simp [scopeRows, *]

omit [DecidableEq V] [DecidableEq C] in
lemma scopeRows_steps (Φ : CSPFormula V Q C) (L : List C) :
    (scopeRows Φ L).2 = L.length := by
  induction L <;> simp [scopeRows, *]

/-- Entries of the scope arrays with the associated constraint index. -/
@[expose] noncomputable def scopeEntries (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    List (V × C) :=
  (scopeRows Φ 𝒞.toList).1

omit [DecidableEq V] [DecidableEq C] in
lemma mem_scopeEntries (Φ : CSPFormula V Q C) (𝒞 : Finset C) (v : V) (c : C) :
    (v, c) ∈ scopeEntries Φ 𝒞 ↔ c ∈ 𝒞 ∧ v ∈ Φ.vbl c := by
  simp [scopeEntries, scopeRows_val]

omit [DecidableEq V] [DecidableEq C] in
lemma scopeEntries_length (Φ : CSPFormula V Q C) {𝒞 : Finset C} {k : ℕ}
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) : (scopeEntries Φ 𝒞).length ≤ k * 𝒞.card := by
  rw [scopeEntries, scopeRows_val, ← Finset.length_toList 𝒞]
  refine flatMap_bound _ _ fun c hc => ?_
  simpa using hk c (mem_toList.mp hc)

/-- Construct the variable-incidence table in one scan of the scope entries. -/
@[expose] noncomputable def incidenceTable (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    (V → Finset C) × ℕ :=
  setBuckets (fun e => some e.1) Prod.snd (scopeEntries Φ 𝒞)

lemma mem_incidenceTable (Φ : CSPFormula V Q C) (𝒞 : Finset C) (v : V) (c : C) :
    c ∈ (incidenceTable Φ 𝒞).1 v ↔ c ∈ 𝒞 ∧ v ∈ Φ.vbl c := by
  simp only [incidenceTable, mem_setBuckets, Option.some.injEq]
  constructor
  · rintro ⟨⟨w, d⟩, he, rfl, rfl⟩
    exact (mem_scopeEntries Φ _ _ _).mp he
  · exact fun h => ⟨(v, c), (mem_scopeEntries Φ _ _ _).mpr h, rfl, rfl⟩

lemma incidenceTable_card_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (v : V) :
    ((incidenceTable Φ 𝒞).1 v).card ≤ D + 1 := by
  let S := (incidenceTable Φ 𝒞).1 v
  by_cases h : S.Nonempty
  · obtain ⟨c, hc⟩ := h
    obtain ⟨hcC, hv⟩ := (mem_incidenceTable Φ _ _ _).mp hc
    have hs : S ⊆ insert c (𝒞.filter fun d => (Φ.depGraph 𝒞).Adj c d) := by
      intro d hd
      obtain ⟨hdC, hvd⟩ := (mem_incidenceTable Φ _ _ _).mp hd
      rcases eq_or_ne d c with rfl | hne
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr
          ⟨hdC, hcC, hdC, hne.symm, v, mem_inter.mpr ⟨hv, hvd⟩⟩)
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (hD c hcC)))
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)).trans_le (Nat.zero_le _)

/-- Generate all ordered pairs sharing a scope entry, retaining self visits and duplicates. -/
@[expose] noncomputable def dependencyVisits (I : V → Finset C) (L : List (V × C)) :
    List (C × C) :=
  L.flatMap fun e => (I e.1).toList.map (fun d => (e.2, d))

/-- Build the shared dependency table. The outer traversal opens one scope array per
constraint. The two inner scans charge incidence entries and candidate edges. -/
@[expose] noncomputable def dependencyTable (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    (C → Finset C) × ℕ :=
  let visit := scopeRows Φ 𝒞.toList
  let I := setBuckets (fun e => some e.1) Prod.snd visit.1
  let L := dependencyVisits I.1 visit.1
  let G := setBuckets (fun e => if e.1 = e.2 then none else some e.1) Prod.snd L
  (G.1, visit.2 + I.2 + G.2)

lemma mem_dependencyTable (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c d : C) :
    d ∈ (dependencyTable Φ 𝒞).1 c ↔ (Φ.depGraph 𝒞).Adj c d := by
  rw [dependencyTable]
  dsimp only
  rw [← scopeEntries, ← incidenceTable, mem_setBuckets]
  simp only [dependencyVisits, List.mem_flatMap,
    List.mem_map, Finset.mem_toList, mem_incidenceTable]
  constructor
  · rintro ⟨e, ⟨⟨v, u⟩, hu, w, ⟨hw, hv⟩, rfl⟩, he, rfl⟩
    obtain ⟨hu', huv⟩ := (mem_scopeEntries Φ _ _ _).mp hu
    split_ifs at he with h
    cases he
    exact ⟨hu', hw, h, v, mem_inter.mpr ⟨huv, hv⟩⟩
  · rintro ⟨hc, hd, hne, v, hv⟩
    obtain ⟨hvc, hvd⟩ := mem_inter.mp hv
    exact ⟨(c, d), ⟨(v, c), (mem_scopeEntries Φ _ _ _).mpr ⟨hc, hvc⟩, d, ⟨hd, hvd⟩, rfl⟩,
      ite_eq_right hne, rfl⟩

/-- The shared build costs at most m + km(D+2) visits, without oracle queries. -/
theorem dependencyTable_steps (Φ : CSPFormula V Q C) {𝒞 : Finset C} {k D : ℕ}
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) :
    (dependencyTable Φ 𝒞).2 ≤ 𝒞.card + k * 𝒞.card * (D + 2) := by
  have hL := scopeEntries_length Φ hk
  have hp : (dependencyVisits (incidenceTable Φ 𝒞).1 (scopeEntries Φ 𝒞)).length ≤
      (D + 1) * (scopeEntries Φ 𝒞).length := by
    refine flatMap_bound _ _ fun e _ => ?_
    simpa using incidenceTable_card_le Φ hD e.1
  simp only [dependencyTable, scopeRows_steps, setBuckets, stepScan_steps, length_toList]
  exact (Nat.add_le_add (Nat.add_le_add_left hL _) (hp.trans (Nat.mul_le_mul_left _ hL))).trans_eq
    (by ring)

lemma dependencyTable_row (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c : C) :
    (dependencyTable Φ 𝒞).1 c = 𝒞.filter (fun d => (Φ.depGraph 𝒞).Adj c d) := by
  ext d
  rw [mem_dependencyTable, mem_filter]
  exact ⟨fun h => ⟨h.2.1, h⟩, And.right⟩

/-- Read an active vertex's stored neighbors, testing one membership flag per entry. -/
@[expose] noncomputable def activeRow (G : C → Finset C) (A : Finset C) (c : C) :
    List C × ℕ :=
  let r := collectScan (fun d => d ∈ A) (G c).toList ∅
  (r.1.toList, r.2)

lemma activeRow_val (Φ : CSPFormula V Q C) {𝒞 A : Finset C} {c : C}
    (hA : A ⊆ 𝒞) (hc : c ∈ A) :
    (activeRow (dependencyTable Φ 𝒞).1 A c).1 = depList Φ A c := by
  simp only [activeRow, collectScan_val, empty_union, toList_toFinset, depList]
  congr 1
  ext d
  rw [mem_filter, mem_dependencyTable, mem_filter]
  exact ⟨fun h => ⟨h.2, hc, h.2, h.1.2.2⟩, fun h => ⟨Φ.depGraph_mono hA h.2, h.1⟩⟩

lemma activeRow_steps (Φ : CSPFormula V Q C) (𝒞 A : Finset C) (c : C) :
    (activeRow (dependencyTable Φ 𝒞).1 A c).2 = Φ.depDeg 𝒞 c := by
  rw [activeRow, collectScan_steps, length_toList, dependencyTable_row]
  rfl

/-- Read a sequence of rows, preserving repeated edges and counting all membership tests. -/
@[expose] noncomputable def activeRows (G : C → Finset C) (A : Finset C) :
    List C → List C × ℕ
  | [] => ([], 0)
  | c :: L =>
    let r := activeRow G A c
    let tail := activeRows G A L
    (r.1 ++ tail.1, r.2 + tail.2)

lemma activeRows_val (Φ : CSPFormula V Q C) {𝒞 A : Finset C} (hA : A ⊆ 𝒞)
    (L : List C) (hL : ∀ c ∈ L, c ∈ A) :
    (activeRows (dependencyTable Φ 𝒞).1 A L).1 = L.flatMap (depList Φ A) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [activeRows, List.flatMap_cons, activeRow_val Φ hA (hL c List.mem_cons_self),
      ih fun d hd => hL d (List.mem_cons_of_mem c hd)]

lemma activeRows_steps (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (A : Finset C)
    (L : List C) (hL : ∀ c ∈ L, c ∈ 𝒞) :
    (activeRows (dependencyTable Φ 𝒞).1 A L).2 ≤ D * L.length := by
  induction L with
  | nil => simp [activeRows]
  | cons c L ih =>
    rw [activeRows, activeRow_steps, List.length_cons, Nat.mul_succ, add_comm]
    exact Nat.add_le_add (ih fun d hd => hL d (List.mem_cons_of_mem c hd))
      (hD c (hL c List.mem_cons_self))

/-- Implement a frontier expansion with only the shared table and membership flags for A.
The counter includes scans of inactive entries as well as the queue and marking operations. -/
@[expose] noncomputable def indexedExpansion (G : C → Finset C) (A R : Finset C)
    (c : C) (s : TreeFrontier C) : TreeFrontier C × ℕ :=
  let first := activeRow G A c
  let second := activeRows G A first.1
  let mark := collectScan (fun _ => True) (c :: first.1) s.blocked
  let trim := deleteScan (c :: first.1) s.queue
  let add := collectScan (fun x => x ∉ mark.1 ∧ x ∉ R) second.1 trim.1
  (⟨add.1, mark.1⟩, mark.2 + trim.2 + add.2 + first.2 + second.2)

lemma indexedExpansion_eq (Φ : CSPFormula V Q C) {𝒞 A : Finset C} {c : C}
    (hA : A ⊆ 𝒞) (hc : c ∈ A) (R : Finset C) (s : TreeFrontier C) :
    let r := expandFrontier Φ A R c s
    indexedExpansion (dependencyTable Φ 𝒞).1 A R c s =
      (r.1, r.2 + Φ.depDeg 𝒞 c + (activeRows (dependencyTable Φ 𝒞).1 A (depList Φ A c)).2) := by
  have hn : ∀ d ∈ depList Φ A c, d ∈ A := fun d hd => ((mem_depList Φ A c d).mp hd).1
  rw [indexedExpansion]
  simp only [activeRow_val Φ hA hc, activeRows_val Φ hA _ hn, activeRow_steps]
  rfl

/-- Even when scanning inactive entries, the same bound as for the abstract frontier holds. -/
theorem indexedExpansion_steps_le (Φ : CSPFormula V Q C) {𝒞 A : Finset C} {c : C} {D : ℕ}
    (hD : ∀ d ∈ 𝒞, Φ.depDeg 𝒞 d ≤ D) (hA : A ⊆ 𝒞) (hc : c ∈ A) (R : Finset C)
    (s : TreeFrontier C) :
    (indexedExpansion (dependencyTable Φ 𝒞).1 A R c s).2 ≤ 2 * (D + 1) ^ 2 := by
  have ha : ∀ d ∈ A, Φ.depDeg A d ≤ D :=
    fun d hd => (Φ.depDeg_mono hA d).trans (hD d (hA hd))
  have hrows := activeRows_steps Φ hD A (depList Φ A c)
    fun d hd => hA ((mem_depList Φ A c d).mp hd).1
  rw [depList_length] at hrows
  rw [indexedExpansion_eq Φ hA hc]
  simp only [expandFrontier, collectScan_steps, deleteScan_steps, List.length_cons,
    depList_length]
  nlinarith [ha c hc, hD c (hA hc), twoHopList_length_le Φ ha hc, Nat.mul_le_mul_left D (ha c hc)]

end Papers.arxiv_2608_08616
