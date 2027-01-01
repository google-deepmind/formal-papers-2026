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

public import Papers.arxiv_2608_08616.ChildTraversal
public import Papers.arxiv_2608_08616.DeterministicTraversal
public import Papers.arxiv_2608_08616.GraphPreprocessing

/-!
# Maintaining active adjacency lists for recursive calls

A stored row lists the active neighbors of a vertex, even while the vertex itself is
inactive. Changing the flag of c therefore touches just one row per neighbor of c in
the shared input graph. The parent keeps its previous version when a child is prepared.

The representation invariant identifies the read operation with the entire list used by
the traversals, including order. The cost of editing the index is bounded for every
sequence of deletions and prefix insertions, even if some edits have no effect.
-/

public section

open Finset

namespace Papers.arxiv_2608_08616

/-- The membership flags and the current neighbor buckets, indexed by constraint. -/
structure ActiveGraph (C : Type*) where
  /-- The active family. -/
  family : Finset C
  /-- Each bucket contains just the active neighbors. -/
  rows : C → Finset C

namespace ActiveGraph

variable {C : Type*} [DecidableEq C]

/-- The representation invariant with respect to the shared table G. -/
@[expose] def indexFor (G : C → Finset C) (A : Finset C) : ActiveGraph C :=
  ⟨A, fun d => G d ∩ A⟩

/-- No active constraints. -/
@[expose] def empty : ActiveGraph C := ⟨∅, fun _ => ∅⟩

lemma indexFor_empty (G : C → Finset C) : indexFor G ∅ = empty := by
  simp [indexFor, empty]

/-- A lookup of the flag followed by an iterator over the stored row. -/
@[expose] noncomputable def read (H : ActiveGraph C) (c : C) : List C :=
  if c ∈ H.family then (H.rows c).toList else []

/-- Set one flag. -/
@[expose] def writeFlag (b : Bool) (c : C) (S : Finset C) : Finset C :=
  if b then insert c S else S.erase c

private lemma writeFlag_twice (b : Bool) (c : C) (S : Finset C) :
    writeFlag b c (writeFlag b c S) = writeFlag b c S := by
  cases b <;> simp [writeFlag]

/-- If c changes, visit only the rows indexed by entries of its full adjacency list. -/
@[expose] noncomputable def edit (G : C → Finset C) (b : Bool) (c : C) (H : ActiveGraph C) :
    ActiveGraph C × ℕ :=
  let r := stepScan (fun d M => Function.update M d (writeFlag b c (M d))) (G c).toList H.rows
  (⟨writeFlag b c H.family, r.1⟩, r.2 + 1)

private lemma edit_rows (b : Bool) (c d : C) (L : List C) (M : C → Finset C) :
    (stepScan (fun v N => Function.update N v (writeFlag b c (N v))) L M).1 d =
      if d ∈ L then writeFlag b c (M d) else M d := by
  induction L generalizing M with
  | nil => simp [stepScan]
  | cons v L ih =>
    rw [stepScan, ih]
    by_cases hv : d = v
    · subst v
      simp [writeFlag_twice]
    · simp [hv]

lemma edit_val {G : C → Finset C} (hs : ∀ c d, d ∈ G c ↔ c ∈ G d)
    (b : Bool) (c : C) (A : Finset C) :
    (edit G b c (indexFor G A)).1 = indexFor G (writeFlag b c A) := by
  unfold edit indexFor
  dsimp only
  congr 1
  funext d
  simp only [edit_rows, mem_toList, hs c d]
  ext x
  by_cases hx : x = c
  · subst x
    cases b <;> by_cases h : c ∈ G d <;> simp [writeFlag, h]
  · cases b <;> by_cases h : c ∈ G d <;> simp [writeFlag, hx, h]

lemma edit_steps (G : C → Finset C) (b : Bool) (c : C) (H : ActiveGraph C) :
    (edit G b c H).2 = (G c).card + 1 := by
  simp [edit, stepScan_steps]

/-- Deleting a list of vertices from a version of the graph. -/
@[expose] noncomputable def remove (G : C → Finset C) :
    List C → ActiveGraph C → ActiveGraph C × ℕ
  | [], H => (H, 0)
  | c :: L, H =>
    let u := edit G false c H
    let v := remove G L u.1
    (v.1, u.2 + v.2)

lemma remove_val {G : C → Finset C} (hs : ∀ c d, d ∈ G c ↔ c ∈ G d)
    (L : List C) (A : Finset C) :
    (remove G L (indexFor G A)).1 = indexFor G (deleteScan L A).1 := by
  induction L generalizing A with
  | nil => rfl
  | cons c L ih =>
    rw [remove, edit_val hs, ih]
    rfl

lemma remove_steps {G : C → Finset C} {D : ℕ} (hD : ∀ c, (G c).card ≤ D)
    (L : List C) (H : ActiveGraph C) :
    (remove G L H).2 ≤ (D + 1) * L.length := by
  induction L generalizing H with
  | nil => simp [remove]
  | cons c L ih =>
    rw [remove, edit_steps, List.length_cons, Nat.mul_succ, Nat.add_comm (_ * _)]
    exact Nat.add_le_add (Nat.succ_le_succ (hD c)) (ih _)

/-- Each prefix stores the new index, which is shared with the corresponding child. -/
@[expose] noncomputable def prefixes (G : C → Finset C) :
    List C → ActiveGraph C → List (ActiveGraph C × C) × ℕ
  | [], _ => ([], 0)
  | c :: L, H =>
    let u := edit G true c H
    let v := prefixes G L u.1
    ((u.1, c) :: v.1, u.2 + v.2)

lemma prefixes_val {G : C → Finset C} (hs : ∀ c d, d ∈ G c ↔ c ∈ G d)
    (L : List C) (A : Finset C) :
    (prefixes G L (indexFor G A)).1 =
      (childScan L A).1.map fun e => (indexFor G e.1, e.2) := by
  induction L generalizing A with
  | nil => rfl
  | cons c L ih =>
    rw [prefixes, edit_val hs, ih, childScan]
    rfl

lemma prefixes_steps {G : C → Finset C} {D : ℕ} (hD : ∀ c, (G c).card ≤ D)
    (L : List C) (H : ActiveGraph C) :
    (prefixes G L H).2 ≤ (D + 1) * L.length := by
  induction L generalizing H with
  | nil => simp [prefixes]
  | cons c L ih =>
    rw [prefixes, edit_steps, List.length_cons, Nat.mul_succ, Nat.add_comm (_ * _)]
    exact Nat.add_le_add (Nat.succ_le_succ (hD c)) (ih _)

/-- Restrict to the base of a recursive family, then extend it in the given order. -/
@[expose] noncomputable def children (G : C → Finset C) (H : ActiveGraph C) (R L : List C) :
    List (ActiveGraph C × C) × ℕ :=
  let u := remove G R H
  let v := prefixes G L u.1
  (v.1, u.2 + v.2)

lemma children_val {G : C → Finset C} (hs : ∀ c d, d ∈ G c ↔ c ∈ G d)
    (A : Finset C) (R L : List C) :
    (children G (indexFor G A) R L).1 =
      (childScan L (deleteScan R A).1).1.map fun e => (indexFor G e.1, e.2) := by
  rw [children, remove_val hs, prefixes_val hs]

lemma children_steps {G : C → Finset C} {D : ℕ} (hD : ∀ c, (G c).card ≤ D)
    (H : ActiveGraph C) (R L : List C) :
    (children G H R L).2 ≤ (D + 1) * (R.length + L.length) := by
  rw [children, Nat.mul_add]
  exact Nat.add_le_add (remove_steps hD _ _) (prefixes_steps hD _ _)

variable {V : Type*} {Q : V → Type*} [DecidableEq V]

lemma symmetric (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    ∀ c d, d ∈ (dependencyTable Φ 𝒞).1 c ↔ c ∈ (dependencyTable Φ 𝒞).1 d := by
  intro c d
  rw [mem_dependencyTable, mem_dependencyTable]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma degree (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) :
    ∀ c, ((dependencyTable Φ 𝒞).1 c).card ≤ D := by
  intro c
  by_cases hc : c ∈ 𝒞
  · rw [dependencyTable_row]
    exact hD c hc
  · have he : (dependencyTable Φ 𝒞).1 c = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun d hd => hc ((mem_dependencyTable Φ 𝒞 c d).mp hd).1
    simp [he]

lemma full (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    indexFor (dependencyTable Φ 𝒞).1 𝒞 = ⟨𝒞, (dependencyTable Φ 𝒞).1⟩ := by
  unfold indexFor
  congr 1
  funext c
  exact inter_eq_left.mpr fun d hd => ((mem_dependencyTable Φ 𝒞 c d).mp hd).2.1

/-- Looking up any row gives the exact list consumed by the traversal. -/
theorem read_eq (Φ : CSPFormula V Q C) {𝒞 A : Finset C} (hA : A ⊆ 𝒞) :
    (indexFor (dependencyTable Φ 𝒞).1 A).read = depList Φ A := by
  funext c
  by_cases hc : c ∈ A
  · simp only [read, indexFor, hc, ↓reduceIte, depList]
    congr 1
    ext d
    rw [mem_inter, mem_dependencyTable, mem_filter]
    exact ⟨fun h => ⟨h.2, hc, h.2, h.1.2.2⟩, fun h => ⟨Φ.depGraph_mono hA h.2, h.1⟩⟩
  · simp only [read, indexFor, hc, ↓reduceIte]
    exact (List.eq_nil_iff_forall_not_mem.mpr fun d hd =>
      hc ((mem_depList Φ A c d).mp hd).2.1).symm

/-- The family, adjacency iterator and root visible to a recursive call. -/
@[expose] noncomputable def view (e : ActiveGraph C × C) : Finset C × (C → List C) × C :=
  (e.1.family, e.1.read, e.2)

/-- Specification of a call in the active adjacency list model. -/
@[expose] noncomputable def call (Φ : CSPFormula V Q C) (e : Finset C × C) :
    Finset C × (C → List C) × C :=
  (e.1, depList Φ e.1, e.2)

private lemma views_eq (Φ : CSPFormula V Q C) {𝒞 A : Finset C} (hA : A ⊆ 𝒞)
    {L : List C} (hL : ∀ c ∈ L, c ∈ 𝒞) :
    ((childScan L A).1.map fun e => (indexFor (dependencyTable Φ 𝒞).1 e.1, e.2)).map view =
      (childScan L A).1.map (call Φ) := by
  rw [List.map_map, childScan_val]
  apply List.map_congr_left
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  have hb : A ∪ (L.take (i.val + 1)).toFinset ⊆ 𝒞 :=
    union_subset hA fun d hd => hL d (List.mem_of_mem_take (List.mem_toFinset.mp hd))
  simp only [Function.comp_apply, view, read_eq Φ hb, call]
  rfl

theorem children_views (Φ : CSPFormula V Q C) {𝒞 A : Finset C} (hA : A ⊆ 𝒞)
    (R : List C) {L : List C} (hL : ∀ c ∈ L, c ∈ 𝒞) :
    let G := (dependencyTable Φ 𝒞).1
    (children G (indexFor G A) R L).1.map view =
      (childScan L (deleteScan R A).1).1.map (call Φ) := by
  dsimp only
  rw [children_val (symmetric Φ 𝒞)]
  refine views_eq Φ ?_ hL
  rw [deleteScan_val]
  exact sdiff_subset.trans hA

variable [LinearOrder C]

/-- Build the table once, and provide the starting index for each insertion prefix. -/
@[expose] noncomputable def roots (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    (C → Finset C) × List (ActiveGraph C × C) × ℕ :=
  let G := dependencyTable Φ 𝒞
  let r := prefixes G.1 (𝒞.sort (· ≤ ·)) empty
  (G.1, r.1, G.2 + r.2)

/-- All outer calls, including their adjacency lists, with preprocessing included. -/
theorem roots_spec (Φ : CSPFormula V Q C) {𝒞 : Finset C} {k D : ℕ}
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) :
    let r := roots Φ 𝒞
    r.2.1.map view = (childScan (𝒞.sort (· ≤ ·)) ∅).1.map (call Φ) ∧
    r.2.2 ≤ 𝒞.card + k * 𝒞.card * (D + 2) + (D + 1) * 𝒞.card := by
  simp only [roots]
  constructor
  · rw [← indexFor_empty (dependencyTable Φ 𝒞).1, prefixes_val (symmetric Φ 𝒞)]
    exact views_eq Φ (empty_subset _) fun c hc => (mem_sort _).mp hc
  · refine Nat.add_le_add (dependencyTable_steps Φ hk hD) ?_
    simpa only [length_sort] using prefixes_steps (degree Φ hD) (𝒞.sort (· ≤ ·)) empty

/-- Scan both layers directly from the current buckets and keep the active entries. -/
@[expose] noncomputable def near (H : ActiveGraph C) (T : Finset C) : Finset C × ℕ :=
  collectScan (fun d => d ∈ H.family)
    (T.toList.flatMap fun c => c :: (H.read c ++ (H.read c).flatMap H.read)) ∅

omit [LinearOrder C] in
lemma near_eq (Φ : CSPFormula V Q C) {𝒞 A : Finset C} (hA : A ⊆ 𝒞) (T : Finset C) :
    (indexFor (dependencyTable Φ 𝒞).1 A).near T = neighborhoodScan Φ A T := by
  rw [near, read_eq Φ hA]
  rfl

/-- The recursive calls of the randomized counter and sampler, using the index. -/
@[expose] noncomputable def subproblems (G : C → Finset C) (H : ActiveGraph C)
    (c₀ : C) (T : Finset C) : List (ActiveGraph C × C) × ℕ :=
  let N := H.near T
  let r := children G H N.1.toList ((N.1.erase c₀).sort (· ≤ ·))
  (r.1, N.2 + r.2)

theorem subproblems_spec (Φ : CSPFormula V Q C) {𝒞 A : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hA : A ⊆ 𝒞) (c₀ : C) (T : Finset C) :
    let G := (dependencyTable Φ 𝒞).1
    let r := subproblems G (indexFor G A) c₀ T
    r.1.map view = (buildChildren Φ A c₀ T).1.map (call Φ) ∧
    r.2 ≤ (D + 1) * (buildChildren Φ A c₀ T).2 := by
  simp only [subproblems, near_eq Φ hA, buildChildren]
  constructor
  · apply children_views Φ hA
    intro c hc
    have hm := mem_of_mem_erase ((mem_sort _).mp hc)
    rw [neighborhoodScan_val] at hm
    exact hA (mem_filter.mp hm).1
  · rw [deleteScan_steps, childScan_steps, Nat.add_assoc, Nat.mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos D))
      (children_steps (degree Φ hD) _ _ _)

/-- The deterministic recursion uses the vertices of the recorded trace instead of a
full two-step neighborhood. Build its base and prefixes from that same stack. -/
@[expose] noncomputable def fromTrace (G : C → Finset C) (H : ActiveGraph C)
    (c₀ : C) (R : List C) : List (ActiveGraph C × C) × ℕ :=
  let visited := collectScan (fun d => d ≠ c₀) R ∅
  let r := children G H R (visited.1.sort (· ≤ ·))
  (r.1, visited.2 + r.2)

/-- On the stack used by the deterministic traversal, the stored lists are exactly
the ones needed for each recursive call. The cost here is the prefix part alone. -/
theorem fromTrace_spec (Φ : CSPFormula V Q C) {𝒞 A T : Finset C} {D : ℕ} {c₀ : C}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hA : A ⊆ 𝒞) (hT : T ∈ Φ.twoTrees A c₀) :
    let G := (dependencyTable Φ 𝒞).1
    let R := (routeTrace Φ A c₀ T).1
    let r := fromTrace G (indexFor G A) c₀ R
    let visited := collectScan (fun d => d ≠ c₀) R ∅
    r.1.map view = (detLocalData Φ A c₀ T).children.map (call Φ) ∧
    r.2 ≤ (D + 1) * (visited.2 + R.length + visited.1.card) := by
  have ha : ∀ c ∈ A, Φ.depDeg A c ≤ D :=
    fun c hc => (Φ.depDeg_mono hA c).trans (hD c (hA hc))
  have hr := (routeTrace_bounds Φ ha hT).2.2
  simp only [fromTrace, detLocalData]
  constructor
  · apply children_views Φ hA
    intro c hc
    have hm := (mem_sort _).mp hc
    rw [collectScan_val, empty_union] at hm
    exact hA (hr c (List.mem_toFinset.mp (mem_filter.mp hm).1))
  · rw [Nat.add_assoc, Nat.mul_add]
    refine Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos D)) ?_
    simpa only [length_sort] using children_steps (degree Φ hD) (indexFor
      (dependencyTable Φ 𝒞).1 A) (routeTrace Φ A c₀ T).1
        ((collectScan (fun d => d ≠ c₀) (routeTrace Φ A c₀ T).1 ∅).1.sort (· ≤ ·))

end ActiveGraph

end Papers.arxiv_2608_08616
