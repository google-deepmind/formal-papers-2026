module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.RepairMove

/-!
# Finite search for complete forcing trees in Algorithm 3

Every level from zero up to a vertex's depth occurs inside its tree, so
the levels on the support can be encoded by variable indices. A finite
table of parent and child choices suffices for the remaining data. The
search orders the root first, then increasing lists of variables and
clause occurrences, then the tables read in increasing index order.
This reference enumeration establishes the choice and failure tests.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

private theorem levels_present (T : ForcingTree F I x) (v : Fin n) (hv : v ∈ T.vars)
    (d : ℕ) (hd : d ≤ T.level v) : d ∈ T.vars.image T.level := by
  by_cases he : d = T.level v
  · exact mem_image.mpr ⟨v, hv, he.symm⟩
  have hn : v ≠ T.root := by
    rintro rfl
    rw [T.level_root] at hd he
    omega
  obtain ⟨j, ⟨hj, hchild⟩, _⟩ := T.incoming v hv hn
  have h := T.level_child j hj
  rw [hchild] at h
  exact levels_present T (T.parent j) (T.parent_mem j hj) d (by omega)
termination_by T.level v
decreasing_by simp [← hchild, T.level_child j hj]

/-- Every variable in a forcing tree has depth strictly below the number
of variables in the ambient formula. -/
theorem level_lt (T : ForcingTree F I x) (v : Fin n) (hv : v ∈ T.vars) : T.level v < n := by
  have h : range (T.level v + 1) ⊆ T.vars.image T.level :=
    fun d hd ↦ levels_present T v hv d (Nat.le_of_lt_succ (mem_range.mp hd))
  have hh := ((card_le_card h).trans card_image_le).trans (card_le_univ T.vars)
  rw [card_range, Fintype.card_fin] at hh
  exact hh

/-- Finite data for the tree candidates. -/
structure TreeCode (n m : ℕ) where
  /-- Candidate root variable. -/
  root : Fin n
  /-- Variables retained by the candidate. -/
  vars : Finset (Fin n)
  /-- Clause occurrences retained by the candidate. -/
  clauses : Finset (Fin m)
  /-- The variable uniquely satisfying each tree clause. -/
  parent : Fin m → Fin n
  /-- Chosen false variable for each tree clause. -/
  child : Fin m → Fin n
  /-- Variable depth, with zero on variables outside the tree. -/
  level : Fin n → Fin n

namespace TreeCode

instance : Fintype (TreeCode n m) :=
  Fintype.ofEquiv ((Fin n × Finset (Fin n)) × (Finset (Fin m) × (Fin m → Fin n)) ×
    ((Fin m → Fin n) × (Fin n → Fin n)))
    ⟨fun a ↦ ⟨a.1.1, a.1.2, a.2.1.1, a.2.1.2, a.2.2.1, a.2.2.2⟩,
      fun t ↦ ((t.root, t.vars), (t.clauses, t.parent), t.child, t.level),
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The canonical order on finite tree data. -/
@[expose] def key (t : TreeCode n m) :
    Fin n ×ₗ List (Fin n) ×ₗ List (Fin m) ×ₗ
      List (Fin n) ×ₗ List (Fin n) ×ₗ List (Fin n) :=
  toLex (t.root, toLex (t.vars.sort, toLex (t.clauses.sort, toLex (List.ofFn t.parent,
    toLex (List.ofFn t.child, List.ofFn t.level)))))

theorem key_injective : Function.Injective (key (n := n) (m := m)) := by
  rintro ⟨a, s, c, p, q, l⟩ ⟨u, t, d, f, g, h⟩ he
  simp only [key, Equiv.apply_eq_iff_eq, Prod.mk.injEq, List.ofFn_inj] at he
  obtain ⟨rfl, hs, hc, rfl, rfl, rfl⟩ := he
  have : s = t := by simpa using congrArg List.toFinset hs
  have : c = d := by simpa using congrArg List.toFinset hc
  congr

instance : LinearOrder (TreeCode n m) := LinearOrder.lift' key key_injective

variable {s : State F I x} {j : Fin m}

/-- A finite test for a complete tree of at most `b` variables at the
given job. The last conditions normalize the tables off the support. -/
@[expose] def Accept (s : State F I x) (b : ℕ) (j : Fin m) (t : TreeCode n m) : Prop :=
  t.root ∈ t.vars ∧ t.level t.root = ⟨0, t.root.pos⟩ ∧ t.clauses ⊆ I ∧
  (∀ c ∈ t.clauses, t.parent c ∈ t.vars ∧ t.child c ∈ t.vars ∧
    Forces (F c) x (t.parent c) ∧ t.child c ∈ (F c).vars ∧
    (t.level (t.child c)).val = (t.level (t.parent c)).val + 1) ∧
  (∀ v ∈ t.vars, v ≠ t.root → ∃ c ∈ t.clauses, t.child c = v ∧
    ∀ d ∈ t.clauses, t.child d = v → d = c) ∧
  (∀ v ∈ t.vars, ∀ c ∈ I, Forces (F c) x v → c ∈ t.clauses) ∧
  t.root ∈ (F j).vars ∧ x t.root ≠ (F j).sign t.root ∧ j ∉ t.clauses ∧
  t.vars.card ≤ b ∧ Disjoint t.vars s.U ∧
  (∀ c ∉ t.clauses, t.parent c = t.root ∧ t.child c = t.root) ∧
  (∀ v ∉ t.vars, (t.level v).val = 0)

instance (s : State F I x) (b : ℕ) (j : Fin m) (t : TreeCode n m) :
    Decidable (Accept s b j t) := by
  unfold Accept
  repeat' first | refine @instDecidableAnd _ _ inferInstance ?_ | infer_instance

/-- Decode an accepted candidate with the same variable and clause sets. -/
@[expose] def piece (t : TreeCode n m) (h : Accept s b j t) : Piece F I x where
  tree := {
    vars := t.vars
    clauses := t.clauses
    root := t.root
    parent := t.parent
    child := t.child
    level := fun i ↦ (t.level i).val
    root_mem := h.1
    level_root := congrArg Fin.val h.2.1
    clauses_sub := h.2.2.1
    parent_mem := fun c hc ↦ (h.2.2.2.1 c hc).1
    child_mem := fun c hc ↦ (h.2.2.2.1 c hc).2.1
    forces := fun c hc ↦ (h.2.2.2.1 c hc).2.2.1
    incident := fun c hc ↦ (h.2.2.2.1 c hc).2.2.2.1
    level_child := fun c hc ↦ (h.2.2.2.1 c hc).2.2.2.2
    incoming := by
      intro v hv hn
      obtain ⟨c, hc, he, hu⟩ := h.2.2.2.2.1 v hv hn
      exact ⟨c, ⟨hc, he⟩, fun d hd ↦ hu d hd.1 hd.2⟩
  }
  job := j
  complete := h.2.2.2.2.2.1
  incident := h.2.2.2.2.2.2.1
  false_root := h.2.2.2.2.2.2.2.1
  outside := h.2.2.2.2.2.2.2.2.1

/-- Canonical finite encoding of any forcing tree, regardless of the values
of the input tables off the tree. -/
@[expose] def encode (T : ForcingTree F I x) : TreeCode n m where
  root := T.root
  vars := T.vars
  clauses := T.clauses
  parent c := if c ∈ T.clauses then T.parent c else T.root
  child c := if c ∈ T.clauses then T.child c else T.root
  level v := if hv : v ∈ T.vars then ⟨T.level v, level_lt T v hv⟩ else ⟨0, T.root.pos⟩

theorem encode_accept (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6)
    {p : Piece F I x} (hp : Fits s k j p) : Accept s b j (encode p.tree) := by
  obtain ⟨rfl, hs, hd⟩ := hp
  refine ⟨p.tree.root_mem, ?_, p.tree.clauses_sub, ?_, ?_, p.complete, p.incident,
    p.false_root, p.outside, (hb _).mpr hs, hd, ?_, ?_⟩
  · apply Fin.ext
    simp [encode, p.tree.root_mem, p.tree.level_root]
  · intro c hc
    change c ∈ p.tree.clauses at hc
    simp [encode, hc, p.tree.parent_mem c hc, p.tree.child_mem c hc,
      p.tree.forces c hc, p.tree.incident c hc, p.tree.level_child c hc]
  · intro v hv hn
    obtain ⟨c, ⟨hc, he⟩, hu⟩ := p.tree.incoming v hv hn
    refine ⟨c, hc, by simp [encode, hc, he], ?_⟩
    intro d hd he
    change d ∈ p.tree.clauses at hd
    exact hu d ⟨hd, by simpa [encode, hd] using he⟩
  · intro c hc
    change c ∉ p.tree.clauses at hc
    simp [encode, hc]
  · intro v hv
    change v ∉ p.tree.vars at hv
    simp [encode, hv]

theorem piece_fits (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6)
    {t : TreeCode n m} (h : Accept s b j t) : Fits s k j (t.piece h) :=
  ⟨rfl, (hb _).mp h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩

end TreeCode

variable {s : State F I x} {j : Fin m} {p : Piece F I x}

/-- The finite set of valid tree codes for one iteration. -/
@[expose] def candidates (s : State F I x) (b : ℕ) (j : Fin m) : Finset (TreeCode n m) :=
  univ.filter (TreeCode.Accept s b j)

/-- Find the first eligible complete forcing tree in the fixed lexicographic order. -/
@[expose] def findTree (s : State F I x) (b : ℕ) (j : Fin m) : Option (Piece F I x) :=
  if h : (candidates s b j).Nonempty then
    some ((candidates s b j).min' h |>.piece (mem_filter.mp (min'_mem _ h)).2)
  else none

theorem findTree_spec (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6)
    (h : findTree s b j = some p) : Fits s k j p := by
  unfold findTree at h
  split at h
  · obtain rfl := Option.some.inj h
    exact TreeCode.piece_fits hb _
  · contradiction

theorem findTree_exists (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6)
    (h : ∃ p, Fits s k j p) : ∃ p, findTree s b j = some p := by
  obtain ⟨p, hp⟩ := h
  have hx : (candidates s b j).Nonempty :=
    ⟨_, mem_filter.mpr ⟨mem_univ _, TreeCode.encode_accept hb hp⟩⟩
  rw [findTree, dite_eq_left hx]
  exact ⟨_, rfl⟩

end

end Papers.arxiv_2611_05981.LocalRepair
