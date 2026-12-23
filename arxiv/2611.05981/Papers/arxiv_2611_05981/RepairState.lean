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

public import Papers.arxiv_2611_05981.HallRepair
public import Papers.arxiv_2611_05981.ForcingTree

/-!
# States and invariants of Algorithm 3

A retained forcing tree remembers the clause that led to its addition.
Variables are permanent members of the repair set even when a tree is
later removed. A rank witnesses the order needed for the second phase
of the path argument of Lemma 7.4.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

/-- A tree together with the clause assigned to its root. -/
structure Piece (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) where
  /-- Selected forcing tree. -/
  tree : ForcingTree F I x
  /-- Additional clause satisfied by flipping its root. -/
  job : Fin m
  complete : tree.Complete
  incident : tree.root ∈ (F job).vars
  false_root : x tree.root ≠ (F job).sign tree.root
  outside : job ∉ tree.clauses

/-- Clauses handled by this tree, including the associated clause. -/
@[expose] def Piece.jobs (p : Piece F I x) := insert p.job p.tree.clauses

/-- The root handles the associated clause. Each child handles its incoming clause. -/
@[expose] def Piece.rep (p : Piece F I x) (j : Fin m) : Fin n :=
  if j = p.job then p.tree.root else p.tree.child j

/-- The size restriction on the chosen tree. -/
@[expose] def Piece.Small (p : Piece F I x) (k : ℕ) : Prop :=
  (p.tree.vars.card : ℝ) ≤ Real.log k ^ 6

/-- The live data at an iteration of the repair loop. -/
structure State (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) where
  /-- Variables reached so far, including the initial set. -/
  U : Finset (Fin n)
  /-- Currently disjoint trees with their associated clauses. -/
  forest : Finset (Piece F I x)
  /-- Occurrences selected for pair matching. -/
  J : Finset (Fin m)
  /-- The current matching of both copies of each selected occurrence. -/
  M : PairMatching F J

/-- Variables in the retained trees. -/
@[expose] def State.trees (s : State F I x) := s.forest.biUnion fun p ↦ p.tree.vars

/-- Clauses currently assigned to tree repair. -/
@[expose] def State.assigned (s : State F I x) := s.forest.biUnion Piece.jobs

/-- Clauses eligible to be processed at the next step. -/
@[expose] def State.pending (s : State F I x) (j : Fin m) : Prop :=
  sat (F j) x ⊆ s.U ∧ j ∉ s.assigned ∧ j ∉ s.J

/-- Root and child priorities on the retained trees. -/
@[expose] def Ordered (s : State F I x) : Prop :=
  ∃ r : Fin n → ℕ, ∀ p ∈ s.forest, ∀ j ∈ p.jobs, ∀ v ∈ sat (F j) x,
    v ∈ s.trees → r (p.rep j) < r v

/-- Loop invariants used for correctness, disjointness and size accounting. -/
structure Valid (s : State F I x) (W : Finset (Fin n)) (k : ℕ) : Prop where
  start : W ⊆ s.U
  trees : s.trees ⊆ s.U
  matched : s.M.variables ⊆ s.U
  avoid : Disjoint s.trees W
  separate : Disjoint s.trees s.M.variables
  clauses : Disjoint s.assigned s.J
  disjoint_vars : ∀ p ∈ s.forest, ∀ q ∈ s.forest, p ≠ q → Disjoint p.tree.vars q.tree.vars
  disjoint_jobs : ∀ p ∈ s.forest, ∀ q ∈ s.forest, p ≠ q → Disjoint p.jobs q.jobs
  covered : ∀ j ∈ s.assigned ∪ s.J, sat (F j) x ⊆ s.U
  small : ∀ p ∈ s.forest, p.Small k
  order : Ordered s

variable (p : Piece F I x) {j l : Fin m}

theorem Piece.rep_child (h : j ∈ p.tree.clauses) : p.rep j = p.tree.child j :=
  ite_eq_right (show j ≠ p.job from fun he ↦ p.outside (he ▸ h))

theorem Piece.child_ne (h : j ∈ p.tree.clauses) : p.tree.child j ≠ p.tree.root := by
  intro he
  have hl := p.tree.level_child j h
  rw [he, p.tree.level_root] at hl
  omega

theorem Piece.rep_mem (h : j ∈ p.jobs) : p.rep j ∈ p.tree.vars := by
  rcases mem_insert.mp h with rfl | hj
  · simpa [Piece.rep] using p.tree.root_mem
  · rw [p.rep_child hj]
    exact p.tree.child_mem j hj

theorem Piece.rep_incident (h : j ∈ p.jobs) : p.rep j ∈ (F j).vars := by
  rcases mem_insert.mp h with rfl | hj
  · simpa [Piece.rep] using p.incident
  · rw [p.rep_child hj]
    exact p.tree.incident j hj

theorem Piece.rep_false (h : j ∈ p.jobs) : x (p.rep j) ≠ (F j).sign (p.rep j) := by
  rcases mem_insert.mp h with rfl | hj
  · simpa [Piece.rep] using p.false_root
  · rw [p.rep_child hj]
    intro he
    have ha := mem_sat.mpr ⟨p.tree.incident j hj, he⟩
    rw [show sat (F j) x = {p.tree.parent j} from p.tree.forces j hj, mem_singleton] at ha
    have hl := p.tree.level_child j hj
    rw [ha] at hl
    omega

theorem Piece.rep_unique (hj : j ∈ p.jobs) (hl : l ∈ p.jobs) (he : p.rep j = p.rep l) :
    j = l := by
  rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hl with rfl | hl
  · rfl
  · rw [p.rep_child hl, Piece.rep, ite_eq_left rfl] at he
    exact (p.child_ne hl he.symm).elim
  · rw [p.rep_child hj, Piece.rep, ite_eq_left rfl] at he
    exact (p.child_ne hj he).elim
  · rw [p.rep_child hj, p.rep_child hl] at he
    exact (p.tree.incoming _ (p.tree.child_mem l hl) (p.child_ne hl)).unique ⟨hj, he⟩ ⟨hl, rfl⟩

/-- Each variable belongs to exactly one assigned clause as its representative. -/
theorem Piece.card_jobs : p.jobs.card = p.tree.vars.card := by
  refine card_bij (fun i _ ↦ p.rep i) (fun _ hi ↦ p.rep_mem hi)
    (fun _ hi _ hj he ↦ p.rep_unique hi hj he) ?_
  intro v hv
  by_cases he : v = p.tree.root
  · exact ⟨p.job, mem_insert_self _ _, by simp [Piece.rep, he]⟩
  obtain ⟨i, ⟨hi, hchild⟩, _⟩ := p.tree.incoming v hv he
  exact ⟨i, mem_insert_of_mem hi, (p.rep_child hi).trans hchild⟩

end

end

end Papers.arxiv_2611_05981.LocalRepair
