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

public import Papers.arxiv_2611_05981.RepairState

/-!
# The two operations of Algorithm 3

The variables of a deleted tree stay in the repair set. The rank used by
the terminal path argument is shifted when a tree is added, so the newest
tree has priority and deeper variables have priority within this tree.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

variable {s : State F I x} {p : Piece F I x} {j : Fin m}

/-- Empty matching and no retained trees at the start of repair. -/
@[expose] def initial (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (W : Finset (Fin n)) : State F I x where
  U := W
  forest := ∅
  J := ∅
  M := ⟨fun _ ↦ ∅, by simp, by simp, by simp⟩

theorem valid_initial : Valid (initial F I x W) W k := by
  constructor <;> simp [initial, State.trees, State.assigned, PairMatching.variables, Ordered]

/-- Permissible choice of a tree at a pending clause. -/
@[expose] def Fits (s : State F I x) (k : ℕ) (j : Fin m) (p : Piece F I x) : Prop :=
  p.job = j ∧ p.Small k ∧ Disjoint p.tree.vars s.U

open scoped Classical in
/-- The tree branch adds every variable of the chosen tree. -/
@[expose] def attach (s : State F I x) (p : Piece F I x) : State F I x :=
  ⟨s.U ∪ p.tree.vars, insert p s.forest, s.J, s.M⟩

/-- The matching branch keeps exactly the trees avoiding the updated matching. -/
@[expose] def rematch (s : State F I x) (j : Fin m) (N : PairMatching F (insert j s.J)) :
    State F I x :=
  ⟨s.U ∪ N.variables, s.forest.filter (fun p ↦ Disjoint p.tree.vars N.variables), insert j s.J, N⟩

theorem attach_trees (s : State F I x) (p : Piece F I x) :
    (attach s p).trees = p.tree.vars ∪ s.trees := by
  classical
  simp [State.trees, attach]

theorem attach_jobs (s : State F I x) (p : Piece F I x) :
    (attach s p).assigned = p.jobs ∪ s.assigned := by
  classical
  simp [State.assigned, attach]

end

end

end Papers.arxiv_2611_05981.LocalRepair
