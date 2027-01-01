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

public import Papers.arxiv_2611_05981.RepairSearch

/-!
# Bounded search for small complete forcing trees

Start at each root of the selected clause. At every partial tree choose
just the first unexplained forcing occurrence, with ties settled by the
variable index and then the occurrence index. Only a fresh variable of
that clause can be its child. Each branch consumes one unit of the
remaining size budget.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

namespace TreeCode

/-- The singleton candidate, with the tables normalized off its support. -/
@[expose] def seed (m : ℕ) (v : Fin n) : TreeCode n m :=
  ⟨v, {v}, ∅, fun _ ↦ v, fun _ ↦ v, fun _ ↦ ⟨0, v.pos⟩⟩

/-- Obligations, ordered lexicographically by parent and then by occurrence. -/
@[expose] def todo (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (t : TreeCode n m) : Finset (Fin n ×ₗ Fin m) :=
  ((t.vars ×ˢ (I \ t.clauses)).filter fun a ↦ Forces (F a.2) x a.1).image toLex

/-- Extend the candidate by one edge. Overflow at depth `n` would fail
the final level check. It cannot occur along a branch of a valid tree. -/
@[expose] def attach (t : TreeCode n m) (p : Fin n) (c : Fin m) (u : Fin n) :
    TreeCode n m where
  root := t.root
  vars := insert u t.vars
  clauses := insert c t.clauses
  parent j := if j = c then p else t.parent j
  child j := if j = c then u else t.child j
  level v := if v = u then
      if h : (t.level p).val + 1 < n then ⟨(t.level p).val + 1, h⟩ else ⟨0, t.root.pos⟩
    else t.level v

end TreeCode

/-- Explore only distinct child choices for the current obligation. -/
@[expose] def growFrom (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :
    ℕ → TreeCode n m → Finset (TreeCode n m)
  | 0, t => if (TreeCode.todo F I x t).Nonempty then ∅ else {t}
  | fuel + 1, t =>
    if h : (TreeCode.todo F I x t).Nonempty then
      let a := ofLex ((TreeCode.todo F I x t).min' h)
      ((F a.2).vars \ t.vars).biUnion fun u ↦ growFrom F I x fuel (t.attach a.1 a.2 u)
    else {t}

/-- Accepted candidates using at most `b - 1` edges after choosing a root. -/
@[expose] def grown (s : State F I x) (b : ℕ) (j : Fin m) : Finset (TreeCode n m) :=
  ((F j).vars.biUnion fun v ↦ growFrom F I x (b - 1) (TreeCode.seed m v)).filter
    (TreeCode.Accept s b j)

/-- Select the least accepted code in the order used by the reference search. -/
@[expose] def growTree (s : State F I x) (b : ℕ) (j : Fin m) : Option (Piece F I x) :=
  if h : (grown s b j).Nonempty then
    some ((grown s b j).min' h |>.piece (mem_filter.mp (min'_mem _ h)).2)
  else none

end

end Papers.arxiv_2611_05981.LocalRepair
