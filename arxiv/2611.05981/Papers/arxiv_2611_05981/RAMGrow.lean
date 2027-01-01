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

public import Papers.arxiv_2611_05981.RepairGrow

/-!
# Tree search without deduplication
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

/-- Charge the scans at one node on a word RAM. A code has a list of
its live entries and direct addressing for membership and the three tables.
The obligation and completeness tests scan the formula once per live
variable. The incoming-edge test has three bounded loops on the live
entries. Other operations include copying and comparing whole tables,
scanning the supports in order and sorting one clause. -/
@[expose] def inspect (k : ℕ) (t : TreeCode n m) :=
  64 * (t.vars.card + t.clauses.card + k + 2) ^ 3 * (n + m + 1)

/-- Concatenate child lists, including repeated outputs. The second
component charges both the recursion and copying each list element. -/
@[expose] def join {α β : Type} (l : List α) (f : α → List β × ℕ) : List β × ℕ :=
  let h := l.map f
  (h.flatMap Prod.fst, (h.map fun z ↦ z.2 + 4 * (z.1.length + 1)).sum)

theorem mem_join {α β : Type} (l : List α) (f : α → List β × ℕ) (z : β) :
    z ∈ (join l f).1 ↔ ∃ a ∈ l, z ∈ (f a).1 := by
  simp [join]

/-- Each branching step reads one row of the formula. At a leaf we
reserve the work for acceptance and comparison in the final traversal. -/
@[expose] def expand (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (k : ℕ) :
    ℕ → TreeCode n m → List (TreeCode n m) × ℕ
  | 0, t =>
    (if (TreeCode.todo F I x t).Nonempty then [] else [t], inspect k t)
  | fuel + 1, t =>
    if h : (TreeCode.todo F I x t).Nonempty then
      let a := ofLex ((TreeCode.todo F I x t).min' h)
      let z := join ((F a.2).vars \ t.vars).sort fun u ↦
        expand F I x k fuel (t.attach a.1 a.2 u)
      (z.1, inspect k t + z.2)
    else ([t], inspect k t)

theorem mem_expand (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (k r : ℕ) (t z : TreeCode n m) :
    z ∈ (expand F I x k r t).1 ↔ z ∈ growFrom F I x r t := by
  induction r generalizing t with
  | zero =>
    rw [expand, growFrom]
    split <;> simp
  | succ r ih =>
    rw [expand, growFrom]
    split
    · simp only [mem_join, mem_sort, ih, mem_biUnion]
    · simp

/-- Expand from every possible root and discard rejected codes in one pass. -/
@[expose] def candidates (s : State F I x) (k b : ℕ) (j : Fin m) :
    List (TreeCode n m) × ℕ :=
  let a := join (F j).vars.sort fun v ↦ expand F I x k (b - 1) (TreeCode.seed m v)
  (a.1.filter fun t ↦ decide (t.Accept s b j), 8 * (k + 1) ^ 2 + a.2)

theorem mem_candidates (s : State F I x) (k b : ℕ) (j : Fin m) (t : TreeCode n m) :
    t ∈ (candidates s k b j).1 ↔ t ∈ grown s b j := by
  simp only [candidates, List.mem_filter, mem_join, mem_sort, mem_expand, decide_eq_true_eq,
    grown, mem_filter, mem_biUnion]

theorem selected (s : State F I x) (k b : ℕ) (j : Fin m) (t : TreeCode n m)
    (h : (candidates s k b j).1.min? = some t) : t ∈ grown s b j :=
  (mem_candidates _ k _ _ _).mp (List.min?_eq_some_iff.mp h).1

/-- The reference tie breaker is a single linear scan of the accepted list. -/
@[expose] def select (s : State F I x) (k b : ℕ) (j : Fin m) :
    Option (Piece F I x) × ℕ :=
  let z := candidates s k b j
  (match h : z.1.min? with
    | some t => some (t.piece (mem_filter.mp (selected s k b j t h)).2)
    | none => none, z.2)

theorem select_eq (s : State F I x) (k b : ℕ) (j : Fin m) :
    (select s k b j).1 = growTree s b j := by
  unfold select growTree
  dsimp only
  split
  next t ht =>
    have hm := selected s k b j t ht
    have h : (grown s b j).Nonempty := ⟨t, hm⟩
    have he : t = (grown s b j).min' h :=
      le_antisymm (le_min' _ h _ fun u hu ↦
        (List.min?_eq_some_iff.mp ht).2 u ((mem_candidates _ k _ _ _).mpr hu))
        (min'_le _ _ hm)
    rw [dite_eq_left h]
    subst t
    rfl
  next ht =>
    have hem : ¬(grown s b j).Nonempty := by
      rintro ⟨u, hu⟩
      have h := (mem_candidates _ k _ _ _).mpr hu
      rw [List.min?_eq_none_iff.mp ht] at h
      contradiction
    rw [dite_eq_right hem]

end

end

end Papers.arxiv_2611_05981.RepairRAM
