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

public import Papers.arxiv_2611_05981.TimeClause
public import Papers.arxiv_2611_05981.RepairGrow

/-!
# Storage, size and comparison of forcing-tree candidates
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open LocalRepair

section

variable {n m : ℕ}

/-- The root, support sets, parent, child and level arrays, in tie-breaking order. -/
instance : Store (TreeCode n m) :=
  ⟨fun t ↦ code (t.root, t.vars, t.clauses, t.parent, t.child, t.level)⟩

theorem code_tree (t : TreeCode n m) : code t = code t.key := by
  change code (t.root, t.vars, t.clauses, t.parent, t.child, t.level) =
    code (t.root, t.vars.sort, t.clauses.sort, List.ofFn t.parent, List.ofFn t.child,
      List.ofFn t.level)
  simp only [code_pair, code_sort, code_array]

instance : Time.Ordered (TreeCode n m) where
  strict := by
    intro a b h
    rw [code_tree, code_tree]
    exact Time.Ordered.strict (show a.key < b.key from h)

end

variable {Γ : World} {n k m : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, Clause (n i)} {v : ∀ i, Fin (n i)}
variable {t : ∀ i, TreeCode (n i) (m i)}

theorem Small.tree (hn : Small Γ n) (hm : Small Γ m) (t : ∀ i, TreeCode (n i) (m i)) :
    Fits Γ t := by
  have hp : Fits Γ (fun i ↦ (t i).parent) :=
    Fits.array hm fun ρ a ↦ (hn.along ρ).fin _
  have hc : Fits Γ (fun i ↦ (t i).child) :=
    Fits.array hm fun ρ a ↦ (hn.along ρ).fin _
  have hl : Fits Γ (fun i ↦ (t i).level) :=
    Fits.array hn fun ρ a ↦ (hn.along ρ).fin _
  exact (hn.fin (fun i ↦ (t i).root)).pair ((hn.setFin (fun i ↦ (t i).vars)).pair
    ((hm.setFin (fun i ↦ (t i).clauses)).pair (hp.pair (hc.pair hl))))

theorem Fast.tree (hv : Fast Γ (fun i ↦ (t i).root)) (hu : Fast Γ (fun i ↦ (t i).vars))
    (hj : Fast Γ (fun i ↦ (t i).clauses)) (hp : Fast Γ (fun i ↦ (t i).parent))
    (hc : Fast Γ (fun i ↦ (t i).child)) (hl : Fast Γ (fun i ↦ (t i).level)) :
    Fast Γ t :=
  hv.pair (hu.pair (hj.pair (hp.pair (hc.pair hl))))

theorem Fast.root (ht : Fast Γ t) : Fast Γ (fun i ↦ (t i).root) := ht.raw.head

theorem Fast.treeVars (ht : Fast Γ t) : Fast Γ (fun i ↦ (t i).vars) :=
  ht.raw.tail.head

theorem Fast.treeClauses (ht : Fast Γ t) : Fast Γ (fun i ↦ (t i).clauses) :=
  ht.raw.tail.tail.head

theorem Fast.parent (ht : Fast Γ t) : Fast Γ (fun i ↦ (t i).parent) :=
  ht.raw.tail.tail.tail.head

theorem Fast.child (ht : Fast Γ t) : Fast Γ (fun i ↦ (t i).child) :=
  ht.raw.tail.tail.tail.tail.head

theorem Fast.level (ht : Fast Γ t) : Fast Γ (fun i ↦ (t i).level) :=
  ht.raw.tail.tail.tail.tail.tail

end

end

end Papers.arxiv_2611_05981.Time
