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

public import Papers.arxiv_2611_05981.RepairAvoidMean

/-!
# Rooted forcing trees with a prescribed variable budget
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m j r : ℕ} {z : Assignment n} {v : Fin n} {S : Multiset (RandomClause n k)}

/-- A complete forcing tree on a subset of the allowed labels, with bounded
size and height. All clause indices refer to the original multiset. -/
@[expose] def Rooted (r : ℕ) (z : Assignment n) (v : Fin n) (U : Finset (Fin n))
    (s : ℕ) (S : Multiset (RandomClause n k)) : Prop :=
  ∃ T : ForcingTree (drawFormula (indexed S)) univ z,
    T.root = v ∧ T.Complete ∧ T.vars ⊆ U ∧ T.vars.card ≤ s ∧ ∀ u ∈ T.vars, T.level u ≤ r

/-- With no forcing clauses, a single variable is already a complete tree. -/
theorem rooted_zero (r : ℕ) (z : Assignment n) (v : Fin n) (S : Multiset (RandomClause n k))
    (h : S.filter (fun c ↦ Forces (drawClause c) z v) = 0) :
    Rooted r z v {v} 1 S := by
  let T : ForcingTree (drawFormula (indexed S)) univ z := {
    vars := {v}
    clauses := ∅
    root := v
    parent := fun _ ↦ v
    child := fun _ ↦ v
    level := fun _ ↦ 0
    root_mem := mem_singleton_self _
    level_root := rfl
    clauses_sub := empty_subset _
    parent_mem := by simp
    child_mem := by simp
    forces := by simp
    incident := by simp
    level_child := by simp
    incoming := by simp }
  refine ⟨T, rfl, ?_, Subset.rfl, (card_singleton _).le, fun _ _ ↦ Nat.zero_le _⟩
  intro u hu i _ hi
  obtain rfl := mem_singleton.mp (show u ∈ ({v} : Finset _) from hu)
  have hc : indexed S i ∈ S := (indexed_mem _ _).mpr ⟨i, mem_univ _, rfl⟩
  have he : indexed S i ∈ S.filter (fun c ↦ Forces (drawClause c) z u) :=
    Multiset.mem_filter.mpr ⟨hc, hi⟩
  rw [h] at he
  exact (Multiset.notMem_zero _ he).elim

end

end Papers.arxiv_2611_05981.LocalRepair
