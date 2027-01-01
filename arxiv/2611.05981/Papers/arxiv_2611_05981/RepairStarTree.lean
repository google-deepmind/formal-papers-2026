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
public import Papers.arxiv_2611_05981.RepairBlockedMark
import Mathlib.Combinatorics.Hall.Finite

/-!
# Depth-one complete forcing trees

If every clause forcing the root contains enough unforced variables, choose
distinct leaf variables for its forcing clauses. Clause occurrences are indexed
separately, so repeated clauses receive distinct children as well.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m : ℕ}

/-- Choose one distinct available child per occurrence by Hall's theorem. -/
private theorem star_children (v : Fin n) (J : Finset (Fin m)) (V : Fin m → Finset (Fin n))
    (h : ∀ j ∈ J, J.card ≤ (V j).card) :
    ∃ f : Fin m → Fin n, Set.InjOn f ↑J ∧ ∀ j ∈ J, f j ∈ V j := by
  have hall (A : Finset ↥J) : A.card ≤ (A.biUnion fun i ↦ V i.val).card := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    have ha : A.card ≤ J.card := by simpa using card_le_univ A
    exact (ha.trans (h _ i.property)).trans
      (card_le_card fun u hu ↦ mem_biUnion.mpr ⟨i, hi, hu⟩)
  obtain ⟨g, hi, hg⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥J ↦ V i.val)).mp hall
  refine ⟨fun j ↦ if hj : j ∈ J then g ⟨j, hj⟩ else v, ?_, ?_⟩
  · intro i hia j hja he
    have hi' : i ∈ J := hia
    have hj' : j ∈ J := hja
    simp only [hi', hj', ↓reduceDIte] at he
    exact congrArg Subtype.val (hi he)
  · intro j hj
    simp only [hj, ↓reduceDIte]
    exact hg ⟨j, hj⟩

/-- A root with few forcing occurrences and many unforced neighbors in
each occurrence has a complete tree of depth at most one. -/
theorem treeExists_star (z : Assignment n) (v : Fin n) (S : Multiset (RandomClause n k))
    (hcount : S.countP (fun c ↦ Forces (drawClause c) z v) < ⌊Real.log k ^ 6⌋₊)
    (hfree : ∀ c ∈ S, Forces (drawClause c) z v →
      ⌊Real.log k ^ 6⌋₊ ≤ ((drawClause c).vars \ forcedVars z S).card) :
    treeExists 1 z v S := by
  let F := drawFormula (indexed S)
  let J := univ.filter fun j ↦ Forces (F j) z v
  let V := fun j ↦ (F j).vars \ forcedVars z S
  have hmem (j) : indexed S j ∈ S := (indexed_mem _ _).mpr ⟨j, mem_univ _, rfl⟩
  have hcard : J.card < ⌊Real.log k ^ 6⌋₊ := by
    have h := countP_bag (fun c ↦ Forces (drawClause c) z v) (indexed S)
    rw [bag_indexed] at h
    exact h.symm.trans_lt hcount
  have hforce (j) (hj : j ∈ J) : Forces (F j) z v := (mem_filter.mp hj).2
  obtain ⟨f, hi, hf⟩ := star_children v J V (fun j hj ↦
    hcard.le.trans (hfree _ (hmem j) (hforce j hj)))
  have hleaf (j) (hj : j ∈ J) : f j ∉ forcedVars z S := (mem_sdiff.mp (hf j hj)).2
  have hne (j) (hj : j ∈ J) : f j ≠ v := by
    intro he
    apply hleaf j hj
    rw [he]
    exact mem_forcedVars.mpr ⟨_, hmem j, hforce j hj⟩
  let T : ForcingTree F univ z := {
    vars := insert v (J.image f)
    clauses := J
    root := v
    parent := fun _ ↦ v
    child := f
    level := fun u ↦ if u = v then 0 else 1
    root_mem := mem_insert_self _ _
    level_root := ite_eq_left rfl
    clauses_sub := subset_univ _
    parent_mem := fun _ _ ↦ mem_insert_self _ _
    child_mem := fun j hj ↦ mem_insert_of_mem (mem_image_of_mem f hj)
    forces := hforce
    incident := fun j hj ↦ (mem_sdiff.mp (hf j hj)).1
    level_child := fun j hj ↦ by simp [hne j hj]
    incoming := by
      intro u hu hne'
      obtain ⟨j, hj, he⟩ := mem_image.mp ((mem_insert.mp hu).resolve_left hne')
      exact ⟨j, ⟨hj, he⟩, fun _ h ↦ hi h.1 hj (h.2.trans he.symm)⟩ }
  have hc : T.Complete := by
    intro u hu j _ hj
    rcases mem_insert.mp hu with rfl | h
    · exact mem_filter.mpr ⟨mem_univ _, hj⟩
    obtain ⟨i, hi', rfl⟩ := mem_image.mp h
    exact ((hleaf i hi') (mem_forcedVars.mpr ⟨_, hmem j, hj⟩)).elim
  have hs : T.vars.card ≤ ⌊Real.log k ^ 6⌋₊ :=
    (card_insert_le v (J.image f)).trans ((Nat.succ_le_succ card_image_le).trans hcard)
  exact treeExists_of_levels T hc ((Nat.cast_le.mpr hs).trans (Nat.floor_le (by positivity)))
    (fun u _ ↦ by simp [T]; split <;> simp)

end

end Papers.arxiv_2611_05981.LocalRepair
