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


public import Papers.arxiv_2611_05981.RepairBlockedMark
public import Papers.arxiv_2611_05981.RepairTransfer

/-!
# Clauses without a small tree in the endpoint view

A tree rooted outside the forbidden and avoided sets is automatically a
valid repair piece for any incident clause whose true literals are all
avoided. This reduces the count of unavailable clauses to a marked count
on the retagged sample, without needing to order its repeated clauses.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {B D : Finset (Fin n)}

/-- Every allowed root admits a small complete tree disjoint from `B`. -/
@[expose] def AvailableRoots (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (k : ℕ) (B D : Finset (Fin n)) : Prop :=
  ∀ v ∉ B ∪ D, ∃ T : ForcingTree F I x, T.root = v ∧ T.Complete ∧
    (T.vars.card : ℝ) ≤ Real.log k ^ 6 ∧ Disjoint T.vars B

/-- A clause counted by `noTree` can meet only forbidden or avoided roots. -/
theorem noTree_vars (hd : AvailableRoots F I x k B D) {j : Fin m}
    (hj : j ∈ noTree F I x k B) : (F j).vars ⊆ B ∪ D := by
  classical
  obtain ⟨_, hs, ht⟩ := mem_filter.mp hj
  intro v hv
  by_contra h
  obtain ⟨T, rfl, hc, hsmall, hdis⟩ := hd v h
  have hf : x T.root ≠ (F j).sign T.root :=
    fun he ↦ h (mem_union_left _ (hs (mem_sat.mpr ⟨hv, he⟩)))
  have ho : j ∉ T.clauses := by
    intro hj'
    have hp : T.parent j ∈ sat (F j) x := (T.forces j hj').symm ▸ mem_singleton_self _
    exact disjoint_left.mp hdis (T.parent_mem j hj') (hs hp)
  exact ht ⟨⟨T, j, hc, hv, hf, ho⟩, rfl, hsmall, hdis⟩

/-- The unforced variables outside `B` are roots of singleton complete trees. -/
theorem available_unforced (hl : 1 ≤ Real.log k ^ 6)
    (hd : ∀ v, ∀ j ∈ I, Forces (F j) x v → v ∈ D) :
    AvailableRoots F I x k B D := by
  intro v hv
  let T : ForcingTree F I x :=
    { vars := {v}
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
  refine ⟨T, rfl, ?_, ?_, ?_⟩
  · intro u hu j hj hf
    have he : u = v := mem_singleton.mp hu
    exact (hv (mem_union_right _ (he ▸ hd u j hj hf))).elim
  · simpa [T] using hl
  · exact disjoint_singleton_left.mpr (fun h ↦ hv (mem_union_left _ h))

/-- A marked count bounds the unavailable clauses for any set of forbidden roots. -/
theorem view_noTree_of_available (a z y : Assignment n) (S : Multiset (RandomClause n k))
    (B D : Finset (Fin n))
    (hd : AvailableRoots (drawFormula (indexed S)) (kept S z) y k B D) :
    (noTree (drawFormula (indexed S)) (kept S z) y k B).card ≤
      (view a z y S).countP (blockedMark a B D) := by
  classical
  rw [view_count]
  refine card_le_card fun j hj ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [blockedMark, sat_retag, vars_retag]
  refine ⟨?_, noTree_vars hd hj⟩
  split
  · exact (mem_filter.mp hj).2.1
  · exact empty_subset _

/-- Specialization to the unforced roots of the retagged draw. -/
theorem view_noTree (hl : 1 ≤ Real.log k ^ 6) (a z y : Assignment n)
    (S : Multiset (RandomClause n k)) (B : Finset (Fin n)) :
    (noTree (drawFormula (indexed S)) (kept S z) y k B).card ≤
      singletonBlocked a B (view a z y S) := by
  refine view_noTree_of_available a z y S B _ (available_unforced hl ?_)
  intro v j hj hf
  have hc : indexed S j ∈ S := (indexed_mem S _).mpr ⟨j, mem_univ _, rfl⟩
  refine mem_forcedVars.mpr ⟨retag a z y (indexed S j),
    Multiset.mem_map.mpr ⟨_, hc, rfl⟩, ?_⟩
  rw [Forces, sat_retag, ite_eq_left (mem_filter.mp hj).2]
  exact hf

end

end Papers.arxiv_2611_05981.LocalRepair
