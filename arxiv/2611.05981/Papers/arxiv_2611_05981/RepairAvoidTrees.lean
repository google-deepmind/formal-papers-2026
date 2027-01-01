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

public import Papers.arxiv_2611_05981.RepairAvoidScore
import Mathlib.Tactic.Positivity

/-!
# From local successes to a packing of complete forcing trees

Only one-true clauses can create obligations. Consequently any complete
tree inside the inner ball of the forcing subformula is still complete in
the full sample. The congestion bound then follows from Lemma 2.7.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m r : ℕ} {F : Formula n m} {z : Assignment n}
  {S : Multiset (RandomClause n k)} {U : Finset (Fin n)} {v : Fin n}

private theorem extend_forcing (T : ForcingTree F (forcing F univ z) z) (h : T.Complete) :
    ∃ T' : ForcingTree F univ z, T'.root = T.root ∧ T'.Complete ∧ T'.vars = T.vars := by
  let T' : ForcingTree F univ z :=
    { vars := T.vars
      clauses := T.clauses
      root := T.root
      parent := T.parent
      child := T.child
      level := T.level
      root_mem := T.root_mem
      level_root := T.level_root
      clauses_sub := subset_univ _
      parent_mem := T.parent_mem
      child_mem := T.child_mem
      forces := T.forces
      incident := T.incident
      level_child := T.level_child
      incoming := T.incoming }
  refine ⟨T', rfl, ?_, rfl⟩
  intro u hu j hj hf
  exact h u hu j (mem_filter.mpr ⟨hj, by rw [show sat (F j) z = {u} from hf, card_singleton]⟩) hf

/-- The fit test can omit every clause except the incident one-true ones. -/
theorem fitsInside.extend
    (h : fitsInside z v U (S.filter fun c ↦ touches U c ∧ (sat (drawClause c) z).card = 1)) :
    fitsInside z v U S := by
  let P := fun c : RandomClause n k ↦ touches U c ∧ (sat (drawClause c) z).card = 1
  have ha : AvailableRoots (drawFormula (indexed (S.filter P))) univ z k Uᶜ ({v}ᶜ) := by
    intro w hw
    have he : w = v := by simpa using (show w ∉ ({v}ᶜ : Finset (Fin n)) from
      fun h' ↦ hw (mem_union_right _ h'))
    subst w
    obtain ⟨T, hr, hc, hs, hsub⟩ := h
    exact ⟨T, hr, hc, hs, disjoint_left.mpr fun i hi hi' ↦ (mem_compl.mp hi') (hsub hi)⟩
  obtain ⟨e, he, hp, hcov⟩ := filtered_embedding S (indexed S) (bag_indexed S) P
  have ht : AvailableRoots (drawFormula (indexed S))
      (forcing (drawFormula (indexed S)) univ z) z k Uᶜ ({v}ᶜ) := by
    refine ha.transfer e (fun i ↦ mem_filter.mpr ⟨mem_univ _, (hp i).2⟩)
      (fun i ↦ congrArg (fun c ↦ (drawClause c).vars) (he i))
      (fun i ↦ congrArg (fun c ↦ sat (drawClause c) z) (he i)) ?_
    intro j hj hn
    refine hcov j ⟨?_, (mem_filter.mp hj).2⟩
    obtain ⟨u, hu, hnu⟩ := not_subset.mp hn
    exact ⟨u, by simpa using hnu, (mem_sat.mp hu).1⟩
  obtain ⟨T, hr, _, _, hsub⟩ := h
  have hv : v ∈ U := hr ▸ hsub T.root_mem
  obtain ⟨V, hv', hc, hs, hd⟩ := ht v (by simp [hv])
  obtain ⟨W, hr', hw, heq⟩ := extend_forcing V hc
  refine ⟨W, hr'.trans hv', hw, heq ▸ hs, ?_⟩
  rw [heq]
  exact fun i hi ↦ by simpa using disjoint_left.mp hd hi

private theorem treeScore_pos (h : 0 < treeScore (indexed S)
    (forcing (drawFormula (indexed S)) univ z) z r v) :
    fitsInside z v (truncatedBall (drawFormula (indexed S))
      (forcing (drawFormula (indexed S)) univ z) (r + 1) (k ^ 4) v).1 S := by
  rw [treeScore_eq] at h
  split at h
  · next ht =>
    obtain ⟨hl, hf⟩ := ht
    rw [sampleAt_forcing, show sampleAt (indexed S) univ = S from bag_indexed _,
      Multiset.filter_filter] at hf
    obtain ⟨T, hr, hc, hs, hsub⟩ := hf.extend
    refine ⟨T, hr, hc, hs, hsub.trans ?_⟩
    rw [truncatedBall, ite_eq_left hl]
    intro u hu
    obtain ⟨p, hp⟩ := (mem_factorBall_variables (r := r)
      (F := drawFormula (indexed S)) (I := forcing (drawFormula (indexed S)) univ z)
      (v := v) (u := u)).mp hu
    exact mem_factorBall_variables.mpr ⟨p, by omega⟩
  · exact (lt_irrefl _ h).elim

/-- The overlap bound for all radii with `3 * (r + 3) ≤ ceil((log k)^6)`. -/
theorem packing_ball (hk : 2 ≤ k) (hr : 3 * (r + 3) ≤ ⌈Real.log k ^ 6⌉₊) :
    ballBound k (k ^ 4) (r + 1) ≤ k ^ (2 * ⌈Real.log k ^ 6⌉₊) := by
  have ht : r + 3 ≤ k ^ (r + 3) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hk _)
  unfold ballBound
  rw [← pow_succ']
  calc
    _ ≤ ∑ _i ∈ range (r + 3), (k ^ 5) ^ (r + 3) :=
      sum_le_sum fun i hi ↦ Nat.pow_le_pow_right (by positivity) (mem_range.mp hi).le
    _ = (r + 3) * (k ^ 5) ^ (r + 3) := by simp
    _ ≤ k ^ (r + 3) * (k ^ 5) ^ (r + 3) := Nat.mul_le_mul_right _ ht
    _ = k ^ ((r + 3) + 5 * (r + 3)) := by rw [pow_add k (r + 3), pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- A score of at least three quarters of the total gives the pre-avoidance
packing in the finite formula. -/
theorem TreePacking.of_score (hk : 2 ≤ k) (hr : 3 * (r + 3) ≤ ⌈Real.log k ^ 6⌉₊)
    (h : 3 * (n : ℝ) / 4 ≤ treeTotal r z S) : TreePacking z S := by
  let d := indexed S
  let I := forcing (drawFormula d) univ z
  let A := fun v ↦ (truncatedBall (drawFormula d) I (r + 1) (k ^ 4) v).1
  let U := univ.filter fun v ↦ 0 < treeScore d I z r v
  refine ⟨U, A, h.trans ?_, fun v hv ↦ treeScore_pos (mem_filter.mp hv).2, ?_⟩
  · unfold U
    rw [← sum_boole]
    refine sum_le_sum fun i _ ↦ ?_
    change treeScore d I z r i ≤ if 0 < treeScore d I z r i then 1 else 0
    unfold treeScore readTree
    split <;> norm_num
  · intro i
    have hw (j) : (drawFormula d j).vars.card ≤ k := (mem_powersetCard.mp (d j).1.property).2.le
    refine le_trans (card_le_card ?_) ((coveringRoots_card hw I (r + 1) (k ^ 4) i).trans
      (packing_ball hk hr))
    exact fun v hv ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩

end

end Papers.arxiv_2611_05981.LocalRepair
