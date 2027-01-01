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

public import Papers.arxiv_2611_05981.PruneLocal

/-!
# Locality of the child tests and the marginal window
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- Child literals with positive conditional probability. -/
@[expose] def possible (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (t r : ℕ) (v : Fin n) (j : Fin m) (x : Assignment n) (R : Finset (Fin n)) :=
  ((F j).vars.erase v).filter fun u ↦
    0 < probAt F I x (below F I o t (r + 1) u) R u ((F j).sign u)

theorem clause_rule_eq :
    clauseRule F I o t r v j R (fun i ↦ x i) =
      if 2 ≤ (possible F I o t r v j x R).card then children F I o t r v j else ∅ := rfl

theorem window_rule_eq :
    windowRule F I o k t r v R (fun i ↦ x i) =
      let p := probAt F I x (below F I o t r v) R v true
      if window k ≤ p ∧ p ≤ 1 - window k then ∅ else below F I o t r v := rfl

theorem acts_clause : Acts x (children F I o t r v j) [clauseRule F I o t r v j] := by
  refine acts_single ?_ ?_
  · intro R
    rw [clause_rule_eq]
    split <;> simp
  · intro R P h
    have he : possible F I o t r v j x R = possible F I o t r v j x P := by
      apply filter_congr
      intro u hu
      have hsub : below F I o t (r + 1) u ⊆ children F I o t r v j :=
        fun _ hi ↦ mem_biUnion.mpr ⟨u, hu, hi⟩
      rw [probAt_congr (h.restrict hsub)]
    rw [clause_rule_eq, clause_rule_eq, he]

theorem acts_window : Acts x (below F I o t r v) [windowRule F I o k t r v] := by
  refine acts_single ?_ ?_
  · intro R
    rw [window_rule_eq]
    dsimp only
    split <;> simp
  · intro R P h
    simp only [window_rule_eq, probAt_congr h]

/-- Process just the child clauses, saving the window test until last. -/
@[expose] def tests (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (t r : ℕ) (v : Fin n) : List (Rule n) :=
  (branches F I o r v).toList.flatMap fun j ↦ [clauseRule F I o t r v j]

private theorem flat_single {α β : Type*} (f : α → β) (xs : List α) :
    (xs.flatMap fun a ↦ [f a]) = xs.map f := by
  induction xs <;> simp_all

theorem vertex_eq :
    vertexRules F I o k (t + 1) r v =
      tests F I o t r v ++ [windowRule F I o k (t + 1) r v] := by
  simp only [vertexRules, tests, flat_single]

theorem acts_vertex : Acts x (below F I o t r v) (vertexRules F I o k t r v) := by
  cases t with
  | zero => exact acts_window
  | succ t =>
    rw [vertex_eq]
    refine Acts.append (acts_flat ?_) acts_window
    intro j hj
    refine acts_clause.enlarge ?_
    intro w hw
    exact mem_below_step.mpr (.inr ⟨j, mem_toList.mp hj, mem_biUnion.mp hw⟩)

theorem tests_root (hv : v ∈ layer F I o r) :
    v ∈ run x (tests F I o t r v) R ↔ v ∈ R := by
  have hs : Acts x ({v}ᶜ : Finset (Fin n)) (tests F I o t r v) := by
    refine acts_flat ?_
    intro j hj
    refine acts_clause.enlarge ?_
    intro w hw
    rw [mem_compl, mem_singleton]
    exact fun he ↦ children_deeper hv (mem_toList.mp hj) hw (he ▸ layer_near hv)
  exact hs.outside (by simp)

/-- Other clauses at v have no effect on the exposed bits of this block. -/
theorem tests_at_clause (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v) :
    Pins (children F I o t r v j) (run x (tests F I o t r v) R)
      (R ∪ clauseRule F I o t r v j R (fun i ↦ x i)) := by
  refine project_flat (S := children F I o t r v)
    (f := fun i ↦ [clauseRule F I o t r v i]) (nodup_toList _) (fun _ _ ↦ acts_clause)
    ?_ (mem_toList.mpr hj)
  exact fun _ ha' he ↦ disjoint_left.mpr fun _ hw hw' ↦
    he (children_unique ha ht hv hj (mem_toList.mp ha') hw hw')

/-- The rules executed at one level, in the enumeration used by the algorithm. -/
@[expose] def levelRules (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (k t r : ℕ) : List (Rule n) :=
  (layer F I o r).toList.flatMap (vertexRules F I o k t r)

theorem level_at_vertex (ha : ForestAt F I o H) (ht : r + t ≤ H)
    (hv : v ∈ layer F I o r) :
    Pins (below F I o t r v) (run x (levelRules F I o k t r) R)
      (run x (vertexRules F I o k t r v) R) := by
  refine project_flat (S := below F I o t r) (nodup_toList _)
    (fun _ _ ↦ acts_vertex) ?_ (mem_toList.mpr hv)
  exact fun _ hu he ↦ disjoint_left.mpr fun _ hw hw' ↦
    he (below_unique ha ht hv (mem_toList.mp hu) hw hw')

end

end

end Papers.arxiv_2611_05981.Reveal
