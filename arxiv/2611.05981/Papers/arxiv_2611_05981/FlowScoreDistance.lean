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

public import Papers.arxiv_2611_05981.FlowScoreClause

/-!
# The indexed formula has the prescribed rooted levels and no cycle
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset TreeFlow SoftField Reveal

namespace Diagram

variable {d t n m : ℕ} {S : Finset (Shape d)} (D : Diagram S t)
  (u : D.V ≃ Fin n) (e : D.C ≃ Fin m) (x : Assignment n)

/-- Index every variable and clause occurrence of the tree. -/
@[expose] def formula : Formula n m := fun i ↦ D.clause u x (e.symm i)

theorem valid (hs : Admissible S) : Satisfies (D.formula u e x) univ x :=
  fun _ _ ↦ D.sat_clause u x _ hs

theorem clause_at (j : D.C) : D.formula u e x (e j) = D.clause u x j := by
  rw [formula, e.symm_apply_apply]

theorem range_level {j : D.C} {v : D.V} (hv : u v ∈ (D.clause u x j).vars) :
    D.level (D.parent j) ≤ D.level v ∧ D.level v ≤ D.level (D.parent j) + 1 := by
  rcases (D.mem_clause u x j v).mp hv with rfl | ⟨i, rfl⟩
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · rw [D.step j i]
    exact ⟨Nat.le_succ _, le_rfl⟩

theorem near_level (r : ℕ) (v : D.V) :
    u v ∈ near (D.formula u e x) univ (u D.root) r ↔ D.level v ≤ r := by
  induction r generalizing v with
  | zero =>
    rw [near, variableBall, mem_singleton, u.injective.eq_iff]
    refine ⟨fun h ↦ by rw [h, D.zero], fun h ↦ ?_⟩
    by_contra hh
    obtain ⟨j, i, rfl⟩ := D.cover _ hh
    rw [D.step] at h
    omega
  | succ r ih =>
    constructor
    · intro hv
      by_cases he : u v = u D.root
      · rw [u.injective he, D.zero]
        exact Nat.zero_le _
      obtain ⟨w, hw, j, _, hwj, hvj⟩ := near_last hv he
      obtain ⟨w, rfl⟩ := u.surjective w
      have hr := (ih w).mp hw
      exact (D.range_level u x hvj).2.trans
        (Nat.succ_le_succ ((D.range_level u x hwj).1.trans hr))
    · intro hv
      by_cases he : v = D.root
      · exact he.symm ▸ root_mem_ball _ _ _
      obtain ⟨j, i, rfl⟩ := D.cover _ he
      rw [D.step] at hv
      refine near_step ((ih _).mpr (Nat.le_of_succ_le_succ hv)) (mem_univ (e j)) ?_ ?_
      · rw [D.clause_at]
        exact D.parent_mem u x j
      · rw [D.clause_at]
        exact D.child_mem u x j i

theorem full : (factorBall (D.formula u e x) univ t (u D.root)).1 = univ := by
  refine eq_univ_of_forall fun v ↦ ?_
  obtain ⟨v, rfl⟩ := u.surjective v
  exact (D.near_level u e x _ v).mpr (D.depth v)

theorem acyclic : ForestAt (D.formula u e x) univ (u D.root) t := by
  have hw (i) : ((D.formula u e x) i).vars.card = d + 1 := D.card_clause u x _
  by_contra hc
  have hd := cyclic_ball_dense_in (F := D.formula u e x) (r := t) (I := univ) hw (u D.root) hc
  have ht : (retained (D.formula u e x) (factorBall (D.formula u e x) univ t
      (u D.root)).1).card ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hh := hd.trans (Nat.mul_le_mul_left _ ht)
  rw [D.full, card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hh
  have he := D.size
  rw [Fintype.card_congr u, Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin] at he
  omega

end Diagram

end

end

end Papers.arxiv_2611_05981.FlowScore
