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

public import Papers.arxiv_2611_05981.GraphReach

/-!
# Exact distance identities after deleting the root and its incident clauses
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n d m N r : ℕ} {v a : Fin (n + 1)} {y : FormulaDraw n (d + 1) m}
  {x : Fin N → Ordered n d} {i j : Fin n}

/-- Reinsert the root with the indicated ordered clauses. -/
@[expose] def rebuild (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) := restore v y (Prod.snd ∘ x)

theorem partner_edge (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) (l : Fin (N * d)) :
    skip v (partners x l) ∈ neighbors (rebuild v y x) v := by
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [partners_at, neighbors_iff, rebuild, restore_eq]
  exact ⟨join v (x j).2.1 (x j).2.2, Multiset.mem_add.mpr (.inr (in_bag.mpr ⟨j, rfl⟩)),
    join_root _ _ _, (join_mem _ _ _ _).mpr (order_mem _ _)⟩

theorem old_edge (v : Fin (n + 1)) (x : Fin N → Ordered n d)
    (h : j ∈ neighbors (bag y) i) :
    skip v j ∈ neighbors (rebuild v y x) (skip v i) := by
  obtain ⟨c, hc, hi, hj⟩ := neighbors_iff.mp h
  rw [neighbors_iff, rebuild, restore_eq]
  exact ⟨lift v c, Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨c, hc, rfl⟩)),
    (lift_mem _ _ _).mpr hi, (lift_mem _ _ _).mpr hj⟩

theorem edge_split (h : skip v i ∈ neighbors (rebuild v y x) a) :
    (∃ j, a = skip v j ∧ i ∈ neighbors (bag y) j) ∨ ∃ l, partners x l = i := by
  rw [neighbors_iff, rebuild, restore_eq] at h
  obtain ⟨c, hc, ha, hi⟩ := h
  rcases Multiset.mem_add.mp hc with h₁|h₂
  · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp h₁
    obtain ⟨j, hj, h⟩ := mem_map.mp (show a ∈ e.1.val.map (skip v) from ha)
    exact .inl ⟨j, h.symm, neighbors_iff.mpr ⟨e, he, hj, (lift_mem _ _ _).mp hi⟩⟩
  obtain ⟨l, rfl⟩ := in_bag.mp h₂
  obtain ⟨k, hk⟩ := (order_range (x l) i).mp ((join_mem _ _ _ _).mp hi)
  exact .inr ⟨finProdFinEquiv (l, k), (partners_at _ _ _).trans hk⟩

theorem Reach.old (v : Fin (n + 1)) (x : Fin N → Ordered n d) (h : Reach (bag y) r i j) :
    Reach (rebuild v y x) r (skip v i) (skip v j) := by
  induction r generalizing i with
  | zero => exact reach_zero.mpr (congrArg (skip v) (reach_zero.mp h))
  | succ r ih =>
    rcases reach_succ.mp h with rfl | ⟨b, hb, hu⟩
    · exact .refl _ _ _
    exact reach_succ.mpr (.inr ⟨_, old_edge v x hb, ih hu⟩)

theorem Reach.split (h : Reach (rebuild v y x) r a (skip v j)) :
    (∃ i, a = skip v i ∧ Reach (bag y) r i j) ∨
      ∃ l, j ∈ hidden (bag y) r (partners x l) := by
  induction r generalizing a with
  | zero => exact .inl ⟨j, (reach_zero.mp h).symm, .refl _ _ _⟩
  | succ r ih =>
    rcases reach_succ.mp h with he | ⟨b, hb, hu⟩
    · exact .inl ⟨j, he.symm, .refl _ _ _⟩
    rcases ih hu with ⟨i, rfl, hi⟩ | ⟨l, hl⟩
    · rcases edge_split hb with ⟨z, hz, he⟩ | ⟨l, rfl⟩
      · exact .inl ⟨z, hz, reach_succ.mpr (.inr ⟨i, he, hi⟩)⟩
      exact .inr ⟨l, hidden_succ.mpr hi⟩
    exact .inr ⟨l, hidden_mono hl (Nat.le_succ r)⟩

theorem reach_root :
    Reach (rebuild v y x) (r + 1) v (skip v j) ↔
      ∃ l, Reach (bag y) r (partners x l) j := by
  constructor
  · intro h
    rcases h.split with ⟨i, hi, _⟩ | ⟨l, hl⟩
    · exact (skip_ne v i hi.symm).elim
    exact ⟨l, hidden_succ.mp hl⟩
  rintro ⟨l, hl⟩
  exact reach_succ.mpr (.inr ⟨_, partner_edge v y x l, hl.old v x⟩)

end

end

end Papers.arxiv_2611_05981.GraphLaw
