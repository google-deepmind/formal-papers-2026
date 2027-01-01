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

public import Papers.arxiv_2611_05981.LooseAvailable

/-!
# Flip orders and the incidence count on a partially constructed tree
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {w a b : List (Fin n)}

/-- A directed tree edge with child u scheduled before the forced parent p. -/
structure Edge (C : Clause n) (x : Assignment n) (w : List (Fin n)) (p u : Fin n) : Prop where
  parent : p ∈ w
  child : u ∈ w
  ne : u ≠ p
  forces : Forces C x p
  incident : u ∈ C.vars
  order : w.Pairwise fun i j ↦ i = p → j ≠ u

/-- The selected clauses have one edge each, and the list contains exactly one
more variable than the number of selected clauses. -/
structure Script (F : Formula n m) (x : Assignment n) (w : List (Fin n))
    (I : Finset (Fin m)) : Prop where
  nodup : w.Nodup
  size : I.card + 1 = w.toFinset.card
  edge : ∀ i ∈ I, ∃ p u, Edge (F i) x w p u

theorem Script.start (F : Formula n m) (x : Assignment n) (v : Fin n) :
    Script F x [v] ∅ := ⟨by simp, by simp, by simp⟩

theorem Script.tree (T : ForcingTree F univ x) (hw : w.Nodup) (he : w.toFinset = T.vars)
    (hs : w.Pairwise fun u v ↦ T.level v ≤ T.level u) : Script F x w T.clauses := by
  refine ⟨hw, (tree_size T).trans (congrArg card he.symm), fun i hi ↦ ?_⟩
  refine ⟨T.parent i, T.child i, List.mem_toFinset.mp (he.symm ▸ T.parent_mem i hi),
    List.mem_toFinset.mp (he.symm ▸ T.child_mem i hi), different hi, T.forces i hi,
    T.incident i hi, hs.imp ?_⟩
  rintro _ _ hl rfl rfl
  rw [T.level_child i hi] at hl
  omega

theorem Script.forced (s : Script F x w I) : I ⊆ forcing F x w.toFinset := by
  intro i hi
  obtain ⟨p, _, h⟩ := s.edge i hi
  exact mem_forcing.mpr ⟨p, List.mem_toFinset.mpr h.parent, h.forces⟩

theorem Script.tally (s : Script F x w I) : I.card ≤ Excess.tally F I w.toFinset := by
  have he : I.card = ∑ _i ∈ I, 1 := by simp
  rw [he]
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨p, u, h⟩ := s.edge i hi
  have hp : p ∈ (F i).vars := (mem_sat.mp (show p ∈ sat (F i) x from
    h.forces.symm ▸ mem_singleton_self _)).1
  have hd : 1 < ((F i).vars ∩ w.toFinset).card :=
    one_lt_card.mpr ⟨u, mem_inter.mpr ⟨h.incident, List.mem_toFinset.mpr h.child⟩,
      p, mem_inter.mpr ⟨hp, List.mem_toFinset.mpr h.parent⟩, h.ne⟩
  unfold surplus
  omega

theorem Script.span (s : Script F x w I) : w.toFinset.card ≤ Excess.forced F x w.toFinset + 1 := by
  rw [← s.size]
  exact Nat.add_le_add_right (s.tally.trans (tally_mono (Subset.refl _) s.forced)) _

theorem Script.outside (s : Script F x w I) (ha : total F w.toFinset < w.toFinset.card)
    (hc : c ∉ I) : ((F c).vars ∩ w.toFinset).card ≤ 1 := by
  have hh := tally_mono (F := F) (Subset.refl w.toFinset) (subset_univ (insert c I))
  rw [Excess.tally, sum_insert hc] at hh
  have he := s.tally
  have hs := s.size
  unfold total at ha
  unfold Excess.tally surplus at ha he hh
  omega

theorem Script.openAt (s : Script F x w I) (ha : total F w.toFinset < w.toFinset.card)
    (hp : p ∈ w.toFinset) (hc : c ∉ I) (hf : Forces (F c) x p) :
    OpenAt F x w.toFinset c p :=
  ⟨hp, hf, Nat.le_antisymm (s.outside ha hc) (meets hf hp), ha, s.span⟩

end

end

end Papers.arxiv_2611_05981.Looseness
