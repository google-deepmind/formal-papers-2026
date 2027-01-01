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

public import Papers.arxiv_2611_05981.ObstructionWitness

/-!
# Extracting witnesses by adding shallowest vertices first
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

variable {F : Formula n m} {r : ℕ}

theorem boundary (T : ForcingTree F univ x) (hr : T.root ∈ U)
    (hs : U.card < T.vars.card) :
    ∃ j ∈ T.clauses, T.parent j ∈ U ∧ T.child j ∉ U := by
  have hn : (T.vars \ U).Nonempty := sdiff_nonempty.mpr (fun h ↦ hs.not_ge (card_le_card h))
  obtain ⟨u, hu, hmin⟩ := (T.vars \ U).exists_min_image T.level hn
  obtain ⟨hu, hout⟩ := mem_sdiff.mp hu
  obtain ⟨j, ⟨hj, he⟩, _⟩ := T.incoming u hu (fun h ↦ hout (h.symm ▸ hr))
  subst u
  refine ⟨j, hj, ?_, hout⟩
  by_contra hp
  have hl := hmin _ (mem_sdiff.mpr ⟨T.parent_mem j hj, hp⟩)
  rw [T.level_child j hj] at hl
  omega

theorem tree_prefix (T : ForcingTree F univ x) (hr : r < T.vars.card) :
    ∃ (U : Finset (Fin n)) (I : Finset (Fin m)), T.root ∈ U ∧ U ⊆ T.vars ∧ U.card = r + 1 ∧
      I ⊆ T.clauses ∧ I.card = r ∧ ∀ i ∈ I, T.parent i ∈ U ∧ T.child i ∈ U := by
  induction r with
  | zero =>
    exact ⟨{T.root}, ∅, mem_singleton_self _, singleton_subset_iff.mpr T.root_mem,
      card_singleton _, empty_subset _, card_empty, fun _ hi ↦ (notMem_empty _ hi).elim⟩
  | succ r ih =>
    obtain ⟨U, I, hroot, hs, hu, hi, hic, he⟩ := ih (by omega)
    obtain ⟨j, hj, hp, hc⟩ := boundary T hroot (by omega)
    have hn : j ∉ I := fun h ↦ hc (he j h).2
    refine ⟨insert (T.child j) U, insert j I, mem_insert_of_mem hroot,
      insert_subset (T.child_mem j hj) hs, ?_, insert_subset hj hi, ?_, ?_⟩
    · rw [card_insert_of_notMem hc, hu]
    · rw [card_insert_of_notMem hn, hic]
    · intro i h
      rcases mem_insert.mp h with rfl | h
      · exact ⟨mem_insert_of_mem hp, mem_insert_self _ _⟩
      · exact ⟨mem_insert_of_mem (he i h).1, mem_insert_of_mem (he i h).2⟩

theorem extract (ha : PoissonSupport.Avoids k (drawFormula d) x)
    (hb : bad k t v (drawFormula d) x) :
    ∃ r ∈ range (t + 1), ∃ W ∈ powersetCard r (univ.erase v),
      ∃ I ∈ powersetCard r univ, ∃ J ∈ powersetCard (t - r) univ,
        Witness (insert v W) I J d x := by
  classical
  obtain ⟨T, rfl, ho, hf⟩ := hb
  let r := min t (T.vars.card - 1)
  have hp := card_pos.mpr (show T.vars.Nonempty from ⟨_, T.root_mem⟩)
  obtain ⟨U, I, hr, hs, hu, hi, hic, he⟩ := tree_prefix T (r := r) (by unfold r; omega)
  have hJ : t - r ≤ (forcing (drawFormula d) x U \ I).card := by
    by_cases ht : t ≤ T.vars.card - 1
    · rw [show r = t from min_eq_left ht, Nat.sub_self]
      exact Nat.zero_le _
    · have hU : U = T.vars := eq_of_subset_of_card_le hs (by unfold r at hu; omega)
      rw [hU]
      exact le_trans (Nat.sub_le_sub_right hf r) (by rw [← hic]; exact le_card_sdiff _ _)
  obtain ⟨J, hj, hjc⟩ := exists_subset_card_eq hJ
  refine ⟨r, mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)), U.erase T.root,
    mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _), by
      rw [card_erase_of_mem hr, hu, Nat.add_sub_cancel]⟩, I,
    mem_powersetCard.mpr ⟨subset_univ _, hic⟩, J, mem_powersetCard.mpr ⟨subset_univ _, hjc⟩, ?_⟩
  rw [insert_erase hr]
  refine ⟨ha, disjoint_sdiff.mono_right hj, ?_, ?_⟩
  · intro i h
    exact (mem_filter.mp (mem_sdiff.mp (hj h)).1).2
  · intro i h
    have hn : T.child i ≠ T.parent i := by
      intro h'
      have hl := T.level_child i (hi h)
      rw [h'] at hl
      omega
    exact ⟨ho i (hi h), T.parent i, (he i h).1, T.child i, (he i h).2, T.forces i (hi h),
      hn, T.incident i (hi h)⟩

end

end

end Papers.arxiv_2611_05981.Obstruction
