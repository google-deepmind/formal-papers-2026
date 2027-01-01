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

public import Papers.arxiv_2611_05981.PruneBlocks
public import Papers.arxiv_2611_05981.RevealFreeze

/-!
# Agreement after testing all child clauses of a variable
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- Variables still free in the block of one child clause after testing it. -/
@[expose] def openChildren (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (t r : ℕ) (v : Fin n) (j : Fin m) (x : Assignment n) (R : Finset (Fin n)) :=
  children F I o t r v j \ (R ∪ clauseRule F I o t r v j R (fun i ↦ x i))

theorem openChildren_eq :
    openChildren F I o t r v j x R =
      if 2 ≤ (possible F I o t r v j x R).card then ∅ else children F I o t r v j \ R := by
  rw [openChildren, clause_rule_eq]
  split <;> simp

theorem openChildren_empty (hx : Satisfies F I x) (hc : 3 ≤ (sat (F j) x).card) :
    openChildren F I o t r v j x R = ∅ := by
  rw [openChildren, clauseRule_freezes hx hc]
  exact sdiff_eq_empty_iff_subset.mpr subset_union_right

/-- The parent bit is untouched at this stage. Every child block can be
evaluated on the history that preceded all the child tests. -/
theorem free_tests (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hv : v ∈ layer F I o r) :
    below F I o (t + 1) r v \ run x (tests F I o t r v) R =
      {v} \ R ∪ (branches F I o r v).biUnion (fun j ↦ openChildren F I o t r v j x R) := by
  ext w
  rw [mem_sdiff, mem_below_step, mem_union, mem_sdiff, mem_singleton, mem_biUnion]
  constructor
  · rintro ⟨he | ⟨j, hj, hw⟩, hn⟩
    · subst w
      exact .inl ⟨rfl, mt (tests_root hv).mpr hn⟩
    · have h' : w ∈ children F I o t r v j := mem_biUnion.mpr hw
      exact .inr ⟨j, hj, mem_sdiff.mpr ⟨h', mt (tests_at_clause ha ht hv hj w h').mpr hn⟩⟩
  · rintro (⟨rfl, hn⟩ | ⟨j, hj, hw⟩)
    · exact ⟨.inl rfl, mt (tests_root hv).mp hn⟩
    · obtain ⟨hh, hn⟩ := mem_sdiff.mp hw
      exact ⟨.inr ⟨j, hj, mem_biUnion.mp hh⟩, mt (tests_at_clause ha ht hv hj w hh).mp hn⟩

/-- Matching the free bits at all surviving vertices on the same layer. -/
@[expose] def LayerFree (F : Formula n m) (I : Finset (Fin m)) (G : Formula n l)
    (J : Finset (Fin l)) (o : Fin n) (t r : ℕ) (R P : Finset (Fin n)) :=
  ∀ v ∈ layer G J o r, SameFree F I G J o t r v R P

private theorem diff_children :
    children F I o t r v j \ R =
      ((F j).vars.erase v).biUnion (fun u ↦ below F I o t (r + 1) u \ R) := by
  ext w
  simp only [children, mem_sdiff, mem_biUnion]
  constructor
  · rintro ⟨⟨u, hu, hw⟩, hn⟩
    exact ⟨u, hu, hw, hn⟩
  · rintro ⟨u, hu, hw, hn⟩
    exact ⟨⟨u, hu, hw⟩, hn⟩

namespace Trim

variable (h : Trim F I G J o (L + 1) x)
include h

theorem openChildren_eq_of_match (ht : r + 1 + t ≤ L + 1) (hv : v ∈ layer G J o r)
    (he : e ∈ branches G J o r v) (hfg : F j = G e)
    (hR : (near F I o L)ᶜ ⊆ R) (hf : LayerFree F I G J o t (r + 1) R P) :
    openChildren F I o t r v j x R = openChildren G J o t r v e x P := by
  have heq : possible F I o t r v j x R = possible G J o t r v e x P := by
    rw [possible, possible, hfg]
    apply filter_congr
    intro u hu
    have h' := child_layer hv he hu
    rw [h.prob_eq ht h' hR (hf u h')]
  rw [openChildren_eq, openChildren_eq, heq, diff_children, diff_children, hfg]
  exact if_congr Iff.rfl rfl (biUnion_congr rfl fun u hu ↦ hf u (child_layer hv he hu))

theorem same_tests (ht : r + 1 + t ≤ L + 1) (hv : v ∈ layer G J o r)
    (hR : (near F I o L)ᶜ ⊆ R) (hf : LayerFree F I G J o t (r + 1) R P)
    (hp : v ∈ R ↔ v ∈ P) :
    SameFree F I G J o (t + 1) r v (run x (tests F I o t r v) R)
      (run x (tests G J o t r v) P) := by
  have hv' := h.layer_full (by omega) hv
  have he : ({v} : Finset (Fin n)) \ R = {v} \ P :=
    Pins.diff (fun i hi ↦ (mem_singleton.mp hi).symm ▸ hp)
  rw [SameFree, free_tests h.full ht hv', free_tests h.small ht hv, he]
  apply congrArg (fun z ↦ ({v} : Finset (Fin n)) \ P ∪ z)
  ext w
  rw [mem_biUnion, mem_biUnion]
  constructor
  · rintro ⟨j, hj, hw⟩
    by_cases hc : (sat (F j) x).card ≤ 2
    · obtain ⟨e, he, hfg⟩ := h.branch_small (by omega) hv hj hc
      rw [h.openChildren_eq_of_match ht hv he hfg hR hf] at hw
      exact ⟨e, he, hw⟩
    rw [openChildren_empty h.valid (by omega)] at hw
    exact (notMem_empty w hw).elim
  · rintro ⟨e, he', hw⟩
    obtain ⟨j, hj, hfg⟩ := h.source e (branch_mem he').1
    exact ⟨j, h.branch_full (by omega) hv hv' he' hj hfg,
      (h.openChildren_eq_of_match ht hv he' hfg hR hf).symm ▸ hw⟩

end Trim

end

end

end Papers.arxiv_2611_05981.Reveal
