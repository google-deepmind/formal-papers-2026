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

public import Papers.arxiv_2611_05981.PruneCoins
public import Papers.arxiv_2611_05981.EscapeRoot

/-!
# Deleting clauses with three or more satisfied literals
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

open Escape

variable {B K : Finset (Fin m)}

theorem forest_of_subset (ht : ForestAt F I o H) (hs : K ⊆ I) :
    ForestAt F K o H := by
  have h : LocallyTreeStructured F I H m o :=
    ⟨ht, fun _ _ ↦ (card_le_univ _).trans_eq (Fintype.card_fin m)⟩
  exact (local_tree_of_subset hs h).1

/-- A surviving occurrence needs to be kept only if it belongs to
the component out to radius L+1. -/
theorem trim_mask (ht : ForestAt F I o (L + 1)) (hx : Satisfies F I x)
    (hk : ∀ j, j ∈ K ↔ j ∈ I ∧ (sat (F j) x).card ≤ 2)
    (hbk : B ⊆ K) (hb : (factorBall F K (L + 1) o).2 ⊆ B) :
    Trim F I F B o (L + 1) x := by
  have hbi : B ⊆ I := fun j hj ↦ ((hk j).mp (hbk hj)).1
  refine ⟨ht, forest_of_subset ht hbi, hx, fun j hj ↦ ⟨j, hbi hj, rfl⟩,
    fun j hj ↦ ((hk j).mp (hbk hj)).2, ?_⟩
  intro j hj v hv r hr hvr hs
  have hv' : v ∈ (factorBall F B L o).1 := near_mono (Nat.le_of_lt_succ hr) hvr
  have hnear : v ∈ (factorBall F K L o).1 :=
    mem_factorBall_variables.mpr (factorBall_variable_walk (subset_univ _)
      (factorBall_clauses_subset.trans hbk) hv')
  exact ⟨j, hb (mem_biUnion.mpr ⟨v, hnear, mem_filter.mpr ⟨(hk j).mpr ⟨hj, hs⟩, hv⟩⟩), rfl⟩

/-- Theorem 4.8(ii), with the unchanged exterior included in the output.
The root may be isolated and the tree need not satisfy a degree cutoff. -/
theorem update_prune (ht : ForestAt F I o (L + 1)) (hx : Satisfies F I x)
    (hp : θ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (y : Assignment n) :
    update F I o k L θ x y =
      update F (I.filter fun j ↦ (sat (F j) x).card ≤ 2) o k L θ x y :=
  (trim_mask ht hx (fun _ ↦ mem_filter) Subset.rfl factorBall_clauses_subset).update_eq k hp

/-- The same identity after discarding all clauses outside the active ball. -/
theorem update_prune_ball (ht : ForestAt F I o (L + 1)) (hx : Satisfies F I x)
    (hp : θ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (y : Assignment n) :
    let K := I.filter fun j ↦ (sat (F j) x).card ≤ 2
    update F I o k L θ x y =
      update F (factorBall F K (L + 1) o).2 o k L θ x y :=
  (trim_mask ht hx (fun _ ↦ mem_filter) factorBall_clauses_subset Subset.rfl).update_eq k hp

end

end

end Papers.arxiv_2611_05981.Reveal
