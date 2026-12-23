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

public import Papers.arxiv_2611_05981.RepairGrowPrefix

/-!
# Correctness of the bounded tree search

Follow any accepted code, adding its prescribed child at each unexplained
occurrence. The remaining variable budget suffices because each step adds
exactly one previously absent variable. Hence the search returns precisely
the same candidate set and the same minimum as exhaustive enumeration.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {s : State F I x} {j : Fin m} {p : Piece F I x}

/-- The branch reproducing the target code never runs out of fuel while
an obligation remains. -/
theorem TreeCode.Accept.mem_growFrom {g : TreeCode n m} (h : TreeCode.Accept s b j g)
    (fuel : ℕ) {C : Finset (Fin m)} (hc : C ⊆ g.clauses)
    (hf : g.vars.card ≤ (g.part C).vars.card + fuel) :
    g ∈ growFrom F I x fuel (g.part C) := by
  induction fuel generalizing C with
  | zero =>
    rw [growFrom]
    split
    · next ht =>
      obtain ⟨a, ha⟩ := ht
      obtain ⟨hsub, _, _, hstep⟩ := h.advance hc ha
      have hv := card_le_card (h.prefix_subset hsub)
      omega
    · next ht => exact mem_singleton.mpr (h.close hc ht).symm
  | succ fuel ih =>
    rw [growFrom]
    split
    · next ht =>
      dsimp only
      obtain ⟨hsub, hu, he, hstep⟩ := h.advance hc (min'_mem _ ht)
      refine mem_biUnion.mpr ⟨_, hu, ?_⟩
      rw [he]
      exact ih hsub (by omega)
    · next ht => exact mem_singleton.mpr (h.close hc ht).symm

/-- All accepted codes arise from the bounded exploration. -/
theorem grown_eq (s : State F I x) (b : ℕ) (j : Fin m) : grown s b j = candidates s b j := by
  refine Subset.antisymm (fun t ht ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩) ?_
  intro t ht
  have h : TreeCode.Accept s b j t := (mem_filter.mp ht).2
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨t.root, (t.piece h).incident, ?_⟩, h⟩
  rw [← h.prefix_empty]
  apply h.mem_growFrom _ (empty_subset _)
  rw [h.prefix_empty]
  simp only [TreeCode.seed, card_singleton]
  have hs : t.vars.card ≤ b := h.2.2.2.2.2.2.2.2.2.1
  omega

private theorem piece_eq {u v : TreeCode n m} (he : u = v)
    (hu : TreeCode.Accept s b j u) (hv : TreeCode.Accept s b j v) : u.piece hu = v.piece hv := by
  subst v
  rfl

/-- The bounded implementation agrees with the reference search, including
the tie-breaking on the entire tree code. -/
theorem growTree_eq_findTree (s : State F I x) (b : ℕ) (j : Fin m) :
    growTree s b j = findTree s b j := by
  unfold growTree findTree
  by_cases h : (grown s b j).Nonempty
  · have hc : (candidates s b j).Nonempty := grown_eq s b j ▸ h
    rw [dite_eq_left h, dite_eq_left hc]
    exact congrArg some (piece_eq (by simp [grown_eq]) _ _)
  · have hc : ¬ (candidates s b j).Nonempty := grown_eq s b j ▸ h
    rw [dite_eq_right h, dite_eq_right hc]

theorem growTree_spec (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6)
    (h : growTree s b j = some p) : Fits s k j p :=
  findTree_spec hb ((growTree_eq_findTree _ _ _).symm.trans h)

theorem growTree_exists (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6)
    (h : ∃ p, Fits s k j p) : ∃ p, growTree s b j = some p := by
  rw [growTree_eq_findTree]
  exact findTree_exists hb h

end

end Papers.arxiv_2611_05981.LocalRepair
