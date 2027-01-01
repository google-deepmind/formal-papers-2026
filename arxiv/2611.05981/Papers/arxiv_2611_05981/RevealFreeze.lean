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

public import Papers.arxiv_2611_05981.RevealUpdate

/-!
# Freezing the child subtrees of a clause with three true literals
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m : ℕ} {F : Formula n m} {I : Finset (Fin m)}
  {x y : Assignment n} {R : Finset (Fin n)}
  {k L r t : ℕ} {o v : Fin n} {j : Fin m} {θ : ℝ}

/-- Whatever bits have already been exposed, the actual value of the
variable still has positive probability in the conditional subtree law. -/
theorem marginal_pos (hx : Satisfies F I x) (U R : Finset (Fin n)) (u : Fin n) :
    0 < marginal F I U R (fun i ↦ x i) u (x u) := by
  let E := extensions F I U R (fun i ↦ x i)
  have he : x ∈ E := extensions_self F I hx U R
  have h₁ : E.Nonempty := ⟨x, he⟩
  have h₂ : (E.filter fun y ↦ y u = x u).Nonempty := ⟨x, mem_filter.mpr ⟨he, rfl⟩⟩
  change 0 < if E.Nonempty then ((E.filter fun y ↦ y u = x u).card : ℝ) / E.card else 0
  rw [ite_eq_left h₁]
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr h₂)) (Nat.cast_pos.mpr (card_pos.mpr h₁))

/-- At most one of the true literals belongs to the parent. The remaining
ones certify the trigger for the multi-child rule. -/
theorem clauseRule_freezes (hx : Satisfies F I x) (hc : 3 ≤ (sat (F j) x).card)
    (o : Fin n) (t r : ℕ) (v : Fin n) (R : Finset (Fin n)) :
    clauseRule F I o t r v j R (fun i ↦ x i) =
      ((F j).vars.erase v).biUnion (below F I o t (r + 1)) := by
  unfold clauseRule
  refine ite_eq_left (le_trans (b := ((sat (F j) x).erase v).card) ?_ (card_le_card ?_))
  · exact le_trans (by omega) pred_card_le_card_erase
  · intro u hu
    obtain ⟨hne, ht⟩ := mem_erase.mp hu
    obtain ⟨hu', hs⟩ := mem_sat.mp ht
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hu'⟩, ?_⟩
    rw [← hs]
    exact marginal_pos hx _ _ u

private theorem run_contains {fs : List (Rule n)} {f : Rule n} {U : Finset (Fin n)}
    (hf : f ∈ fs) (h : ∀ R, U ⊆ f R (fun i ↦ x i)) :
    U ⊆ run x fs R := by
  induction fs generalizing R with
  | nil => simp at hf
  | cons g gs ih =>
    rw [run]
    rcases List.mem_cons.mp hf with rfl | h'
    · exact (h R).trans (subset_union_right.trans (subset_run _ _ _))
    · exact ih h'

private theorem rule_mem (k : ℕ) (hr : r ≤ L) (hv : v ∈ layer F I o r)
    (hj : j ∈ branches F I o r v) :
    clauseRule F I o (L - r) r v j ∈ rules F I o k L := by
  refine List.mem_flatMap.mpr ⟨r, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), ?_⟩
  refine List.mem_flatMap.mpr ⟨v, mem_toList.mpr hv, ?_⟩
  rw [show L + 1 - r = L - r + 1 by omega, vertexRules]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨j, mem_toList.mpr hj, rfl⟩)

/-- First step of Theorem 4.8(ii). On a positive transition every child
subtree of such a clause retains the input assignment, including child
subtrees whose depth-one coins initially allowed resampling. -/
theorem update_frozen (hr : r ≤ L) (hv : v ∈ layer F I o r)
    (hj : j ∈ branches F I o r v) (hc : 3 ≤ (sat (F j) x).card)
    (hxy : 0 < update F I o k L θ x y) (u : Fin n) (hu : u ∈ (F j).vars.erase v)
    (i : Fin n) (hi : i ∈ below F I o (L - r) (r + 1) u) : x i = y i := by
  have hx := (update_support hxy).1
  by_contra h
  apply hxy.ne'
  refine sum_eq_zero fun b _ ↦ ?_
  have hno : y ∉ cell F I (initial F I o L b) (rules F I o k L) x := by
    intro hy
    apply h
    apply (mem_cell.mp hy).2 i
    have hsub := run_contains (x := x) (R := initial F I o L b)
      (rule_mem k hr hv hj) (fun R ↦ (clauseRule_freezes hx hc o (L - r) r v R).symm.subset)
    exact hsub (mem_biUnion.mpr ⟨u, hu, hi⟩)
  simp [heat, hno]

/-- A clause with three true literals already has a pinned true child
before the final uniform draw. -/
theorem pinned_child (hx : Satisfies F I x) (hr : r ≤ L) (hv : v ∈ layer F I o r)
    (hj : j ∈ branches F I o r v) (hc : 3 ≤ (sat (F j) x).card)
    (k : ℕ) (R : Finset (Fin n)) :
    ∃ i ∈ run x (rules F I o k L) R, i ∈ sat (F j) x := by
  have hcard : 2 ≤ ((sat (F j) x).erase v).card :=
    le_trans (by omega) pred_card_le_card_erase
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((sat (F j) x).erase v).card by omega)
  obtain ⟨hne, ht⟩ := mem_erase.mp hi
  refine ⟨i, ?_, ht⟩
  have hsub := run_contains (x := x) (R := R) (rule_mem k hr hv hj)
    (fun R ↦ (clauseRule_freezes hx hc o (L - r) r v R).symm.subset)
  apply hsub
  refine mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hne, (mem_sat.mp ht).1⟩, ?_⟩
  cases L - r <;> simp [below]

/-- With the original reveal decisions fixed, dropping any collection of
clauses already satisfied by revealed bits preserves the final distribution.
The same conclusion holds after changing the rules if their final revealed
sets agree at the input. -/
theorem heat_delete {J : Finset (Fin m)} {fs gs : List (Rule n)} {P : Finset (Fin n)}
    (hx : Satisfies F I x) (hJ : J ⊆ I) (he : run x fs R = run x gs P)
    (hp : ∀ j ∈ I, j ∉ J → ∃ i ∈ run x fs R, i ∈ sat (F j) x) :
    heat F I R fs x y = heat F J P gs x y := by
  have hc : cell F I R fs x = cell F J P gs x := by
    ext z
    rw [mem_cell, mem_cell, ← he]
    refine ⟨fun h ↦ ⟨fun j hj ↦ h.1 j (hJ hj), h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
    intro j hj
    by_cases ha : j ∈ J
    · exact h.1 j ha
    obtain ⟨i, hi, hs⟩ := hp j hj ha
    obtain ⟨hv, ht⟩ := mem_sat.mp hs
    exact ⟨i, mem_sat.mpr ⟨hv, (h.2 i hi).symm.trans ht⟩⟩
  have hy : Satisfies F J x := fun j hj ↦ hx j (hJ hj)
  simp only [heat, hc, hx, hy]

end

end

end Papers.arxiv_2611_05981.Reveal
