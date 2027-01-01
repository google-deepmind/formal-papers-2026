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

public import Papers.arxiv_2611_05981.SpreadStep

/-!
# Dependence of the exploration on revealed scopes

For Lemma 7.7(i), the event of reaching a given set after the prescribed updates
is unaffected by resampling the unrevealed scopes in the complement of that set.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

open Finset

variable {n m : ℕ} {F G : Formula n m} {I B : Finset (Fin n)} {r : ℝ} {us : List (Fin n)}

/-- Scopes of clauses meeting the explored set are fixed. The other scopes
in either formula avoid the set. -/
@[expose] def reveals (F G : Formula n m) (I : Finset (Fin n)) : Prop :=
  ∀ j, (F j).vars = (G j).vars ∨ (Disjoint (F j).vars I ∧ Disjoint (G j).vars I)

theorem reveals.symm (h : reveals F G I) : reveals G F I := by
  intro j
  exact (h j).imp Eq.symm And.symm

theorem reveals.mono (h : reveals F G I) (hb : B ⊆ I) : reveals F G B := by
  intro j
  exact (h j).imp id fun hd ↦ ⟨hd.1.mono_right hb, hd.2.mono_right hb⟩

theorem reveals.eq_of_incident (h : reveals F G I)
    {j : Fin m} (hj : j ∈ AuxiliaryCore.incident F I) : (F j).vars = (G j).vars := by
  obtain ⟨u, hu, hu'⟩ := (mem_filter.mp hj).2
  exact (h j).resolve_right fun hd ↦ disjoint_left.mp hd.1 hu' hu

theorem incident_congr (h : reveals F G I) :
    AuxiliaryCore.incident F I = AuxiliaryCore.incident G I := by
  have hs {F G : Formula n m} (he : reveals F G I) :
      AuxiliaryCore.incident F I ⊆ AuxiliaryCore.incident G I := by
    intro j hj
    exact mem_filter.mpr (by rw [← he.eq_of_incident hj]; exact mem_filter.mp hj)
  exact Subset.antisymm (hs h) (hs h.symm)

theorem near_congr (h : reveals F G I) : near F I = near G I := by
  unfold near
  rw [← incident_congr h]
  exact congrArg (I ∪ ·) (biUnion_congr rfl fun _ hj ↦ h.eq_of_incident hj)

theorem foldl_congr (he : us.foldl (step F r) B = I) (h : reveals F G I) :
    us.foldl (step G r) B = I := by
  induction us generalizing B with
  | nil => exact he
  | cons v us ih =>
    have hb := subset_foldl F r B (v :: us)
    rw [he] at hb
    have hs : step G r B v = step F r B v := by
      unfold step
      rw [near_congr (h.mono hb)]
    rw [List.foldl_cons, hs]
    exact ih he

end

end Papers.arxiv_2611_05981.Spread
