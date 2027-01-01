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

public import Papers.arxiv_2611_05981.Localization

/-!
# Disagreement exploration for coupled Glauber walks

The exploration in Lemma 7.7(i) uses only the clause scopes and the schedule of
updated variables. It stops growing as soon as the size reaches the threshold.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

open Finset

variable {n m : ℕ}

/-- The variables in the explored set or in any clause meeting that set. -/
@[expose] def near (F : Formula n m) (I : Finset (Fin n)) : Finset (Fin n) :=
  I ∪ (AuxiliaryCore.incident F I).biUnion (fun j ↦ (F j).vars)

/-- One update of the stopped exploration. -/
@[expose] noncomputable def step (F : Formula n m) (r : ℝ) (I : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  if (I.card : ℝ) < r ∧ v ∈ near F I then insert v I else I

theorem subset_step (F : Formula n m) (r : ℝ) (I : Finset (Fin n)) (v : Fin n) :
    I ⊆ step F r I v := by
  unfold step
  split
  · exact subset_insert _ _
  · exact Subset.rfl

theorem subset_foldl (F : Formula n m) (r : ℝ) (I : Finset (Fin n)) (us : List (Fin n)) :
    I ⊆ us.foldl (step F r) I := by
  induction us generalizing I with
  | nil => exact Subset.rfl
  | cons v us ih => exact (subset_step F r I v).trans (ih _)

end

end Papers.arxiv_2611_05981.Spread
