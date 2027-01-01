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

public import Papers.arxiv_2611_05981.RepairAvoidTail

/-!
# The good-root indicator in Lemma 3.3

Count a root whenever it has a small complete tree inside radius `r` and
the one-true subformula passes the degree and acyclicity tests through
radius `r+1`. Neither event needs to be independent of the other.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m r : ℕ} {z : Assignment n} {v : Fin n}
  {S R : Multiset (RandomClause n k)} {U : Finset (Fin n)}

/-- Deleting clauses preserves the existence of a small complete tree
inside a given set. -/
theorem fitsInside.mono (h : fitsInside z v U S) (hs : R ≤ S) : fitsInside z v U R := by
  obtain ⟨T, hr, hc, hsize, hsub⟩ := h
  obtain ⟨V, hr', hc', hsub'⟩ := subsample_tree hs T hc
  exact ⟨V, hr'.trans hr, hc', (Nat.cast_le.mpr (card_le_card hsub')).trans hsize,
    hsub'.trans hsub⟩

/-- The root admits a small complete tree in the unfiltered draw, inside
the one-true neighborhood of radius `r`. -/
@[expose] noncomputable def treeExists (r : ℕ) (z : Assignment n) (v : Fin n)
    (S : Multiset (RandomClause n k)) : Prop :=
  let d := indexed S
  fitsInside z v (inner d (forcing (drawFormula d) univ z) r v) S

open scoped Classical in
/-- Failure of the local structure test in the one-true subformula. -/
@[expose] noncomputable def rootRisk (r : ℕ) (z : Assignment n) (v : Fin n)
    (S : Multiset (RandomClause n k)) : ℝ :=
  let d := indexed S
  if LocallyTreeStructured (drawFormula d) (forcing (drawFormula d) univ z) (r + 1) (k ^ 4) v
    then 0 else 1

/-- One summand of the total number of successful roots. -/
@[expose] noncomputable def treeRoot (r : ℕ) (z : Assignment n) (v : Fin n)
    (S : Multiset (RandomClause n k)) : ℝ :=
  let d := indexed S
  treeScore d (forcing (drawFormula d) univ z) z r v

theorem rootRisk_mem (r : ℕ) (z : Assignment n) (v : Fin n) (S : Multiset (RandomClause n k)) :
    rootRisk r z v S ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rootRisk
  dsimp only
  split <;> simp

theorem treeRoot_mem (r : ℕ) (z : Assignment n) (v : Fin n) (S : Multiset (RandomClause n k)) :
    treeRoot r z v S ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [treeRoot, treeScore_eq]
  split <;> simp

end

end Papers.arxiv_2611_05981.LocalRepair
