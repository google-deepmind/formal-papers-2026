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

public import Papers.arxiv_2611_05981.ExceptionReduction
public import Papers.arxiv_2611_05981.TreeMonotone
public import Papers.arxiv_2611_05981.TreeScopeLaw

/-!
# Good-state tests for the retained formula of Lemma 7.9

The good states depend only on the retained multiset, while the local tree
condition is imposed on the original multiset. Reindexing either multiset
preserves all clause multiplicities.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m : ℕ}

/-- The clauses satisfied by the starting assignment, with multiplicities. -/
@[expose] def alive (S : Multiset (RandomClause n k)) (z : Assignment n) :
    Multiset (RandomClause n k) := S.filter fun c ↦ (sat (drawClause c) z).Nonempty

/-- The failure rate for a single time in the good-state estimate. -/
@[expose] noncomputable def missRate (D : ℕ) (η : ℝ)
    (G : Multiset (RandomClause n k) → Finset (Assignment n)) (z : Assignment n)
    (t : ℕ) (S : Multiset (RandomClause n k)) : ℝ :=
  scheduleRate (fun us : Schedule n t ↦ LocalTreeStructure (drawFormula (indexed S)) k D η ∧
    endpoint z us S ∉ G (alive S z))

theorem tree_bag_iff (d : FormulaDraw n k m) (D : ℕ) (η : ℝ) :
    LocalTreeStructure (drawFormula (indexed (bag d))) k D η ↔
      LocalTreeStructure (drawFormula d) k D η := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := embedding_of_bag_le (bag_indexed (bag d)).ge
    exact h.subformula e (fun i ↦ congrArg (fun c ↦ (drawClause c).vars) (he i))
  · intro h
    obtain ⟨e, he⟩ := embedding_of_bag_le (bag_indexed (bag d)).le
    exact h.subformula e (fun i ↦ congrArg (fun c ↦ (drawClause c).vars) (he i))

end

end Papers.arxiv_2611_05981.Escape
