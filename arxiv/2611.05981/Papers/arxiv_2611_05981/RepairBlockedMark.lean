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

public import Papers.arxiv_2611_05981.RepairForcingBag

/-!
# Clause marks for Lemma 7.11(i)

For each fixed set of variables, count clauses with all true literals inside
that set and every remaining variable in a prescribed set of forbidden roots.
An occurrence of this kind cannot force any variable outside the fixed set.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation

variable {n k : ℕ}

/-- Clause mark with forbidden roots `D` and avoided set `B`. -/
@[expose] def blockedMark (z : Assignment n) (B D : Finset (Fin n))
    (c : RandomClause n k) : Prop :=
  sat (drawClause c) z ⊆ B ∧ (drawClause c).vars ⊆ B ∪ D

instance (z : Assignment n) (B D : Finset (Fin n)) (c : RandomClause n k) :
    Decidable (blockedMark z B D c) :=
  inferInstanceAs (Decidable (sat (drawClause c) z ⊆ B ∧ (drawClause c).vars ⊆ B ∪ D))

open scoped Classical in
/-- Variables forced by at least one occurrence of the raw draw. -/
@[expose] noncomputable def forcedVars (z : Assignment n) (S : Multiset (RandomClause n k)) :=
  univ.filter fun i ↦ ∃ c ∈ S, Forces (drawClause c) z i

@[simp] theorem mem_forcedVars {z : Assignment n} {S : Multiset (RandomClause n k)} {i : Fin n} :
    i ∈ forcedVars z S ↔ ∃ c ∈ S, Forces (drawClause c) z i := by
  classical
  simp [forcedVars]

/-- Number of marks when the only trees sought are singletons. -/
@[expose] noncomputable def singletonBlocked (z : Assignment n) (B : Finset (Fin n))
    (S : Multiset (RandomClause n k)) := S.countP (blockedMark z B (forcedVars z S))

end

end Papers.arxiv_2611_05981.LocalRepair
