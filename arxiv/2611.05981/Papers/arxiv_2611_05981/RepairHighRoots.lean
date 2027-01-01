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

public import Papers.arxiv_2611_05981.TreeDegrees
public import Papers.arxiv_2611_05981.RepairForcingBag

/-!
# Roots near large degrees in the one-true formula

Transfer the deterministic counting bound for the full formula to an
arbitrary subformula by giving omitted clauses empty scopes.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset ConnectEvents

variable {n m k r D : ℕ} {F : Formula n m} {I : Finset (Fin m)}

/-- Roots whose subformula ball contains a variable above the degree cutoff. -/
@[expose] def high (F : Formula n m) (I : Finset (Fin m)) (r D : ℕ) : Finset (Fin n) :=
  univ.filter fun v ↦ ∃ u ∈ (factorBall F I r v).1, D < (incidentClauses F I u).card

/-- The cost of roots close to a variable of excessive one-true degree. -/
@[expose] noncomputable def highTotal (r : ℕ) (z : Assignment n)
    (S : Multiset (RandomClause n k)) : ℝ :=
  ((high (drawFormula (indexed S)) (forcing (drawFormula (indexed S)) univ z)
    (r + 1) (k ^ 4)).card : ℝ)

private theorem clear_omitted (hw : ∀ j, (F j).vars.card ≤ k) (I : Finset (Fin m)) (r D : ℕ) :
    ∃ G : Formula n m, (∀ j, (G j).vars.card ≤ k) ∧
      incidentClauses G univ = incidentClauses F I ∧ coVariables G univ = coVariables F I ∧
      highRoots G r D = high F I r D := by
  let G : Formula n m := fun j ↦ if j ∈ I then F j else ⟨∅, fun _ ↦ false⟩
  have hc : incidentClauses G univ = incidentClauses F I := by
    funext v
    ext j
    by_cases h : j ∈ I <;> simp [G, incidentClauses, h]
  have hv : coVariables G univ = coVariables F I := by
    funext v
    rw [coVariables, coVariables, hc]
    apply biUnion_congr rfl
    intro j hj
    rw [show G j = F j from ite_eq_left (mem_filter.mp hj).1]
  refine ⟨G, ?_, hc, hv, ?_⟩
  · intro j
    by_cases h : j ∈ I
    · simpa only [G, ite_eq_left h] using hw j
    · simp [G, h]
  · ext v
    rw [highRoots, high, mem_filter, mem_filter]
    simp only [factorBall, hc, hv]

/-- Subformula version of the path bound charged to the first large degree. -/
theorem high_card (hw : ∀ j, (F j).vars.card ≤ k) (I : Finset (Fin m)) (r D : ℕ) :
    (high F I r D).card ≤ ∑ u : Fin n, if D < (incidentClauses F I u).card then
      (1 + k * (incidentClauses F I u).card) * ballBound k D r else 0 := by
  obtain ⟨G, hg, hc, _, he⟩ := clear_omitted hw I r D
  rw [← he, ← hc]
  exact highRoots_card hg r D

/-- In the absence of large degrees the subformula ball has bounded volume. -/
theorem small_ball_of_not_high (hw : ∀ j, (F j).vars.card ≤ k) {v : Fin n}
    (hv : v ∉ high F I r D) : (factorBall F I r v).1.card ≤ ballBound k D r := by
  obtain ⟨G, hg, _, hc, he⟩ := clear_omitted hw I r D
  rw [← he] at hv
  simpa only [factorBall, hc] using Papers.arxiv_2611_05981.small_ball_of_not_high hg hv

end

end Papers.arxiv_2611_05981.LocalRepair
