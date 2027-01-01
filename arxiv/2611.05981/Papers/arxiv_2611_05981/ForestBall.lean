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

public import Papers.arxiv_2611_05981.ForestRoute
public import Papers.arxiv_2611_05981.BallSensitivity

/-!
# Satisfying paths supported inside an acyclic factor ball

Every clause incident to the interior belongs to the ball. This makes
the graph restricted to the interior a subgraph of the acyclic ball,
even when the full formula has cycles outside the ball.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n m : ℕ}

/-- Increasing the radius preserves every variable reached so far. -/
theorem variableBall_mono_depth (N : Fin n → Finset (Fin n)) {r s : ℕ} (hr : r ≤ s)
    (o : Fin n) : variableBall N r o ⊆ variableBall N s o := by
  induction r generalizing s o with
  | zero =>
    rw [variableBall]
    exact singleton_subset_iff.mpr (root_mem_ball _ _ _)
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [variableBall, variableBall]
      apply insert_subset_insert
      intro i hi
      obtain ⟨v, hv, h⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨v, hv, ih (Nat.le_of_succ_le_succ hr) v h⟩

/-- Two solutions that agree off the interior of an acyclic ball can be
joined by a shortest path in the full subformula using only disagreements. -/
theorem forest_ball_route {F : Formula n m} {I : Finset (Fin m)} {o : Fin n} {L : ℕ}
    {x y : Assignment n} (ha : (restrictedFactorGraph F (factorBall F I (L + 1) o).2
      (factorBall F I (L + 1) o).1).leviGraph.IsAcyclic)
    (hx : Satisfies F I x) (hy : Satisfies F I y)
    (hu : ∀ i, x i ≠ y i → i ∈ variableBall (coVariables F I) L o) :
    ∃ w, SatisfyingPath F I x y w ∧ w.length = hammingDist x y ∧ ∀ i ∈ w, x i ≠ y i := by
  let V := variableBall (coVariables F I) L o
  let B := factorBall F I (L + 1) o
  let G := (restrictedFactorGraph F I V).leviGraph
  let H := (restrictedFactorGraph F B.2 B.1).leviGraph
  have keep {i : Fin n} {j : Fin m} (h : G.Adj (.inl i) (.inr j)) :
      H.Adj (.inl i) (.inr j) := by
    obtain ⟨hj, hi, hv⟩ := restrictedFactorGraph_adj.mp h
    exact restrictedFactorGraph_adj.mpr
      ⟨mem_biUnion.mpr ⟨i, hv, mem_filter.mpr ⟨hj, hi⟩⟩, hi,
        variableBall_mono_depth _ (Nat.le_succ _) o hv⟩
  refine forest_route (SimpleGraph.IsAcyclic.anti (show G ≤ H from ?_) ha) hx hy hu
  intro a b h
  cases a <;> cases b
  · simp [G] at h
  · exact keep h
  · exact (keep h.symm).symm
  · simp [G] at h

end

end Papers.arxiv_2611_05981
