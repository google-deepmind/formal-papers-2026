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

public import Papers.arxiv_2611_05981.RevealBall
public import Papers.arxiv_2611_05981.RevealKernel

/-!
# Comparison of the marked score with the local-update flow
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset Augmentation ConnectEvents Escape Spread

variable {n k L D m : ℕ} {θ : ℝ} {hkn : k ≤ n}

/-- Run the update on the active ball with cutoff k^4. A rejected ball
contributes zero, as in Lemma 4.11. -/
@[expose] def score (L : ℕ) (θ : ℝ) : Scores n k := fun S z i ↦
  ((readBall (L + 1) S z i).map (fun A ↦ flow L θ A z i)).getD 0

theorem score_marked (hp : θ ∈ Set.Icc (0 : ℝ) 1) :
    MarkedScore (L + 1) (score (n := n) (k := k) L θ) :=
  readBall_marked (flow L θ) (flow_unit hp)

/-- The part of the clause-pruning assertion in Theorem 4.8(ii) used in
the comparison. Both laws include the unchanged exterior coordinates. -/
@[expose] def Pruning (n k L : ℕ) (θ : ℝ) : Prop :=
  ∀ (S : Multiset (RandomClause n k)) (z : Assignment n) (i : Fin n),
    Satisfies (drawFormula (indexed S)) univ z →
    (restrictedFactorGraph (drawFormula (indexed S))
      (factorBall (drawFormula (indexed S)) univ (L + 1) i).2
      (factorBall (drawFormula (indexed S)) univ (L + 1) i).1).leviGraph.IsAcyclic →
    ∀ A, readBall (L + 1) S z i = some A → ∀ y, move L θ A i z y = move L θ S i z y

/-- The score agrees with the full flow when the active tree test
succeeds. This implication only uses equality of the transition laws. -/
theorem score_eq (hp : Pruning n k L θ)
    {S A : Multiset (RandomClause n k)} {z : Assignment n} {i : Fin n}
    (ht : LocallyTreeStructured (drawFormula (indexed S)) univ (L + 1) D i)
    (hz : Satisfies (drawFormula (indexed S)) univ z)
    (he : readBall (L + 1) S z i = some A) :
    score L θ S z i = flow L θ S z i := by
  simp only [score, he, Option.map_some, Option.getD_some, flow, hp S z i hz ht.1 A he]

/-- Lemma 4.11(i) for retained clauses, conditional on clause pruning. -/
theorem dominates_of_pruning (hp : θ ∈ Set.Icc (0 : ℝ) 1) (hL : L + 1 ≤ 2 * k + 4)
    (hc : Pruning n k L θ) (D : ℕ) : Dominates D (kernel D L θ) (score (n := n) (k := k) L θ) := by
  classical
  intro S z i ht
  have h := (alive_tree S z _ _ _).mpr ht
  simp only [kernel, ite_eq_left h]
  change score L θ (alive S z) z i ≤ flow L θ (alive S z) z i
  cases he : readBall (L + 1) (alive S z) z i with
  | none => simpa only [score, he, Option.map_none, Option.getD_none] using
      (flow_unit (L := L) hp (alive S z) z i).1
  | some A =>
    have hz := (alive_sat S z z).mpr (fun _ hj ↦ (mem_filter.mp hj).2)
    exact (score_eq hc (tree_antitone hL h) hz he).le

/-- Lower-tail estimate for the actual score of Algorithm 1 in the
retained Poisson draw. This needs the mean estimate but no pruning. -/
theorem eventual_score_concentration :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ n : ℕ in Filter.atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      m ≤ 2 ^ k * n → ∀ L : ℕ, L + 1 ≤ ⌈Real.log k ^ 6⌉₊ →
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ (z : Assignment n) (b : ℝ),
        b + 1 / (k : ℝ) * n ≤ poissonMass (clauseWeight hkn) (total (score L θ) z) m →
          poissonMass (clauseWeight hkn)
            (fun S ↦ if total (score L θ) z S < b then 1 else 0) m ≤
              Real.exp (-10 * Connectivity.repairScale k ^ 8 * n) := by
  filter_upwards [eventual_score_tail_at] with k ht
  filter_upwards [ht] with n hn
  exact fun hkn m hm L hL _ hp ↦ hn hkn m hm (L + 1) hL _ (score_marked hp)

/-- Instantiating the escape argument requires two estimates on the
specified update, with no free choice of transition matrix or score. -/
theorem flow_at_of_reveal (hp : θ ∈ Set.Icc (0 : ℝ) 1) (hL : L + 1 ≤ 2 * k + 4)
    (hr : L + 1 ≤ ⌈Real.log k ^ 6⌉₊) (hc : Pruning n k L θ)
    {η : ℝ} (hm : ∀ z, 4 * η * n ≤ poissonMass (clauseWeight hkn) (total (score L θ) z) m)
    (D : ℕ) : FlowAt hkn m D η :=
  ⟨kernel D L θ, L + 1, score L θ, kernel_updates hp hL D, hr, score_marked hp,
    dominates_of_pruning hp hL hc D, hm⟩

end

end

end Papers.arxiv_2611_05981.Reveal
