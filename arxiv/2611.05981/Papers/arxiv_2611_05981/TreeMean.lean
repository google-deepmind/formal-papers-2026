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

public import Papers.arxiv_2611_05981.TreeDegreeMoment
public import Papers.arxiv_2611_05981.TreeDense
public import Papers.arxiv_2611_05981.TreeCycle
public import Papers.arxiv_2611_05981.TreeConcentration
import Mathlib.Tactic.Linarith

/-!
# Expected number of locally tree-structured roots

A finite counting argument supplies the expectation required in Lemma 7.6.
Roots that see large degrees are controlled by the degree generating function.
If all degrees in a ball are bounded and the ball is cyclic, the variables of
the ball form a bounded set containing enough clauses to fall under the dense
set estimate. This second contribution is bounded independently of `n`.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Filter

variable {n k m D : ℕ} {η : ℝ}

/-- The deterministic alternatives for a bad root in the proof of Lemma 7.6. -/
theorem treeCount_cover (d : FormulaDraw n k m) (r D : ℕ) :
    (n : ℝ) ≤ treeCount r D d + (highRoots (drawFormula d) r D).card +
      (denseRoots (drawFormula d) k (ballBound k D r)).card := by
  classical
  let F := drawFormula d
  let G := univ.filter (LocallyTreeStructured F univ r D)
  let H := highRoots F r D
  let B := denseRoots F k (ballBound k D r)
  have hw (j : Fin m) : (F j).vars.card = k := (mem_powersetCard.mp (d j).1.property).2
  have hsub : univ ⊆ G ∪ H ∪ B := by
    intro v _
    by_cases hh : v ∈ H
    · exact mem_union_left _ (mem_union_right _ hh)
    have hd : ∀ u ∈ (factorBall F univ r v).1, (incidentClauses F univ u).card ≤ D :=
      fun u hu ↦ le_of_not_gt fun h ↦ hh (mem_filter.mpr ⟨mem_univ _, u, hu, h⟩)
    by_cases hc : (restrictedFactorGraph F (factorBall F univ r v).2
        (factorBall F univ r v).1).leviGraph.IsAcyclic
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hc, hd⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (factorBall F univ r v).1,
        root_mem_ball _ _ _, small_ball_of_not_high (fun j ↦ (hw j).le) hh,
        cyclic_ball_dense hw v hc⟩)
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_fin] at hcard
  change (n : ℝ) ≤ (G.card : ℝ) + H.card + B.card
  exact_mod_cast hcard

/-- For every positive tolerance one may choose a fixed degree cutoff and
then take the number of variables sufficiently large. -/
theorem eventual_treeMean (hk : 2 ≤ k) (hη : 0 < η) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ hkn : k ≤ n, TreeMean hkn D η := by
  let r := 2 * k + 4
  have hk' : 1 ≤ k := by omega
  filter_upwards [highCost_small hk' r (by positivity : 0 < η / 4)] with D hcost
  obtain ⟨C, hC⟩ := denseRoots_mean hk (ballBound k D r)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C / (η / 4)))] with n hn
  intro hkn
  have hC' : C ≤ n * (η / 4) := (div_le_iff₀ (by positivity : 0 < η / 4)).mp hn
  have hH := (highRoots_mean hk' hkn r D).trans (mul_le_mul_of_nonneg_left hcost
    (Nat.cast_nonneg n))
  have hs := sum_le_sum (s := univ) fun (d : FormulaDraw n k (2 ^ k * n)) _ ↦
    mul_le_mul_of_nonneg_left (treeCount_cover d r D) (drawMass_pos hkn d).le
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_drawMass, one_mul] at hs
  change (1 - η / 2) * n ≤
    ∑ d : FormulaDraw n k (2 ^ k * n), drawMass hkn d * treeCount r D d
  linarith only [hs, hC n hkn, hC', hH]

open scoped Classical in
/-- Local tree structure at all clause counts required in Lemma 7.6. -/
theorem eventual_tree_failure (hk : 2 ≤ k) (hη : 0 < η) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ hkn : k ≤ n,
      ∀ m : ℕ, m ≤ 2 ^ k * n →
      (∑ d : FormulaDraw n k m with ¬LocalTreeStructure (drawFormula d) k D η,
        drawMass hkn d) ≤ 1 / (2 * (n : ℝ) ^ 4) := by
  filter_upwards [eventual_treeMean hk hη] with D hd
  filter_upwards [hd, tree_failure_of_mean (k := k) (by omega) D hη] with n hn ht
  exact fun hkn ↦ ht hkn (hn hkn)

end

end Papers.arxiv_2611_05981
