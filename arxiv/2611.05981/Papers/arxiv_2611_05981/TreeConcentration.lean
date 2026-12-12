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

public import Papers.arxiv_2611_05981.TreeSensitivity
public import Papers.arxiv_2611_05981.TreeMonotone
public import Papers.arxiv_2611_05981.DrawConcentration
import all Papers.arxiv_2611_05981.HallRepair
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Concentration of the number of tree-structured roots

The local limit in Lemma 2.4 is needed only to bound the mean at the largest
clause count used in Lemma 7.6. We keep that input explicit and obtain the
polynomial error uniformly for all smaller clause counts.
-/

namespace Papers.arxiv_2611_05981

public section

open Filter Finset
open scoped Topology

variable {n k m D : ℕ} {η : ℝ}

/-- Sufficient expected number of good roots at the single largest clause count. -/
@[expose] def TreeMean (hkn : k ≤ n) (D : ℕ) (η : ℝ) : Prop :=
  (1 - η / 2) * n ≤ ∑ d : FormulaDraw n k (2 ^ k * n),
    drawMass hkn d * treeCount (2 * k + 4) D d

private theorem tree_error_eventually (k : ℕ) {L : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-2 * (η / 2 * n) ^ 2 /
      (((2 ^ k * n : ℕ) : ℝ) * L ^ 2)) ≤ 1 / (2 * (n : ℝ) ^ 4) := by
  let a := 2 * (η / 2) ^ 2 / ((2 : ℝ) ^ k * L ^ 2)
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 * Real.exp (-a * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4 : ℕ) : ℝ) a ha).comp
        tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_le_const (show (0 : ℝ) < 1 / 2 by positivity),
    eventually_gt_atTop 0] with n h hn
  have he : -2 * (η / 2 * n) ^ 2 / (((2 ^ k * n : ℕ) : ℝ) * L ^ 2) = -a * n := by
    push_cast
    unfold a
    field_simp
  rw [he, le_div_iff₀ (by positivity)]
  linarith only [h]

open scoped Classical in
/-- Local-tree part of Lemma 7.6 for the indexed random formula, conditional on
the mean from local convergence. All smaller clause counts use the same cutoff. -/
theorem tree_failure_of_mean (hk : 1 ≤ k) (D : ℕ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ hkn : k ≤ n, TreeMean hkn D η →
      ∀ m : ℕ, m ≤ 2 ^ k * n →
        (∑ d : FormulaDraw n k m with ¬LocalTreeStructure (drawFormula d) k D η,
          drawMass hkn d) ≤ 1 / (2 * (n : ℝ) ^ 4) := by
  let L : ℝ := 1 + 4 * k * ballBound k D (2 * k + 4)
  have hL : 0 < L := by unfold L; positivity
  filter_upwards [tree_error_eventually k hL hη] with n hn
  intro hkn hmean m hm
  have hn' := hk.trans hkn
  have ht := draw_lower_tail hkn (Nat.one_le_iff_ne_zero.mpr
    (by positivity : 2 ^ k * n ≠ 0)) hL
    (show 0 < η / 2 * n by positivity) (treeCount (2 * k + 4) D) (fun i d e he ↦
      (treeCount_change _ _ i d e he).trans (le_add_of_nonneg_left zero_le_one))
  refine (tree_failure_mono hkn hm).trans
    (le_trans ?_ (ht.trans hn))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ (drawMass_pos hkn d).le)
  intro d hd
  have h := lt_of_not_ge (show ¬(1 - η) * n ≤ treeCount (2 * k + 4) D d from
    (mem_filter.mp hd).2)
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold TreeMean at hmean
  linarith only [h, hmean]

end

end Papers.arxiv_2611_05981
