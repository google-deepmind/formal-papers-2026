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

public import Papers.arxiv_2611_05981.RepairCycles
public import Papers.arxiv_2611_05981.RepairHighMean
public import Papers.arxiv_2611_05981.RepairAvoidMean
public import Papers.arxiv_2611_05981.RepairMean

/-!
# Reduction of the tree-packing bound to the forward exploration at one root
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open Filter Augmentation ConnectEvents Connectivity ForcingDrift ForwardForcing

private theorem first_cost (hk : Large k) (hn : 0 < n) (hm : (m : ℝ) / n ≤ repairDensity k) :
    (m : ℝ) / 2 ^ k ≤ (n : ℝ) / 128 := by
  have hp := hk.kpos
  have hμ : forcingMean n k m ≤ k / 128 := by
    refine (forcingMean_mem hk hm).2.trans ?_
    nlinarith only [hk.mean_le, hk.hlk, hk.hl]
  unfold forcingMean at hμ
  field_simp at hμ ⊢
  linarith only [hμ]

private theorem cycle_budget (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r : ℝ) ≤ 26 * Real.log k →
      cycleCost k r ≤ (n : ℝ) / 128 := by
  let R := range (⌈26 * Real.log k⌉₊ + 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((∑ r ∈ R, cycleCost k r) * 128)] with n hn
  intro r hr
  refine le_trans (single_le_sum (f := cycleCost k) (s := R)
    (fun _ _ ↦ by unfold cycleCost; positivity) ?_) ((le_div_iff₀ (by norm_num)).mpr hn)
  exact mem_range.mpr (Nat.lt_succ_of_le
    (by exact_mod_cast hr.trans (Nat.le_ceil _)))

/-- High degrees and cycles together cost at most one thirty-second of the roots,
uniformly over the admissible depths and densities. -/
theorem eventual_root_risk :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m r : ℕ),
      (m : ℝ) / n ≤ repairDensity k → (r : ℝ) ≤ 26 * Real.log k → ∀ z : Assignment n,
      poissonMass (clauseWeight hkn) (fun S ↦ ∑ v, rootRisk r z v S) m ≤ (n : ℝ) / 32 := by
  filter_upwards [eventually_large] with k hk
  filter_upwards [cycle_budget k, eventually_gt_atTop 0] with n hc hn
  intro hkn m r hm hr z
  refine (root_risk_le hk.hk hkn m r z).trans ?_
  linarith only [high_mean hk hkn hm z hr, hc r hr, first_cost hk hn hm]

/-- The one-sided finite exploration comparison still needed from Lemma 2.4.
Only the success probability at a fixed root is used. -/
@[expose] def ForwardComparison (hkn : k ≤ n) (m : ℕ) : Prop :=
  ∀ r : ℕ, (r : ℝ) ≤ 26 * Real.log k → ∀ (z : Assignment n) (v : Fin n),
    smallMass (tree k (forcingMean n k m) r) (Real.log k ^ 6) ≤
      risk hkn m (treeExists r z v) + 1 / 32

/-- One finite exploration comparison gives the packing needed for every
avoided set and every subformula of the draw. -/
theorem eventual_packing_of_comparison :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → ForwardComparison hkn m → PackingBound hkn m := by
  filter_upwards [eventually_large, eventual_depth, eventual_root_risk, eventual_packing_of_mean]
    with k hk hd hr hp
  filter_upwards [hr, hp, eventually_gt_atTop 0] with n hr' hp' hn
  intro hkn m hm hf
  obtain ⟨r, hs, hl, hc⟩ := hd n m hm
  refine hp' hkn m r (capacity hk hn hm) hs ?_
  intro z
  refine mean_of_root hkn m r z ?_ (hr' hkn m r hm hl z)
  intro v
  have ht := tree_bound k (forcingMean_mem hk hm).1 r (pow_pos hk.lpos 6)
  linarith only [hc.trans (ht.trans (hf r hl z v))]

/-- Full-density repair estimate from the one-root comparison, uniformly
in the initial assignment, walk length and regularity parameters. -/
theorem eventual_repair_of_comparison :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → ForwardComparison hkn m →
      ∀ (z : Assignment n) (t D : ℕ) (η : ℝ), poissonMass (clauseWeight hkn)
        (repairFailureRate t (repairScale k) (Spread.regularSet n k D (repairScale k) η)
          (rule k) z) m ≤ Real.exp (-(repairScale k ^ 8) * n) := by
  filter_upwards [eventual_packing_of_comparison, eventual_repair_of_packing] with k hs hp
  filter_upwards [hs, hp] with n ht hu
  exact fun hkn m hm hf ↦ hu hkn m hm (ht hkn m hm hf)

end

end

end Papers.arxiv_2611_05981.LocalRepair
