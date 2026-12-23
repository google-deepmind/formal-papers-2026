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

public import Papers.arxiv_2611_05981.ConnectivityCost
public import Papers.arxiv_2611_05981.ConnectivityFraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform guarantees for the counted algorithm with a shrinking relative gap
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset

noncomputable section

open Filter Augmentation ConnectEvents Escape LocalRepair

/-- A relative loss tending to zero, independent of the additive constant. -/
@[expose] def relativeGap (k : ℕ) : ℝ := 12 * Real.log (Real.log k) / Real.log k

theorem relativeGap_zero : Tendsto relativeGap atTop (nhds 0) := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  unfold relativeGap
  simpa only [Function.comp_def, id_eq, mul_zero, mul_div_assoc] using
    hl.const_mul (12 : ℝ)

theorem gap_density_le (γ : ℝ) :
    ∀ᶠ k : ℕ in atTop, (1 - relativeGap k) * connectivityDensity k γ ≤ unforcedDensity k := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 3, ht.eventually_gt_atTop 0,
    hu.eventually_ge_atTop 1, hu.eventually_ge_atTop γ,
    relativeGap_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with k hk hp hl hg he
  change 0 < Real.log k at hp
  change 1 ≤ Real.log (Real.log k) at hl
  change γ ≤ Real.log (Real.log k) at hg
  have hq := div_nonneg zero_le_one (Real.rpow_nonneg (zero_le_one.trans hl) (1 / 16 : ℝ))
  have he' : 0 ≤ relativeGap k := by
    unfold relativeGap
    exact div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hl)) hp.le
  have hid : relativeGap k * Real.log k = 12 * Real.log (Real.log k) :=
    div_mul_cancel₀ _ hp.ne'
  rw [connectivityDensity, ite_eq_left hk, unforcedDensity, ← div_mul_eq_mul_div, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left
    (show _ ≤ Real.log k + 2 * Real.log (Real.log k) by linarith only [hg, hq])
    (sub_nonneg.mpr he)) ?_
  linarith only [hid, mul_nonneg he' (zero_le_one.trans hl)]

/-- The same deterministic function used by the probability model is correct on
every tape. The allowance covers walk scans, path verification and the scan
budgets of all calls to the repair and routing subroutines. -/
@[expose] def RunBounds (k T b C : ℕ) : Prop :=
  ∀ (n m : ℕ) (d a : FormulaDraw n k m) (σ τ : Assignment n) (us : Schedule n (T * n)),
    let q := ConnectCost.run (rule k) b d a σ τ us
    q.path = execute (cutoff k) b d a σ τ us ∧
      q.scans + q.repairs * scanBudget k (cutoff k) n (2 * m) +
        q.routing * ((13 + 2 * k) * n * (n + m)) ≤ C * (n + m + 1) ^ 4 ∧
      ∀ w, q.path = some w →
        SatisfyingPath (drawFormula d) univ σ τ w ∧ w.length ≤ (2 * T + 2 * b) * n

theorem runBounds (k T b : ℕ) (hb : 0 < b) : ∃ C : ℕ, RunBounds k T b C := by
  obtain ⟨C, hc⟩ := counted_execution k (cutoff k) b T
  refine ⟨C, ?_⟩
  intro n m d a σ τ us
  obtain ⟨he, _, hs⟩ := hc n m d a σ τ us
  exact ⟨he, hs, fun _ hw ↦ rule_sound hb (he.symm.trans hw)⟩

open scoped Classical in
/-- Theorem 1.1 with a vanishing relative density loss. The parameters are
chosen once per width. The probability uses the counted algorithm on independent
auxiliary clauses and a shared schedule. Only the specified scans are charged. -/
theorem eventual_algorithm (γ : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ T b C : ℕ, 0 < T ∧ 0 < b ∧ RunBounds k T b C ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ,
        (m : ℝ) / n ≤ (1 - relativeGap k) * connectivityDensity k γ →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (fun σ τ ↦ ∑ a, drawMass hkn a *
            scheduleRate (fun us : Schedule n (T * n) ↦
              (ConnectCost.run (rule k) b d a σ τ us).path.isSome)) (budget n m T b),
          drawMass hkn d := by
  filter_upwards [eventual_unforced_run, gap_density_le γ] with k hr hd
  obtain ⟨T, hT, b, hb, hn⟩ := ((eventually_gt_atTop 0).and hr).exists
  obtain ⟨C, hc⟩ := runBounds k T b hb
  refine ⟨T, b, C, hT, hb, hc, ?_⟩
  filter_upwards [hn] with n ht
  obtain ⟨hkn, hw⟩ := ht
  refine ⟨hkn, ?_⟩
  intro m hm
  simp only [ConnectCost.run_eq]
  exact hw m (hm.trans hd)

end

end

end Papers.arxiv_2611_05981.Connectivity
