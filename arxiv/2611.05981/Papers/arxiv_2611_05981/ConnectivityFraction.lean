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

public import Papers.arxiv_2611_05981.ConnectivityUnforced

/-!
# Theorem 1.1 at every fixed fraction below its density endpoint
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset

noncomputable section

open Filter Augmentation ConnectEvents Escape LocalRepair

/-- Any fixed relative loss covers the logarithmic gap in the unforced-root argument.
This comparison works for every fixed value of the additive constant. -/
theorem eventual_fraction_le (γ : ℝ) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    ∀ᶠ k : ℕ in atTop, (1 - ε) * connectivityDensity k γ ≤ unforcedDensity k := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_log_atTop.comp ht
  have hr := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 3, hu.eventually_ge_atTop γ, hu.eventually_ge_atTop 1,
    ht.eventually_gt_atTop 0, ht.eventually (hr.eventually_le_const
      (show (0 : ℝ) < ε / 12 by positivity))] with k hk hg hl hp hd
  change 0 < Real.log k at hp
  change 1 ≤ Real.log (Real.log k) at hl
  change γ ≤ Real.log (Real.log k) at hg
  change Real.log (Real.log k) / Real.log k ≤ ε / 12 at hd
  rw [div_le_iff₀ hp] at hd
  have hn := Real.rpow_nonneg (zero_le_one.trans hl) (1 / 16 : ℝ)
  have hq := div_nonneg zero_le_one hn
  rw [connectivityDensity, ite_eq_left hk, unforcedDensity, ← div_mul_eq_mul_div, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (b := (1 - ε) * (Real.log k + 2 * Real.log (Real.log k)))
  · exact mul_le_mul_of_nonneg_left (by linarith only [hg, hq]) (sub_nonneg.mpr he)
  · linarith only [hd, mul_nonneg hε.le (zero_le_one.trans hl)]

/-- A single constant bounds path length for every clause count and random tape. -/
theorem rule_sound {n k m T b : ℕ} (hb : 0 < b) {d a : FormulaDraw n k m}
    {σ τ : Assignment n} {us : Schedule n (T * n)} {w : List (Fin n)}
    (h : connect (rule k) b d a σ τ us = some w) :
    SatisfyingPath (drawFormula d) univ σ τ w ∧ w.length ≤ (2 * T + 2 * b) * n := by
  obtain ⟨hp, hl⟩ := run_correct h
  refine ⟨hp, hl.trans ?_⟩
  rw [budget]
  split
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact le_rfl

open scoped Classical in
/-- At any fixed fraction below the paper's threshold, choose the two algorithm
parameters before the number of variables. The conclusion holds simultaneously
as a probability bound for each admissible real density, with floor rounding. -/
theorem eventual_fraction_run (γ : ℝ) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∃ T b : ℕ, 0 < T ∧ 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ α : ℝ, 0 ≤ α →
        α ≤ (1 - ε) * connectivityDensity k γ →
        let m := ⌊α * n⌋₊
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (runProbability hkn (rule k) b (T * n) d) (budget n m T b),
          drawMass hkn d := by
  filter_upwards [eventual_unforced_run, eventual_fraction_le γ hε he] with k hr hd
  obtain ⟨T, hT, b, hb, hn⟩ := ((eventually_gt_atTop 0).and hr).exists
  refine ⟨T, b, hT, hb, ?_⟩
  filter_upwards [hn, eventually_gt_atTop 0] with n ht hp
  obtain ⟨hkn, hw⟩ := ht
  refine ⟨hkn, ?_⟩
  intro α hα ha
  apply hw
  exact le_trans ((div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr (Nat.floor_le (by positivity)))
    (ha.trans hd)

end

end

end Papers.arxiv_2611_05981.Connectivity
