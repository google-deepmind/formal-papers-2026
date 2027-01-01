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

public import Papers.arxiv_2611_05981.WitnessPressure
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-!
# The attained maximum in Lemma 8.11

The entropy terms extend continuously to the endpoints. This yields a maximizing
fraction of active columns to which the strict pointwise bound applies.
-/

namespace Papers.arxiv_2611_05981.Witness

public section

open Real

theorem entropy_continuous : Continuous entropy := by
  unfold entropy
  simp only [neg_mul]
  exact continuous_mul_log.neg.sub
    (continuous_mul_log.comp (continuous_const.sub continuous_id'))

theorem pressure_continuous :
    ContinuousOn (pressure (13 / 34) (6 / 7)) (Set.Icc 0 1) := by
  intro b hb
  have hb' := hb.1
  have hp : exp (6 / 7 + b) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))).ne'
  have he := entropy_continuous.continuousAt (x := b)
  refine ContinuousAt.continuousWithinAt ?_
  unfold pressure
  fun_prop (disch := exact hp)

/-- Lemma 8.11. The maximum on the closed interval is strictly below the stated bound. -/
theorem pressure_maximum :
    ∃ b ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (pressure (13 / 34) (6 / 7)) (Set.Icc 0 1) b ∧
      pressure (13 / 34) (6 / 7) b < -99 / 2000000 := by
  obtain ⟨b, hb, hm⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) pressure_continuous
  exact ⟨b, hb, hm, pressure_bound hb.1 hb.2⟩

end

end Papers.arxiv_2611_05981.Witness
