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
import Mathlib.Tactic.FunProp
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Uniformity of the strict exponent over all active-column fractions
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open Filter
open scoped Topology

variable {a b u x y z p β : ℝ}

theorem upper_continuous (hb : 0 ≤ b) :
    ContinuousAt (fun v : (ℝ × ℝ × ℝ) × ℝ ↦ upper v.1.1 v.1.2.1 v.1.2.2 v.2)
      ((13 / 34, 6 / 7, 1), b) := by
  have hh : exp (6 / 7 + b) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))).ne'
  unfold upper line price
  fun_prop (disch := first | simpa only [one_mul] using hh | norm_num)

/-- One positive neighborhood suffices for every b, including both endpoints. -/
theorem uniform_margin :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 100 ∧ ∀ β a ν b : ℝ,
      |β - 13 / 34| ≤ δ → |a - 6 / 7| ≤ δ → |ν - 1| ≤ δ → 0 ≤ b → b ≤ 1 →
      upper β a ν b < -1 / 25000 := by
  have h : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 (13 / 34, 6 / 7, 1),
      ∀ b ∈ Set.Icc (0 : ℝ) 1, upper v.1 v.2.1 v.2.2 b < -1 / 25000 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro b hb
    exact (upper_continuous hb.1).eventually_lt continuousAt_const
      ((upper_neg hb.1 hb.2).trans (by norm_num))
  obtain ⟨δ, hp, hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min (δ / 2) (1 / 100), by positivity, min_le_right _ _, ?_⟩
  intro β a ν b hβ ha hν hb hc
  have hlt := (min_le_left (δ / 2) (1 / 100)).trans_lt (half_lt_self hp)
  apply hh (y := (β, a, ν)) _ b ⟨hb, hc⟩
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨hβ.trans_lt hlt, ha.trans_lt hlt, hν.trans_lt hlt⟩

end

end

end Papers.arxiv_2611_05981.Witness
