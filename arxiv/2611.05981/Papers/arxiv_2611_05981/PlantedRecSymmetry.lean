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

public import Papers.arxiv_2611_05981.PlantedRecAction
public import Papers.arxiv_2611_05981.WeakPlanted

/-!
# Symmetry of the planted posterior for arbitrary inputs
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Comparison

variable {w : ℝ × ℝ}

theorem Box.swap (hw : Box w) : Box w.swap := ⟨hw.2, hw.1⟩

theorem Box.right (hw : Box w) (h : 0 < w.1 + w.2) :
    w.2 / (w.1 + w.2) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hw.2.1 h.le, (div_le_one h).mpr (le_add_of_nonneg_left hw.1.1)⟩

theorem probe_flip (ψ : BitProb → ℝ) (hw : Box w) :
    probe (ψ ∘ literal false) w = probe ψ w.swap := by
  simp only [probe, Function.comp_apply, Prod.snd_swap, Prod.fst_swap, add_comm w.2 w.1]
  by_cases he : w.1 + w.2 = 0
  · rw [he, zero_div, zero_mul, zero_mul]
  have hp := lt_of_le_of_ne (add_nonneg hw.1.1 hw.2.1) (Ne.symm he)
  have hq : w.1 / (w.1 + w.2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hw.1.1 hp.le, (div_le_one hp).mpr (le_add_of_nonneg_right hw.2.1)⟩
  refine congrArg (_ * ·) (congrArg ψ ?_)
  ext
  change 1 - (clamp (w.2 / (w.1 + w.2)) : ℝ) = _
  rw [clamp_mem (hw.right hp), clamp_mem hq]
  field_simp
  ring

theorem power_flip (D : ℝ) (σ : ProbabilityMeasure BitProb) (ψ : BitProb → ℝ) (n : ℕ)
    (hw : Box w) :
    (fullOp D σ)^[n] (probe (ψ ∘ literal false)) w =
      (fullOp D σ)^[n] (probe ψ) w.swap := by
  induction n generalizing w with
  | zero => exact probe_flip ψ hw
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fullOp, fullOp,
      clause, clause]
    refine congrArg (D * ·) (congrArg (mean _) (funext fun q ↦ ?_))
    exact congrArg (· / 2) ((congrArg₂ (· + ·) (ih (hw.drop_mem false q))
      (ih (hw.drop_mem true q))).trans (add_comm _ _))

theorem direct_flip (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ) {ψ : BitProb → ℝ}
    {C : ℝ} (hm : Measurable ψ) (hb : ∀ p, |ψ p| ≤ C) :
    direct μ d L (ψ ∘ literal false) = direct μ d L ψ := by
  rw [direct_series μ d L (hm.comp (literal_continuous false).measurable) (fun _ ↦ hb _),
    direct_series μ d L hm hb, series, series]
  exact congrArg (_ * ·) (tsum_congr fun n ↦ congrArg (· / _) (power_flip _ _ _ n unit_box))

theorem planted_symmetric (μ : ProbabilityMeasure BitProb) (d : ℕ) {L : ℝ}
    (hl : 0 ≤ L) : sym (planted μ d hl) = planted μ d hl := by
  refine measure_eq fun f _ hf ↦ ?_
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hf.continuous.abs.continuousOn
  have hb (p) : |f p| ≤ |f x| := hx (Set.mem_univ p)
  have hm := hf.continuous.measurable
  rw [sym_mean _ hm hb]
  change (mean _ f + mean _ (f ∘ literal false)) / 2 = _
  rw [mean_planted _ _ hl hm hb,
    mean_planted _ _ hl (hm.comp (literal_continuous false).measurable) (fun _ ↦ hb _),
    direct_flip μ d L hm hb]
  ring

end

end

end Papers.arxiv_2611_05981.PlantedRec
