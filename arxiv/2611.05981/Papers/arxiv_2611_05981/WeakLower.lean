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

public import Papers.arxiv_2611_05981.WeakMesh
public import Papers.arxiv_2611_05981.WeakJensen

/-!
# Passage of nonnegative ratio estimates through finite approximations
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {a b : X → ℝ} {C : ℝ} {μ : ProbabilityMeasure X}

theorem ratio_bound (ha : Continuous a) (hb : Continuous b)
    (hp : ∀ x, 0 ≤ a x) (hq : ∀ x, 0 ≤ b x) (hC : 0 ≤ C)
    (h : ∀ n, mean μ (smooth a b n) ≤ C) :
    Integrable (fun x ↦ b x / a x) (μ : Measure X) ∧ mean μ (fun x ↦ b x / a x) ≤ C := by
  have hg := (hb.measurable.div ha.measurable).ennreal_ofReal
  have hi := (cost_bound hC hg (smooth_continuous ha hb)
    (smooth_pos hp hq) h (fun x ↦ ENNReal.tendsto_ofReal (smooth_limit a b x))).2
  simpa only [Pi.div_apply, ENNReal.toReal_ofReal (div_nonneg (hq _) (hp _))] using hi

variable {d N : ℕ} {ν : ProbabilityMeasure Observation}

/-- Joint law of the children before tilting, at a fixed degree. -/
abbrev Trial (d N : ℕ) := Star Observation d N

theorem from_finite {a b : Trial d N → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hp : ∀ z, 0 ≤ a z) (hq : ∀ z, 0 ≤ b z)
    {u : ℕ → ℝ} (ht : Tendsto u atTop (𝓝 C))
    (he : ∀ n, let g := grid n
      E (iid (Ordinary.row (g.law ν) d) N)
        (fun y ↦ b (flatten (g.point ν) y) / a (flatten (g.point ν) y)) ≤ u n) :
    Integrable (fun z ↦ b z / a z) (starLaw ν d N : Measure (Trial d N)) ∧
      mean (starLaw ν d N) (fun z ↦ b z / a z) ≤ C := by
  have hC : 0 ≤ C := ge_of_tendsto' ht fun n ↦
    (E_nonneg fun _ _ ↦ div_nonneg (hq _) (hp _)).trans (he n)
  refine ratio_bound ha hb hp hq hC fun j ↦ ?_
  refine le_of_tendsto_of_tendsto
    (star_limit (grid_limit ν) d N _ (smooth_continuous ha hb j)) ht
    (Eventually.of_forall fun n ↦ ?_)
  change mean (starLaw ((grid n).approx ν) d N) (smooth a b j) ≤ u n
  rw [Grid.approx, star_flat]
  exact (E_mono fun _ _ ↦ smooth_le hp hq j _).trans (he n)

end

end

end Papers.arxiv_2611_05981.Weak
