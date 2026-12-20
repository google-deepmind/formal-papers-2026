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

public import Papers.arxiv_2611_05981.WeakStar
public import Papers.arxiv_2611_05981.WeakBalance

/-!
# Root weights and posterior maps on the compact star space
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary TreeUpdate

variable {X : Type} {d N : ℕ}

/-- A table of the child probabilities selected by a scalar observation. -/
@[expose] def table (g : X → ℝ) (z : Star X d N) := rows N d ℝ (g ∘ z.1)

/-- Conditional weight of the root value `b`. -/
@[expose] def side (g : X → ℝ) (b : Bool) (z : Star X d N) :=
  weight b (table g z) z.2

/-- Twice the conditional acceptance probability. -/
@[expose] def mass (g : X → ℝ) (z : Star X d N) := normalizer (table g z) z.2

/-- Root probability after accepting the incident clauses. -/
@[expose] def ratio (g : X → ℝ) (z : Star X d N) :=
  clamp (posterior (table g z) z.2)

theorem mass_nonneg {g : X → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) (z : Star X d N) :
    0 ≤ mass g z :=
  add_nonneg (weight_mem _ _ _ (fun _ _ ↦ hg _)).1 (weight_mem _ _ _ (fun _ _ ↦ hg _)).1

theorem mass_pos {g : X → ℝ} (hd : 0 < d) {z : Star X d N}
    (hg : ∀ i, g (z.1 i) ∈ Set.Ioo (0 : ℝ) 1) : 0 < mass g z :=
  add_pos (weight_pos hd _ _ _ (fun _ _ ↦ hg _)) (weight_pos hd _ _ _ (fun _ _ ↦ hg _))

variable [TopologicalSpace X] {g : X → ℝ}

theorem side_continuous (hg : Continuous g) (b : Bool) :
    Continuous (side (d := d) (N := N) g b) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  have h : Continuous (fun y : Star X d N ↦ weight b (table g y) z.2) := by
    refine continuous_finsetProd _ fun j _ ↦ ?_
    unfold factor
    split
    · refine continuous_const.sub (continuous_finsetProd _ fun i _ ↦ ?_)
      unfold signed
      split
      · exact hg.comp ((continuous_apply (finProdFinEquiv (j, i))).comp continuous_fst)
      exact continuous_const.sub
        (hg.comp ((continuous_apply (finProdFinEquiv (j, i))).comp continuous_fst))
    exact continuous_const
  refine h.continuousAt.congr_of_eventuallyEq ?_
  have he : ∀ᶠ y in 𝓝 z, y.2 = z.2 :=
    (continuous_snd.tendsto z).eventually (p := fun s ↦ s = z.2) (by
      rw [nhds_discrete]
      exact eventually_pure.mpr rfl)
  filter_upwards [he] with y hy
  rw [side, hy]

theorem mass_continuous (hg : Continuous g) :
    Continuous (mass (d := d) (N := N) g) :=
  (side_continuous hg false).add (side_continuous hg true)

theorem ratio_continuous (hg : Continuous g) {z : Star X d N} (hz : mass g z ≠ 0) :
    ContinuousAt (ratio g) z := by
  have h := (side_continuous (N := N) (d := d) hg true).continuousAt.div
    (mass_continuous hg).continuousAt hz
  refine (continuous_clamp.continuousAt.comp h).congr_of_eventuallyEq ?_
  filter_upwards [(mass_continuous hg).continuousAt.eventually_ne hz] with y hy
  unfold mass at hy
  rw [ratio, posterior, ite_eq_right hy]
  rfl

theorem ratio_measurable [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (hg : Continuous g) :
    Measurable (ratio (d := d) (N := N) g) := by
  have hm := (mass_continuous (d := d) (N := N) hg).measurable
  exact continuous_clamp.measurable.comp
    (Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const
      ((side_continuous hg true).measurable.div hm))

/-- Ordinary update on one realization, before integrating against the density. -/
@[expose] def output (z : Star Observation d N) := (ratio pre z, ratio post z)

theorem output_score {f : Observation → ℝ} (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Score (mass (d := d) (N := N) pre) (mass post) (f ∘ output) C := by
  refine ⟨fun _ ↦ hb _, fun z hp hq ↦ ?_, ?_⟩
  · exact hf.continuousAt.comp ((ratio_continuous continuous_pre hp).prodMk
      (ratio_continuous continuous_post hq))
  exact hf.measurable.comp ((ratio_measurable continuous_pre).prodMk
    (ratio_measurable continuous_post))

end

end

end Papers.arxiv_2611_05981.Weak
