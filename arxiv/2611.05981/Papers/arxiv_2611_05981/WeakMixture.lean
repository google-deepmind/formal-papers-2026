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

public import Papers.arxiv_2611_05981.WeakFinite
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Countable mixtures of reweighted observations
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

variable {Y : Type} [MeasurableSpace Y]

/-- A weighted pushforward, before summing the degree law. -/
structure WeightedSample (Y : Type) [MeasurableSpace Y] where
  /-- The product sample space for the given degree. -/
  Space : Type
  [meas : MeasurableSpace Space]
  /-- The law before reweighting. -/
  law : ProbabilityMeasure Space
  /-- Nonnegative, possibly unbounded density. -/
  density : Space → ℝ
  pos : ∀ x, 0 ≤ density x
  measurable : Measurable density
  finite : Integrable density (law : Measure Space)
  /-- The observable of the sample. -/
  read : Space → Y
  observable : Measurable read

attribute [instance] WeightedSample.meas

namespace WeightedSample

variable (u : WeightedSample Y)

/-- Total mass after the change of measure. -/
@[expose] def total := mean u.law u.density

/-- The possibly unnormalized law of the output. -/
@[expose] def push := Measure.map u.read
  ((u.law : Measure u.Space).withDensity (fun x ↦ ENNReal.ofReal (u.density x)))

theorem total_pos : 0 ≤ u.total := integral_nonneg u.pos

theorem push_univ : u.push Set.univ = ENNReal.ofReal u.total := by
  rw [push, Measure.map_apply u.observable MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal u.finite (Eventually.of_forall u.pos)).symm

theorem integral_push {f : Y → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂u.push) = mean u.law (fun x ↦ u.density x * f (u.read x)) := by
  rw [push, integral_map u.observable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul u.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [ENNReal.toReal_ofReal (u.pos _), smul_eq_mul])

variable (b : ℕ → WeightedSample Y) {w : ℕ → ℝ}

/-- Realize the normalized mixture as a Borel probability measure. -/
@[expose] def mixLaw (hw : ∀ i, 0 ≤ w i) (ht : HasSum (fun i ↦ w i * (b i).total) 1) :
    ProbabilityMeasure Y :=
  ⟨Measure.sum fun i ↦ ENNReal.ofReal (w i) • (b i).push, by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, push_univ, ← ENNReal.ofReal_mul (hw _),
      ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hw i) (b i).total_pos)
        ht.summable, ht.tsum_eq, ENNReal.ofReal_one]⟩

theorem mean_mix (hw : ∀ i, 0 ≤ w i) (ht : HasSum (fun i ↦ w i * (b i).total) 1)
    {f : Y → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    mean (mixLaw b hw ht) f = ∑' i, w i *
      mean (b i).law (fun x ↦ (b i).density x * f ((b i).read x)) := by
  have he : Integrable f (mixLaw b hw ht : Measure Y) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by rw [norm_eq_abs]; exact hb x)
  have h := integral_sum_measure (μ := fun i ↦ ENNReal.ofReal (w i) • (b i).push) he
  exact h.trans (tsum_congr fun i ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul, integral_push _ hf])

end WeightedSample

end

end

end Papers.arxiv_2611_05981.Weak
