/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Sensitivity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture

/-!
# Transport bounds for reductions between CSPs

These are the mixture and restriction steps used to compare assignment laws in §4.3.1
of arXiv:2609.32357v1.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal NNReal BigOperators

variable {V W : Type} [Fintype V] [Fintype W]

/-- Restricting assignments to any injectively chosen subset of coordinates contracts Hamming
distance. -/
theorem hammingDist_restrict_le (e : W ↪ V) (x y : V → Bool) :
    hammingDist (x ∘ e) (y ∘ e) ≤ hammingDist x y := by
  classical
  let s := Finset.univ.filter fun w ↦ x (e w) ≠ y (e w)
  change s.card ≤ (Finset.univ.filter fun v ↦ x v ≠ y v).card
  rw [← Finset.card_map e]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩

private def restrictAssignment (e : W ↪ V) (x : HammingAssignment V) :
    HammingAssignment W :=
  Hamming.toHamming (Hamming.ofHamming x ∘ e)

private theorem lipschitzWith_restrictAssignment (e : W ↪ V) :
    LipschitzWith 1 (restrictAssignment e) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Hamming.dist_eq_hammingDist, restrictAssignment,
    Hamming.ofHamming_toHamming]
  exact_mod_cast hammingDist_restrict_le e (Hamming.ofHamming x) (Hamming.ofHamming y)

private theorem measurable_restrictAssignment (e : W ↪ V) :
    Measurable (restrictAssignment e) :=
  (lipschitzWith_restrictAssignment e).continuous.measurable

/-- The law of the restriction of a random assignment to a set of coordinates. -/
def OutputLaw.restrict (e : W ↪ V) (μ : OutputLaw V) : OutputLaw W :=
  WassersteinSpace.map (restrictAssignment e) (fun _ ↦ measurable_edist_right)
    (measurable_restrictAssignment e) (lipschitzWith_restrictAssignment e) μ

theorem OutputLaw.measure_restrict (e : W ↪ V) (μ : OutputLaw V) :
    (μ.restrict e).measure =
      μ.measure.map (fun x ↦ Hamming.toHamming (Hamming.ofHamming x ∘ e)) := by
  rw [OutputLaw.measure, OutputLaw.restrict, WassersteinSpace.coe_map,
    ProbabilityMeasure.toMeasure_map]
  rfl

local instance : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

/-- Projecting away the existential variables cannot increase Wasserstein distance. -/
theorem wasserstein_restrict_le (e : W ↪ V) (μ ν : OutputLaw V) :
    wasserstein (μ.restrict e) (ν.restrict e) ≤ wasserstein μ ν := by
  simpa only [wasserstein, OutputLaw.restrict, NNReal.coe_one, one_mul] using
    (WassersteinSpace.lipschitzWith_map (p := 1) (measurable_restrictAssignment e)
      (lipschitzWith_restrictAssignment e)).dist_le_mul μ ν

private def mixtureProbabilityMeasure {ι : Type} [Fintype ι] (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (μ : ι → OutputLaw V) : ProbabilityMeasure (HammingAssignment V) :=
  ⟨∑ i, w i • (μ i).measure, ⟨by
    simpa only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      using hw⟩⟩

/-- A finite mixture of random assignment laws with weights summing to one. -/
def OutputLaw.mixture {ι : Type} [Fintype ι] (w : ι → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (μ : ι → OutputLaw V) : OutputLaw V :=
  OutputLaw.ofProbabilityMeasure (mixtureProbabilityMeasure w hw μ)

@[simp]
theorem OutputLaw.measure_mixture {ι : Type} [Fintype ι] (w : ι → ℝ≥0∞)
    (hw : ∑ i, w i = 1) (μ : ι → OutputLaw V) :
    (OutputLaw.mixture w hw μ).measure = ∑ i, w i • (μ i).measure := by
  rw [OutputLaw.mixture, OutputLaw.measure_ofProbabilityMeasure]
  rfl

/-- Joint convexity bounds the distance between mixtures with the same weights. -/
theorem wasserstein_mixture_le {ι : Type} [Fintype ι] (w : ι → ℝ≥0∞)
    (hw : ∑ i, w i = 1) (μ ν : ι → OutputLaw V) :
    wasserstein (OutputLaw.mixture w hw μ) (OutputLaw.mixture w hw ν) ≤
      ∑ i, (w i).toReal * wasserstein (μ i) (ν i) := by
  classical
  let c : HammingAssignment V × HammingAssignment V → ℝ≥0∞ := fun z ↦ edist z.1 z.2
  have hwtotal : (∑ i, w i) ≠ ∞ := by rw [hw]; exact ENNReal.one_ne_top
  have hwfinite : ∀ i, w i ≠ ∞ := fun i ↦
    ENNReal.sum_ne_top.mp hwtotal i (Finset.mem_univ i)
  have hcostfinite (i : ι) : transportCost c (μ i).measure (ν i).measure ≠ ∞ := by
    rw [← wassersteinEDist_one_eq_transportCost measurable_edist]
    exact WassersteinSpace.wassersteinEDist_ne_top measurable_edist (μ i) (ν i)
  have hsumfinite : (∑ i, w i * transportCost c (μ i).measure (ν i).measure) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top (hwfinite i) (hcostfinite i)
  have hsum :
      transportCost c (∑ i, w i • (μ i).measure) (∑ i, w i • (ν i).measure) ≤
        ∑ i, w i * transportCost c (μ i).measure (ν i).measure := by
    simpa only [transportCost_smul (hwfinite _)] using
      transportCost_finset_sum_le Finset.univ c
        (fun i ↦ w i • (μ i).measure) (fun i ↦ w i • (ν i).measure)
  simpa only [wasserstein_eq_transportCost, OutputLaw.measure_mixture,
    ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (hwfinite i) (hcostfinite i)),
    ENNReal.toReal_mul] using ENNReal.toReal_mono hsumfinite hsum

/-- Every real function on assignments is integrable for an output law. -/
theorem OutputLaw.integrable (μ : OutputLaw V) (f : HammingAssignment V → ℝ) :
    Integrable f μ.measure := by
  classical
  refine (integrable_const (∑ x, ‖f x‖)).mono'
    (measurable_of_countable f).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  exact Finset.single_le_sum (fun t _ ↦ norm_nonneg (f t)) (Finset.mem_univ x)

/-- Expectations under a mixture are the weighted sum of the component expectations. -/
theorem OutputLaw.integral_mixture {ι : Type} [Fintype ι] (w : ι → ℝ≥0∞)
    (hw : ∑ i, w i = 1) (μ : ι → OutputLaw V) (f : HammingAssignment V → ℝ) :
    (∫ x, f x ∂(OutputLaw.mixture w hw μ).measure) =
      ∑ i, (w i).toReal * ∫ x, f x ∂(μ i).measure := by
  classical
  have hwtotal : (∑ i, w i) ≠ ∞ := by rw [hw]; exact ENNReal.one_ne_top
  have hwfinite : ∀ i, w i ≠ ∞ := fun i ↦
    ENNReal.sum_ne_top.mp hwtotal i (Finset.mem_univ i)
  rw [OutputLaw.measure_mixture, integral_finsetSum_measure]
  · simp only [integral_smul_measure, smul_eq_mul]
  · exact fun i _ ↦ ((μ i).integrable f).smul_measure (hwfinite i)

private theorem sum_fin_toList {ι M : Type} [AddCommMonoid M] (S : Multiset ι) (f : ι → M) :
    (∑ i : Fin S.toList.length, f (S.toList.get i)) = (S.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ S.toList.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get, ← Multiset.sum_coe, ← Multiset.map_coe,
    Multiset.coe_toList]

/-- Mix laws indexed by a multiset, with one summand for each occurrence. -/
def OutputLaw.multisetMixture {ι : Type} (S : Multiset ι) (w : ι → ℝ≥0∞)
    (hw : (S.map w).sum = 1) (μ : ι → OutputLaw V) : OutputLaw V :=
  OutputLaw.mixture (fun i : Fin S.toList.length ↦ w (S.toList.get i))
    ((sum_fin_toList S w).trans hw) (fun i ↦ μ (S.toList.get i))

@[simp]
theorem OutputLaw.measure_multisetMixture {ι : Type} (S : Multiset ι) (w : ι → ℝ≥0∞)
    (hw : (S.map w).sum = 1) (μ : ι → OutputLaw V) :
    (OutputLaw.multisetMixture S w hw μ).measure = (S.map fun i ↦ w i • (μ i).measure).sum := by
  rw [OutputLaw.multisetMixture, OutputLaw.measure_mixture]
  exact sum_fin_toList S (fun i ↦ w i • (μ i).measure)

/-- Distances between mixtures with shared multiset weights are bounded by averaging pairwise
distances using those weights. -/
theorem wasserstein_multisetMixture_le {ι : Type} (S : Multiset ι) (w : ι → ℝ≥0∞)
    (hw : (S.map w).sum = 1) (μ ν : ι → OutputLaw V) :
    wasserstein (OutputLaw.multisetMixture S w hw μ) (OutputLaw.multisetMixture S w hw ν) ≤
      (S.map fun i ↦ (w i).toReal * wasserstein (μ i) (ν i)).sum := by
  rw [OutputLaw.multisetMixture, OutputLaw.multisetMixture, ← sum_fin_toList]
  exact wasserstein_mixture_le _ _ _ _

/-- Expectations under a multiset mixture count every component occurrence. -/
theorem OutputLaw.integral_multisetMixture {ι : Type} (S : Multiset ι) (w : ι → ℝ≥0∞)
    (hw : (S.map w).sum = 1) (μ : ι → OutputLaw V) (f : HammingAssignment V → ℝ) :
    (∫ x, f x ∂(OutputLaw.multisetMixture S w hw μ).measure) =
      (S.map fun i ↦ (w i).toReal * ∫ x, f x ∂(μ i).measure).sum := by
  rw [OutputLaw.multisetMixture, OutputLaw.integral_mixture]
  exact sum_fin_toList S (fun i ↦ (w i).toReal * ∫ x, f x ∂(μ i).measure)

end

end

end Papers.arxiv_2609_32357
