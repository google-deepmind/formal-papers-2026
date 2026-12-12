/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ThreeLabelPerturbationAnalysisInverse
public import Papers.arxiv_2611_30220.ThreeLabelSignalsSpectra
public import Papers.arxiv_2611_30220.BinaryCrossoverOrder

/-! Neither spectral lower bound dominates the other. The two comparisons use actual ensembles. -/
public section
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace Papers.arxiv_2611_30220.ThreeLabelPerturbation
open Measurement ClassicalCurve Quadratic Helstrom Pinching BinarySpectra
open SmallOverlap BinaryCrossover

/-- An equal-prior binary pure ensemble with a strictly stronger quadratic bound. -/
theorem exists_binary_quadratic_stronger :
    ∃ v w : Fin 2 → ℂ, amplitude v v = 1 ∧ amplitude w w = 1 ∧
      ∃ h : conditionalQ (binaryBlocks (1 / 2) v w) ∈ curveRange 0,
        phiInverse 0 _ h < inverse 0 (statistic (binaryBlocks (1 / 2) v w)) := by
  obtain ⟨u, hu, H⟩ := overlap_crossing
  let s : Icc (0 : ℝ) 1 := ⟨u / 2, by constructor <;> linarith [hu.1, hu.2]⟩
  have hlo := (H s).2.1 (by change 0 < u / 2; linarith [hu.1])
    (by change u / 2 < u; linarith [hu.1])
  have hlt : subentropyBound s < errorCurve s :=
    hlo.trans_le (by linarith [(error_remainder s.property).1])
  obtain ⟨v, w, hv, hw, hs⟩ := realize_overlap s.property
  obtain ⟨hc, he⟩ := ensemble_curves v w hv hw
  rw [hs] at hc he
  have him := (binary_pure_quadratic_exact (p := 1 / 2) (by constructor <;> norm_num) v w hv hw).2.1
  refine ⟨v, w, hv, hw, ?_⟩
  rw [him, he, hc]
  exact ⟨conditionalCurve_mem s, hlt⟩

/-- Every sufficiently small positive perturbation gives a three-signal ensemble
with a strictly stronger subentropy bound. -/
theorem three_signal_subentropy_stronger :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ he : e ∈ Icc 0 (1 / 6 : ℝ),
      ∃ h : conditionalQ (ThreeLabelSignals.weightedBlocks he) ∈ curveRange 1,
        inverse 1 (statistic (ThreeLabelSignals.weightedBlocks he)) < phiInverse 1 _ h := by
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 (1 / 6) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_rfl, by norm_num⟩
  filter_upwards [small, spectralBound_stronger] with e he hbound
  obtain ⟨hm, hlt⟩ := hbound
  have hr : e ∈ Icc (0 : ℝ) (1 / 6) := ⟨he.1.le, he.2.le⟩
  have hq : conditionalQ (ThreeLabelSignals.weightedBlocks hr) = spectralDifference e := by
    simpa [spectralDifference, spectrum] using ThreeLabelSignals.conditional_subentropy hr
  refine ⟨hr, ?_⟩
  rw [ThreeLabelSignals.quadratic_statistic, hq]
  exact ⟨hm, hlt⟩

end Papers.arxiv_2611_30220.ThreeLabelPerturbation
