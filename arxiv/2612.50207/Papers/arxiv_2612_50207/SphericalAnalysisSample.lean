/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.StrongSignalSeparation
public import Papers.arxiv_2612_50207.SphericalPosteriorExperiment
import Mathlib.Tactic

/-! # Observations for the two centering conventions in the spherical experiment -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory WithLp

/-- With known zero means the observed rows are unchanged. With sample centering
the common sample mean is subtracted from every row. -/
noncomputable def sphericalAnalysisSample {n p q : ℕ} (c : Bool)
    (d : SphericalSample n p q) : SphericalSample n p q :=
  fun i ↦ toLp 2 (ccaAnalysisRows (fun j z ↦ z j) 0 c d i)

@[simp] theorem sphericalAnalysisSample_false {n p q : ℕ} (d : SphericalSample n p q) :
    sphericalAnalysisSample false d = d := by
  funext i
  simp only [sphericalAnalysisSample, ccaAnalysisRows, Bool.false_eq_true, ite_false, sub_zero]
  rfl

theorem measurable_sphericalAnalysisSample (n p q : ℕ) (c : Bool) :
    Measurable (sphericalAnalysisSample (n := n) (p := p) (q := q) c) := by
  cases c with
  | false =>
    change Measurable (fun d : SphericalSample n p q ↦ sphericalAnalysisSample false d)
    simp only [sphericalAnalysisSample_false]
    exact measurable_id
  | true =>
    apply Measurable.of_eval
    intro i
    apply (MeasurableEquiv.toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro j
    change Measurable (fun d : SphericalSample n p q ↦ ∑ k, sampleCenter n i k * (d k) j)
    exact Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.mul
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply k)))

end Papers.arxiv_2612_50207
