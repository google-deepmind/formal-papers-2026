module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.UsualControlClassification
public import Papers.arxiv_2610_14975.LinearStochastic.ControlDriverTransport
public import Papers.arxiv_2610_14975.LinearStochastic.JointUsualBrownianGlobal

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

/-! Full approximate/approximate-null classification on the original complete
probability space and the original Brownian usual filtration. No everywhere
path-continuity, representation, local-rate or solution-existence premise is
present; actual version transport preserves every control and terminal error. -/
noncomputable section
namespace LinearStochastic.BrownianControlClassification
open MeasureTheory ProbabilityTheory
open scoped _root_.NNReal
open ActualControlProperties CommonBrownianRepair
variable {Ω E U κ τ ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [μ.IsComplete]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [Fintype κ] [Fintype τ] [Fintype ι] (b : OrthonormalBasis κ ℝ E) (c : OrthonormalBasis τ ℝ U)
  {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) μ)
  (hWm : ∀ i t, Measurable (W i t)) (hInd : iIndepFun (fun i ω t => W i t ω) μ)

include c in
/-- For every T>0, actual AC and actual ANC are each equivalent to the
vanishing of the true terminal flag, under the paper's Brownian assumptions. -/
theorem classification (i₀ : ι) (T : ℝ≥0) (hT : 0 < T)
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (C : ι → E →L[ℝ] E) (D : ι → U →L[ℝ] E) :
    letI : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointUsualNatural.usual (μ:=μ) W hWm) μ :=
      JointUsualBrownianGlobal.coordinateForward hW hWm hInd
    (Approximate (𝓕:=JointUsualNatural.usual (μ:=μ) W hWm) b (fun i =>
        (hW i).toIsPreBrownianReal) hWm T A B C D ↔
      (ZeroObservationFlag.coefficients A B C D).flag (Module.finrank ℝ E) = ⊥) ∧
    (ApproximateNull (𝓕:=JointUsualNatural.usual (μ:=μ) W hWm) b (fun i =>
        (hW i).toIsPreBrownianReal) hWm T A B C D ↔
      (ZeroObservationFlag.coefficients A B C D).flag (Module.finrank ℝ E) = ⊥) := by
  let : ∀ i, CommonItoIsometry.ForwardIndependent (W i) (JointUsualNatural.usual (μ:=μ) W hWm) μ :=
    JointUsualBrownianGlobal.coordinateForward hW hWm hInd
  let : ∀ i, CommonItoIsometry.ForwardIndependent (repaired hW i)
      (JointCylinderGeneration.natural (repaired hW) (repaired_measurable hW)) μ :=
    fun i => JointNaturalForward.coordinateForward (repaired hW)
      (fun j => (repaired_brownian hW j).toIsPreBrownianReal) (repaired_measurable hW)
      (repaired_independent hW hInd) i
  let : ∀ i, CommonItoIsometry.ForwardIndependent (repaired hW i)
      (JointUsualNatural.usual (μ:=μ) (repaired hW) (repaired_measurable hW)) μ :=
    fun i => JointUsualIndependence.coordinateForward (repaired hW)
      (fun j => (repaired_brownian hW j).toIsPreBrownianReal) (repaired_measurable hW)
      (repaired_independent hW hInd) (repaired_continuous hW) i
  let : ∀ i, CommonItoIsometry.ForwardIndependent (repaired hW i)
      (JointUsualNatural.usual (μ:=μ) W hWm) μ :=
    fun i => CommonBrownianRepair.repaired_forward hW i
  have hr := UsualControlClassification.classification b c (repaired hW)
    (fun i => (repaired_brownian hW i).toIsPreBrownianReal) (repaired_measurable hW)
    (repaired_independent hW hInd) (repaired_continuous hW) i₀ T hT A B C D
  have hf := UsualVersionFiltration.repaired_usual_eq (P := μ.toProbabilityMeasure)
    (hP := (inferInstance : μ.IsComplete)) hWm hW
  simp only [Measure.coe_toProbabilityMeasure] at hf
  have hr' :
      (Approximate (𝓕:=JointUsualNatural.usual (μ:=μ) W hWm) b
        (fun i => (repaired_brownian hW i).toIsPreBrownianReal) (repaired_measurable hW) T A B C D ↔
        (ZeroObservationFlag.coefficients A B C D).flag (Module.finrank ℝ E) = ⊥) ∧
      (ApproximateNull (𝓕:=JointUsualNatural.usual (μ:=μ) W hWm) b
        (fun i => (repaired_brownian hW i).toIsPreBrownianReal) (repaired_measurable hW) T A B C D ↔
        (ZeroObservationFlag.coefficients A B C D).flag (Module.finrank ℝ E) = ⊥) := by
    simpa only [hf] using hr
  have he (i : ι) : ∀ᵐ ω ∂μ, ∀ t, W i t ω = repaired hW i t ω :=
    (ProbabilityTheory.IsBrownianReal.mk_ae_forall_eq (hW i)).mono (fun _ hω t => (hω t).symm)
  exact ⟨(ControlDriverTransport.approximate_iff (𝓕:=JointUsualNatural.usual (μ:=μ) W hWm) b
      (fun i => (hW i).toIsPreBrownianReal) (fun i => (repaired_brownian hW i).toIsPreBrownianReal)
      hWm (repaired_measurable hW) he T A B C D).trans hr'.1,
    (ControlDriverTransport.approximateNull_iff (𝓕:=JointUsualNatural.usual (μ:=μ) W hWm) b
      (fun i => (hW i).toIsPreBrownianReal) (fun i => (repaired_brownian hW i).toIsPreBrownianReal)
      hWm (repaired_measurable hW) he T A B C D).trans hr'.2⟩

end LinearStochastic.BrownianControlClassification

end
end
end Papers.arxiv_2610_14975
