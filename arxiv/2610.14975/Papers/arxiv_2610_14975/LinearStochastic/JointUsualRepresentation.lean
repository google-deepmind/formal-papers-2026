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


public import Papers.arxiv_2610_14975.LinearStochastic.JointUsualIndependence
public import Papers.arxiv_2610_14975.LinearStochastic.CommonFiltrationTransport

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.JointUsualRepresentation
open MeasureTheory ProbabilityTheory CommonItoMultichannel
open scoped _root_.NNReal _root_.BigOperators
variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  (W : ι → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsPreBrownianReal (W i) μ)
  (hWm : ∀ i t, Measurable (W i t))
  (hInd : iIndepFun (fun i ω t => W i t ω) μ)
  (hWc : ∀ i ω, Continuous fun t => W i t ω)

/-- Martingale representation on the actual usual augmentation of the joint
Brownian natural filtration. Both raw and usual future-independence instances
are constructed from the actual independent Brownian coordinates. -/
theorem represented (T : ℝ≥0) (F : Lp ℝ 2 μ)
    (hFm : AEStronglyMeasurable[JointUsualNatural.usual (μ := μ) W hWm T] F μ) :
    letI : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointCylinderGeneration.natural W hWm) μ :=
      fun i => JointNaturalForward.coordinateForward W hW hWm hInd i
    letI : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointUsualNatural.usual (μ := μ) W hWm) μ :=
      fun i => JointUsualIndependence.coordinateForward W hW hWm hInd hWc i
    BSDEIntegralRange.Represented hW hWm
      (JointUsualIndependence.pairForward W hW hWm hInd hWc)
      (fun _ _ hij => hInd.indepFun hij) T F := by
  classical
  let : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointCylinderGeneration.natural W hWm) μ :=
    fun i => JointNaturalForward.coordinateForward W hW hWm hInd i
  let : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointUsualNatural.usual (μ := μ) W hWm) μ :=
    fun i => JointUsualIndependence.coordinateForward W hW hWm hInd hWc i
  have hraw := JointUsualNatural.natural_measurable_of_usual W hWm hW hInd hWc T F hFm
  obtain ⟨ξ,hξ,f,he⟩ := JointMartingaleRepresentation.represented W hW hWm hInd hWc T F hraw
  let hle := JointUsualNatural.natural_le_usual (μ := μ) W hWm
  let g : BSDEIntegralRange.ChannelH2 (ι := ι) (𝓕 := JointUsualNatural.usual (μ := μ) W hWm) (μ :=
    μ) T :=
    WithLp.toLp 2 (fun i => CommonFiltrationTransport.integrandInclusion hle T (f i))
  refine ⟨ξ,hξ.mono (hle 0),g,?_⟩
  rw [he]
  congr 1
  change (∑ i, CommonItoCLM.itoIntegralCLMT (𝓕 := JointCylinderGeneration.natural W hWm)
    (hW i) T (hWm i) (f i)) = ∑ i, CommonItoCLM.itoIntegralCLMT
      (𝓕 := JointUsualNatural.usual (μ := μ) W hWm) (hW i) T (hWm i)
      (CommonFiltrationTransport.integrandInclusion hle T (f i))
  apply Finset.sum_congr rfl
  intro i _
  exact (CommonFiltrationTransport.integral_inclusion (hW i) (hWm i) hle T (f i)).symm

end LinearStochastic.JointUsualRepresentation

end
end
end Papers.arxiv_2610_14975
