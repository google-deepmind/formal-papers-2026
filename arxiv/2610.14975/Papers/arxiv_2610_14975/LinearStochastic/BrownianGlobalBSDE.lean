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


public import Papers.arxiv_2610_14975.LinearStochastic.UsualGlobalBSDE
public import Papers.arxiv_2610_14975.LinearStochastic.JointUsualBrownianGlobal

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

/-! Backward solution transport to the original Brownian paths and their
original usual filtration. No everywhere-continuous-path premise remains. -/
noncomputable section
namespace LinearStochastic.BrownianGlobalBSDE
open MeasureTheory ProbabilityTheory
open scoped _root_.NNReal _root_.BigOperators
open CommonVectorPicard BSDEMatrixPicard BSDEPathData CommonBrownianRepair
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Actual backward data transports along indistinguishable drivers because
the constructed process-time Itô operators have already been proved equal. -/
@[expose]
def changeDriver {W V : ι → ℝ≥0 → Ω → ℝ}
    [∀ i, CommonItoIsometry.ForwardIndependent (W i) 𝓕 μ]
    [∀ i, CommonItoIsometry.ForwardIndependent (V i) 𝓕 μ]
    (hW : ∀ i, IsPreBrownianReal (W i) μ) (hV : ∀ i, IsPreBrownianReal (V i) μ)
    (hWm : ∀ i t, Measurable (W i t)) (hVm : ∀ i t, Measurable (V i t))
    (he : ∀ i, ∀ᵐ ω ∂μ, ∀ t, W i t ω = V i t ω)
    (T : ℝ≥0) (A : Matrix κ κ ℝ) (C : ι → Matrix κ κ ℝ)
    (η : κ → Lp ℝ 2 μ) (q : Solution (𝓕 := 𝓕) hW hWm T A C η) :
    Solution (𝓕:=𝓕) hV hVm T A C η := by
  refine ⟨q.X,q.path,q.progressive,q.continuous,q.squareSup,q.representative,q.terminal,?_⟩
  intro b t ht
  filter_upwards [q.equation b t ht] with ω hω
  apply hω.trans
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun f : Lp ℝ 2 μ ↦ f ω)
    (CommonItoVersion.process_congr (hW i) (hV i) (hWm i) (hVm i) (he i) T t (q.X.2 b i))

/-- Equality of actual filtrations transports the entire dependent solution
record, including its predictable L² classes. -/
def changeFiltration {𝓖 : Filtration ℝ≥0 mΩ} (he : 𝓕 = 𝓖)
    {W : ι → ℝ≥0 → Ω → ℝ}
    [∀ i, CommonItoIsometry.ForwardIndependent (W i) 𝓕 μ]
    [∀ i, CommonItoIsometry.ForwardIndependent (W i) 𝓖 μ]
    (hW : ∀ i, IsPreBrownianReal (W i) μ) (hWm : ∀ i t, Measurable (W i t))
    (T : ℝ≥0) (A : Matrix κ κ ℝ) (C : ι → Matrix κ κ ℝ)
    (η : κ → Lp ℝ 2 μ) (q : Solution (𝓕 := 𝓖) hW hWm T A C η) :
    Solution (𝓕:=𝓕) hW hWm T A C η := by
  cases he
  exact q

variable [μ.IsComplete] {W : ι → ℝ≥0 → Ω → ℝ}
  (hW : ∀ i, IsBrownianReal (W i) μ) (hWm : ∀ i t, Measurable (W i t))
  (hInd : iIndepFun (fun i ω t ↦ W i t ω) μ)

/-- Actual arbitrary-horizon adjoint BSDE existence under the paper's Brownian
path and usual-filtration assumptions, with no strengthened continuity, MR,
small-time, or solution-existence premise. -/
theorem exists_global (i₀ : ι) (T : ℝ≥0) (hT : 0 < T)
    (A : Matrix κ κ ℝ) (C : ι → Matrix κ κ ℝ) (η : κ → Lp ℝ 2 μ)
    (hη : ∀ b, AEStronglyMeasurable[JointUsualNatural.usual (μ := μ) W hWm T] (η b) μ) :
    letI : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointUsualNatural.usual (μ:=μ) W hWm) μ :=
      JointUsualBrownianGlobal.coordinateForward hW hWm hInd
    Nonempty (Solution (𝓕:=JointUsualNatural.usual (μ:=μ) W hWm)
      (fun i ↦ (hW i).toIsPreBrownianReal) hWm T A C η) := by
  let : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointUsualNatural.usual (μ:=μ) W hWm) μ :=
    JointUsualBrownianGlobal.coordinateForward hW hWm hInd
  have he := UsualVersionFiltration.repaired_usual_eq (P := μ.toProbabilityMeasure)
    (hP := (inferInstance : μ.IsComplete)) hWm hW
  simp only [Measure.coe_toProbabilityMeasure] at he
  have hη' (b : κ) : AEStronglyMeasurable[
      JointUsualNatural.usual (μ:=μ) (repaired hW) (repaired_measurable hW) T] (η b) μ := by
    apply (hη b).mono
    rw [he]
  let : ∀ i, CommonItoIsometry.ForwardIndependent (repaired hW i)
      (JointCylinderGeneration.natural (repaired hW) (repaired_measurable hW)) μ :=
    fun i ↦ JointNaturalForward.coordinateForward (repaired hW)
      (fun j ↦ (repaired_brownian hW j).toIsPreBrownianReal) (repaired_measurable hW)
      (repaired_independent hW hInd) i
  let : ∀ i, CommonItoIsometry.ForwardIndependent (repaired hW i)
      (JointUsualNatural.usual (μ:=μ) (repaired hW) (repaired_measurable hW)) μ :=
    fun i ↦ JointUsualIndependence.coordinateForward (repaired hW)
      (fun j ↦ (repaired_brownian hW j).toIsPreBrownianReal) (repaired_measurable hW)
      (repaired_independent hW hInd) (repaired_continuous hW) i
  obtain ⟨q'⟩ := UsualGlobalBSDE.exists_global (repaired hW)
    (fun i ↦ (repaired_brownian hW i).toIsPreBrownianReal)
    (repaired_measurable hW) (repaired_independent hW hInd) (repaired_continuous hW)
    i₀ T hT A C η hη'
  let q := changeFiltration he
    (fun i ↦ (repaired_brownian hW i).toIsPreBrownianReal)
    (repaired_measurable hW) T A C η q'
  exact ⟨changeDriver
    (fun i ↦ (repaired_brownian hW i).toIsPreBrownianReal)
    (fun i ↦ (hW i).toIsPreBrownianReal) (repaired_measurable hW) hWm
    (fun i ↦ (ProbabilityTheory.IsBrownianReal.mk_ae_forall_eq (hW i))) T A C η q⟩

end LinearStochastic.BrownianGlobalBSDE

end
end
end Papers.arxiv_2610_14975
