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


public import Papers.arxiv_2610_14975.LinearStochastic.CommonBrownianGlobal
public import Papers.arxiv_2610_14975.LinearStochastic.UsualVersionFiltration
public import Papers.arxiv_2610_14975.LinearStochastic.JointUsualIndependence

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Actual global controlled SDEs on the usual augmentation of the original
joint Brownian natural filtration. Brownian paths need only be almost surely
continuous; all repaired-driver and filtration identifications are proved. -/
noncomputable section
namespace LinearStochastic.JointUsualBrownianGlobal
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.ENNReal _root_.BigOperators
open CommonVectorPicard CommonSolutionData CommonBrownianRepair
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [μ.IsComplete] {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {W : ι → ℝ≥0 → Ω → ℝ}
  (hW : ∀ i, IsBrownianReal (W i) μ) (hWm : ∀ i t, Measurable (W i t))
  (hInd : iIndepFun (fun i ω t ↦ W i t ω) μ)

include hW hInd
omit [Fintype ι] in
/-- True whole-future independence for the original Brownian motion in its
original usual joint filtration, with no path-continuity strengthening. -/
theorem coordinateForward [Finite ι] (i : ι) :
    CommonItoIsometry.ForwardIndependent (W i) (JointUsualNatural.usual (μ:=μ) W hWm) μ := by
  let := Fintype.ofFinite ι
  let : ∀ j, CommonItoIsometry.ForwardIndependent (repaired hW j)
      (JointCylinderGeneration.natural (repaired hW) (repaired_measurable hW)) μ :=
    fun j ↦ JointNaturalForward.coordinateForward (repaired hW)
      (fun k ↦ (repaired_brownian hW k).toIsPreBrownianReal) (repaired_measurable hW)
      (repaired_independent hW hInd) j
  have he := UsualVersionFiltration.repaired_usual_eq (P := μ.toProbabilityMeasure)
    (hP := (inferInstance : μ.IsComplete)) hWm hW
  simp only [Measure.coe_toProbabilityMeasure] at he
  rw [he]
  let : ∀ j, CommonItoIsometry.ForwardIndependent (repaired hW j)
      (JointUsualNatural.usual (μ:=μ) (repaired hW) (repaired_measurable hW)) μ :=
    fun j ↦ JointUsualIndependence.coordinateForward (repaired hW)
      (fun k ↦ (repaired_brownian hW k).toIsPreBrownianReal) (repaired_measurable hW)
      (repaired_independent hW hInd) (repaired_continuous hW) j
  exact UsualVersionFiltration.forward_congr (B:=repaired hW i)
    ((ProbabilityTheory.IsBrownianReal.mk_ae_forall_eq (hW i)))

omit [Fintype ι] in
/-- Genuine paired future independence on that same original usual filtration. -/
theorem pairForward [Finite ι] (i j : ι) :
    CommonItoCross.PairForwardIndependent (W i) (W j) (JointUsualNatural.usual (μ:=μ) W hWm) μ := by
  let := Fintype.ofFinite ι
  let : ∀ k, CommonItoIsometry.ForwardIndependent (repaired hW k)
      (JointCylinderGeneration.natural (repaired hW) (repaired_measurable hW)) μ :=
    fun k ↦ JointNaturalForward.coordinateForward (repaired hW)
      (fun l ↦ (repaired_brownian hW l).toIsPreBrownianReal) (repaired_measurable hW)
      (repaired_independent hW hInd) k
  have hp := JointUsualIndependence.pairForward (repaired hW)
    (fun k ↦ (repaired_brownian hW k).toIsPreBrownianReal) (repaired_measurable hW)
    (repaired_independent hW hInd) (repaired_continuous hW) i j
  have he := UsualVersionFiltration.repaired_usual_eq (P := μ.toProbabilityMeasure)
    (hP := (inferInstance : μ.IsComplete)) hWm hW
  simp only [Measure.coe_toProbabilityMeasure] at he
  rw [he]
  exact UsualVersionFiltration.pairForward_congr hp
    ((ProbabilityTheory.IsBrownianReal.mk_ae_forall_eq (hW i)))
    ((ProbabilityTheory.IsBrownianReal.mk_ae_forall_eq (hW j)))

/-- Global existence on the paper's actual usual Brownian filtration, for
ordinary progressive controls on the original complete probability space. -/
theorem exists_global_progressive_control (i₀ : ι) (T : ℝ≥0)
    (A : Matrix κ κ ℝ) (B : Matrix κ ν ℝ) (C : ι → Matrix κ κ ℝ) (D : ι → Matrix κ ν ℝ)
    (ξ : κ → Ω → ℝ)
    (hξ : ∀ b, StronglyMeasurable[JointUsualNatural.usual (μ := μ) W hWm 0] (ξ b))
    (hξ2 : ∀ b, MemLp (ξ b) 2 μ) (v : ν → ℝ≥0 → Ω → ℝ)
    (hv : ∀ b, IsProgressive (JointUsualNatural.usual (μ := μ) W hWm) (v b))
    (hv2 : ∀ b, MemLp (Function.uncurry (v b)) 2 ((CommonItoCLM.timeMeasureT T).prod μ)) :
    letI : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointUsualNatural.usual (μ:=μ) W hWm) μ := coordinateForward hW hWm hInd
    ∃ u : ν → H2 (JointUsualNatural.usual (μ:=μ) W hWm) μ T,
      (∀ b, (u b : ℝ≥0 × Ω → ℝ) =ᵐ[(CommonItoCLM.timeMeasureT T).prod μ] Function.uncurry (v b)) ∧
      Nonempty (Solution (fun i ↦ (hW i).toIsPreBrownianReal) hWm T A B C D ξ u) := by
  let : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointUsualNatural.usual (μ:=μ) W hWm) μ := coordinateForward hW hWm hInd
  choose u hu using fun b ↦ ProgressivePredictable.exists_predictable_Lp_of_progressive μ (hv b) T 2
      (hv2 b)
  exact ⟨u,hu,CommonBrownianGlobal.exists_global hW hWm i₀ T A B C D ξ hξ hξ2 u⟩

/-- Actual full-horizon pathwise uniqueness on the same usual filtration. -/
theorem global_unique (i₀ : ι) (T : ℝ≥0)
    (A : Matrix κ κ ℝ) (B : Matrix κ ν ℝ) (C : ι → Matrix κ κ ℝ) (D : ι → Matrix κ ν ℝ)
    (ξ : κ → Ω → ℝ)
    (hξ : ∀ b, StronglyMeasurable[JointUsualNatural.usual (μ := μ) W hWm 0] (ξ b))
    (hξ2 : ∀ b, MemLp (ξ b) 2 μ) (u : ν → H2 (JointUsualNatural.usual (μ := μ) W hWm) μ T) :
    letI : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointUsualNatural.usual (μ:=μ) W hWm) μ := coordinateForward hW hWm hInd
    ∀ q r : Solution (fun i ↦ (hW i).toIsPreBrownianReal) hWm T A B C D ξ u,
      ∀ᵐ ω ∂μ, ∀ b t, t ≤ T → q.path b t ω = r.path b t ω := by
  let : ∀ i, CommonItoIsometry.ForwardIndependent (W i)
      (JointUsualNatural.usual (μ:=μ) W hWm) μ := coordinateForward hW hWm hInd
  exact CommonBrownianGlobal.global_unique hW hWm i₀ T A B C D ξ hξ hξ2 u
end LinearStochastic.JointUsualBrownianGlobal

end
end
end Papers.arxiv_2610_14975
