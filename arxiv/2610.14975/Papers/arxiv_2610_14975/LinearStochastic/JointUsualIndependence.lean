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


public import Papers.arxiv_2610_14975.LinearStochastic.JointUsualNatural

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.JointUsualIndependence
open MeasureTheory ProbabilityTheory JointUsualNatural
open scoped _root_.NNReal _root_.BigOperators
variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  (W : ι → ℝ≥0 → Ω → ℝ) (hW : ∀ i, IsPreBrownianReal (W i) μ)
  (hWm : ∀ i t, Measurable (W i t))
  (hInd : iIndepFun (fun i ω t => W i t ω) μ)
  [∀ i, CommonItoIsometry.ForwardIndependent (W i) (JointCylinderGeneration.natural W hWm) μ]
  (hWc : ∀ i ω, Continuous fun t => W i t ω)

include hW hInd hWc in
omit [Fintype ι] in
/-- Every event in the actual usual Brownian filtration equals a raw-natural
event modulo the original probability measure. -/
theorem exists_natural_event [Finite ι] (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[usual (μ := μ) W hWm t] A) :
    ∃ B, MeasurableSet[JointCylinderGeneration.natural W hWm t] B ∧ A =ᵐ[μ] B := by
  let := Fintype.ofFinite ι
  classical
  let f : Ω → ℝ := A.indicator (fun _ => 1)
  have hf2 : MemLp f 2 μ := (memLp_const (μ := μ) (1 : ℝ)).indicator ((usual (μ :=
    μ) W hWm).le t A hA).nullMeasurableSet
  let F : Lp ℝ 2 μ := hf2.toLp f
  have hFm : AEStronglyMeasurable[usual (μ := μ) W hWm t] F μ :=
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable.congr hf2.coeFn_toLp.symm
  have hm := natural_measurable_of_usual W hWm hW hInd hWc t F hFm
  refine ⟨{ω | hm.mk (F : Ω → ℝ) ω = 1},?_,?_⟩
  · exact measurableSet_eq_fun hm.stronglyMeasurable_mk.measurable measurable_const
  · filter_upwards [hf2.coeFn_toLp,hm.ae_eq_mk] with ω hf hg
    rw [←hg,hf]
    simp [f,Set.indicator_apply]

include hW hInd hWc in
omit [Fintype ι] in
/-- Genuine independence extends from the raw natural past to the usual
past because every such event has an actual raw representative. -/
theorem indep_usual [Finite ι] {m : MeasurableSpace Ω} (t : ℝ≥0)
    (hi : Indep (JointCylinderGeneration.natural (mΩ := mΩ) W hWm t) m μ) :
    Indep (usual (mΩ := mΩ) (μ := μ) W hWm t) m μ := by
  let := Fintype.ofFinite ι
  rw [Indep_iff] at hi ⊢
  intro A B hA hB
  obtain ⟨A',hA',he⟩ := exists_natural_event (mΩ := mΩ) W hW hWm hInd hWc t hA
  rw [measure_congr (ae_eq_set_inter (s' := B) (t' := B) he .rfl),measure_congr he]
  exact hi A' B hA' hB

include hW hInd hWc in
omit [Fintype ι] in
/-- Actual Brownian future independence and adaptation for the usual joint
filtration, derived rather than assumed. -/
theorem coordinateForward [Finite ι] (i : ι) :
    CommonItoIsometry.ForwardIndependent (W i) (usual (μ := μ) W hWm) μ where
  adapted t := ((JointNaturalForward.coordinateForward W hW hWm hInd i).adapted t).mono
    (natural_le_usual W hWm t)
  indep t := indep_usual W hW hWm hInd hWc t
    ((JointNaturalForward.coordinateForward W hW hWm hInd i).indep t)

include hW hInd hWc in
omit [Fintype ι] in
/-- The genuine paired future independence needed by multichannel Ito
isometry also persists in the actual usual filtration. -/
theorem pairForward [Finite ι] (i j : ι) :
    CommonItoCross.PairForwardIndependent (W i) (W j) (usual (μ := μ) W hWm) μ := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite ι
  intro t
  exact indep_usual W hW hWm hInd hWc t (JointNaturalForward.pairForward W hW hWm hInd i j t)

end LinearStochastic.JointUsualIndependence

end
end
end Papers.arxiv_2610_14975
