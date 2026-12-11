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


public import Papers.arxiv_2610_14975.LinearStochastic.ShiftedSwitchingGain
public import Papers.arxiv_2610_14975.LinearStochastic.SwitchingFeedbackWindows
public import Papers.arxiv_2610_14975.LinearStochastic.CommonDelayedSwitchingUniqueness
public import Papers.arxiv_2610_14975.LinearStochastic.VectorHorizonRestriction

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! The literal delayed feedback implies actual zero prefix and constant-gain
translated window relations. All exceptional endpoints are removed in time measure. -/
noncomputable section
namespace LinearStochastic.ShiftedFeedbackWindows
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.InnerProductSpace
open CommonItoCLM CommonItoMultichannel SwitchingTimeMesh SwitchingFeedbackIdentity
variable {Ω E U κ τ : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [Fintype κ] [Fintype τ] (b : OrthonormalBasis κ ℝ E) (c : OrthonormalBasis τ ℝ U)

/-- The literal zero waiting gain forces the true predictable prefix control to zero. -/
theorem prefix_zero (a δ T : ℝ≥0) (h : a + δ = T) (K : ℕ → E →L[ℝ] U)
    (u : Lp U 2 (spacetimeMeasure 𝓕 μ T)) (R : ℝ≥0 → Ω → E)
    (hf : (u : ℝ≥0 × Ω → U) =ᵐ[(timeMeasureT T).prod μ]
      fun z => ShiftedSwitchingGain.gain a δ K z.1 (R z.1 z.2)) :
    VectorHorizonRestriction.restrict (show a ≤ T from h ▸ le_add_right le_rfl) u = 0 := by
  have ha : a ≤ T := h ▸ le_add_right le_rfl
  have hm : (timeMeasureT a).prod μ ≤ (timeMeasureT T).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ha) le_rfl) le_rfl
  have ht : ∀ᵐ z ∂(timeMeasureT a).prod μ, z.1 < a :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_away_mesh a).mono (fun _ ht => ht.1))
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable
    (predictable_le_prod 𝓕) (Lp.stronglyMeasurable _)
  filter_upwards [ae_of_ae_trim (predictable_le_prod 𝓕) (VectorHorizonRestriction.restrict_ae ha u),
    hf.filter_mono (ae_mono hm),ht,ae_of_ae_trim (predictable_le_prod 𝓕)
      (Lp.coeFn_zero U 2 (spacetimeMeasure 𝓕 μ a))] with z hu hf ht hz
  rw [hu,hf,ShiftedSwitchingGain.gain_before a δ K z.1 ht,hz]
  rfl

/-- Actual translated coefficient relation on every delayed dyadic interval. -/
theorem window (a δ T : ℝ≥0) (h : a + δ = T) (hδ : 0 < δ) (K : ℕ → E →L[ℝ] U)
    (u : Lp U 2 (spacetimeMeasure 𝓕 μ T)) (X : Lp E 2 (spacetimeMeasure 𝓕 μ T))
    (R : ℝ≥0 → Ω → E)
    (hR : (X : ℝ≥0 × Ω → E) =ᵐ[(timeMeasureT T).prod μ] Function.uncurry R)
    (hf : (u : ℝ≥0 × Ω → U) =ᵐ[(timeMeasureT T).prod μ]
      fun z => ShiftedSwitchingGain.gain a δ K z.1 (R z.1 z.2)) (j : ℕ) :
    VectorH2Extension.shift c (a+time δ j)
      (duration δ j) T (CommonDelayedSwitchingUniqueness.inside T a δ h j) u =
      (K j).compLp (VectorH2Extension.shift b (a+time δ j) (duration δ j) T
          (CommonDelayedSwitchingUniqueness.inside T a δ h j) X) := by
  have he : (u : ℝ≥0 × Ω → U) =ᵐ[(timeMeasureT T).prod μ]
      fun z => ShiftedSwitchingGain.gain a δ K z.1 (X z) := by
    filter_upwards [hf,hR] with z hf hr
    exact hf.trans (congrArg (fun x : E => ShiftedSwitchingGain.gain a δ K z.1 x) hr).symm
  have hlocal := VectorH2Orthogonality.pull_ae (a+time δ j) (duration δ j) T
    (CommonDelayedSwitchingUniqueness.inside T a δ h j) he
  have ht : ∀ᵐ z ∂(timeMeasureT (duration δ j)).prod μ, z.1 < duration δ j :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_away_mesh (duration δ j)).mono (fun _ h => h.1))
  have hc := ae_of_ae_trim (predictable_le_prod (CommonTimeShift.filtration 𝓕 (a+time δ j)))
    ((K j).coeFn_compLp (VectorH2Extension.shift b (a+time δ j) (duration δ j) T
      (CommonDelayedSwitchingUniqueness.inside T a δ h j) X))
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable
    (predictable_le_prod (CommonTimeShift.filtration 𝓕 (a+time δ j))) (Lp.stronglyMeasurable _)
  filter_upwards [VectorH2Extension.shift_ae c (a+time δ j) (duration δ j) T
      (CommonDelayedSwitchingUniqueness.inside T a δ h j) u,
    VectorH2Extension.shift_ae b (a+time δ j) (duration δ j) T
      (CommonDelayedSwitchingUniqueness.inside T a δ h j) X,hlocal,ht,hc] with z hu hx he ht hc
  have hmem : (a+time δ j)+z.1 ∈ Ico (a+time δ j) (a+time δ (j+1)) := by
    refine ⟨le_add_right le_rfl,?_⟩
    rw [←next_time,←add_assoc]
    exact add_lt_add_of_le_of_lt le_rfl ht
  rw [ShiftedSwitchingGain.gain_on a δ hδ K j ((a+time δ j)+z.1) hmem] at he
  exact hu.trans (he.trans ((congrArg (K j) hx).symm.trans hc.symm))

end LinearStochastic.ShiftedFeedbackWindows

end
end
end Papers.arxiv_2610_14975
