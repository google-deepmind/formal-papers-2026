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
public import Papers.arxiv_2610_14975.LinearStochastic.VectorH2Extension
public import Papers.arxiv_2610_14975.LinearStochastic.VectorH2Orthogonality

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Literal identification of a zero-extended local feedback with the
translated deterministic gain applied to the actual global state. -/
noncomputable section
namespace LinearStochastic.ShiftedFeedbackIdentity
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.InnerProductSpace
open CommonItoCLM CommonItoMultichannel
variable {Ω E U κ τ : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [Fintype κ] [Fintype τ] (b : OrthonormalBasis κ ℝ E) (c : OrthonormalBasis τ ℝ U)

/-- The feedback process that applies the time-shifted gain at each time to the current state of
the path `R`. -/
@[expose] def feedback (a δ : ℝ≥0) (K : ℕ → E →L[ℝ] U) (R : ℝ≥0 → Ω → E) : ℝ≥0 → Ω → U :=
  fun t ω => ShiftedSwitchingGain.gain a δ K t (R t ω)

include b c in
theorem progressive (a δ : ℝ≥0) (K : ℕ → E →L[ℝ] U) (R : ℝ≥0 → Ω → E)
    (hR : IsStronglyProgressive 𝓕 R) : IsStronglyProgressive 𝓕 (feedback a δ K R) := by
  let : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  let : FiniteDimensional ℝ U := c.toBasis.finiteDimensional_of_finite
  let : MeasurableSpace (E →L[ℝ] U) := borel _
  have hg : StronglyMeasurable (ShiftedSwitchingGain.gain a δ K) :=
    (ShiftedSwitchingGain.measurable_gain a δ K).stronglyMeasurable
  intro t
  exact (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
    ((hg.comp_measurable (measurable_subtype_coe.comp measurable_fst)).prodMk (hR t))

variable {W : ℝ≥0 → Ω → ℝ} [CommonItoIsometry.ForwardIndependent W 𝓕 μ]
  (hWm : ∀ t, Measurable (W t))

omit [CompleteSpace U] in
theorem feedback_ae (a δ T : ℝ≥0) (h : a + δ = T) (K : ℕ → E →L[ℝ] U)
    (v : Lp U 2 (spacetimeMeasure (CommonTimeShift.filtration 𝓕 a) μ δ))
    (Y : Lp E 2 (spacetimeMeasure (CommonTimeShift.filtration 𝓕 a) μ δ))
    (X : Lp E 2 (spacetimeMeasure 𝓕 μ T)) (R S : ℝ≥0 → Ω → E)
    (hv : (v : ℝ≥0 × Ω → U) =ᵐ[(timeMeasureT δ).prod μ]
      Function.uncurry (SwitchingFeedbackIdentity.feedback δ K S))
    (hY : (Y : ℝ≥0 × Ω → E) =ᵐ[(timeMeasureT δ).prod μ] Function.uncurry S)
    (hX : (X : ℝ≥0 × Ω → E) =ᵐ[(timeMeasureT T).prod μ] Function.uncurry R)
    (hshift : VectorH2Extension.shift b a δ T h.le X = Y) :
    (VectorH2Extension.extendShift c hWm a δ T h.le v : ℝ≥0 × Ω → U)
      =ᵐ[(timeMeasureT T).prod μ] Function.uncurry (feedback a δ K R) := by
  have hl : ∀ᵐ z ∂(timeMeasureT δ).prod μ,
      v z = SwitchingGain.gain δ K z.1 (R (a+z.1) z.2) := by
    have hs := VectorH2Extension.shift_ae b a δ T h.le X
    rw [hshift] at hs
    filter_upwards [hv,hY,hs,VectorH2Orthogonality.pull_ae a δ T h.le hX] with z hv hy hs hx
    change v z = SwitchingGain.gain δ K z.1 (S z.1 z.2) at hv
    rw [hv]
    exact congrArg (fun x : E => SwitchingGain.gain δ K z.1 x) (hy.symm.trans (hs.trans hx))
  have hw := VectorH2Extension.window_ae a δ T h.le
    (fun z => v z = SwitchingGain.gain δ K z.1 (R (a+z.1) z.2)) hl
  have hne : ∀ᵐ t ∂timeMeasureT T, t ≠ a := by
    rw [ae_iff]
    simp only [not_not,Set.ofPred_eq_eq_singleton]
    rw [timeMeasureT,Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null Set.inter_subset_left (CommonItoL2.timeMeasure_singleton a)
  have ht : ∀ᵐ t ∂timeMeasureT T, t ≤ T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.2
  filter_upwards [VectorH2Extension.extendShift_ae c hWm a δ T h.le v,hw,
    Measure.quasiMeasurePreserving_fst.ae hne,Measure.quasiMeasurePreserving_fst.ae ht]
    with z he hw hne ht
  change _ = ShiftedSwitchingGain.gain a δ K z.1 (R z.1 z.2)
  rw [he]
  by_cases ha : a ≤ z.1
  · have haz : a < z.1 := lt_of_le_of_ne ha hne.symm
    have hz : z.1 ≤ a+δ := h.symm ▸ ht
    rw [ite_eq_left ⟨haz,hz⟩,ShiftedSwitchingGain.gain,ite_eq_left ha]
    simpa only [add_tsub_cancel_of_le ha] using hw ⟨haz,hz⟩
  · rw [ite_eq_right (fun hh => ha hh.1.le),ShiftedSwitchingGain.gain,ite_eq_right ha]
    rfl

end LinearStochastic.ShiftedFeedbackIdentity

end
end
end Papers.arxiv_2610_14975
