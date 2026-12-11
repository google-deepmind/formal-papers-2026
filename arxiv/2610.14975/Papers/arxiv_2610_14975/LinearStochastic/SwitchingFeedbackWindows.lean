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


public import Papers.arxiv_2610_14975.LinearStochastic.SwitchingFeedbackIdentity
public import Papers.arxiv_2610_14975.LinearStochastic.VectorH2Orthogonality

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! The converse actual feedback bridge: an ordinary raw feedback identity
implies the genuine translated predictable L² class equation on each interval. -/
noncomputable section
namespace LinearStochastic.SwitchingFeedbackWindows
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.InnerProductSpace _root_.BigOperators
open CommonItoL2 CommonItoCLM CommonItoMultichannel SwitchingTimeMesh SwitchingFeedbackIdentity
variable {Ω E U κ τ : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [Fintype κ] [Fintype τ] (b : OrthonormalBasis κ ℝ E) (c : OrthonormalBasis τ ℝ U)

/-- The true raw feedback equation, together with the genuine state
representative, yields the constant-gain equation in every actual restart. -/
theorem window_of_feedback (T : ℝ≥0) (hT : 0 < T) (K : ℕ → E →L[ℝ] U)
    (u : Lp U 2 (spacetimeMeasure 𝓕 μ T)) (X : Lp E 2 (spacetimeMeasure 𝓕 μ T))
    (R : ℝ≥0 → Ω → E)
    (hR : (X : ℝ≥0 × Ω → E) =ᵐ[(timeMeasureT T).prod μ] Function.uncurry R)
    (hf : (u : ℝ≥0 × Ω → U) =ᵐ[(timeMeasureT T).prod μ] Function.uncurry (feedback T K R))
    (j : ℕ) :
    VectorH2Extension.shift c (time T j) (duration T j) T (mesh_inside T j) u =
      (K j).compLp (VectorH2Extension.shift b (time T j) (duration T j) T (mesh_inside T j) X) := by
  have he : (u : ℝ≥0 × Ω → U) =ᵐ[(timeMeasureT T).prod μ]
      fun z => SwitchingGain.gain T K z.1 (X z) := by
    filter_upwards [hf,hR] with z hf hr
    exact hf.trans (congrArg (fun x : E => SwitchingGain.gain T K z.1 x) hr).symm
  have hlocal := VectorH2Orthogonality.pull_ae (time T j) (duration T j) T (mesh_inside T j) he
  have ht : ∀ᵐ z ∂(timeMeasureT (duration T j)).prod μ, z.1 < duration T j :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_away_mesh (duration T j)).mono (fun _ h => h.1))
  have hc := ae_of_ae_trim (predictable_le_prod (CommonTimeShift.filtration 𝓕 (time T j)))
    ((K j).coeFn_compLp (VectorH2Extension.shift b (time T j) (duration T j) T (mesh_inside T j) X))
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable
    (predictable_le_prod (CommonTimeShift.filtration 𝓕 (time T j))) (Lp.stronglyMeasurable _)
  filter_upwards [VectorH2Extension.shift_ae c (time T j) (duration T j) T (mesh_inside T j) u,
    VectorH2Extension.shift_ae b (time T j) (duration T j) T (mesh_inside T j) X,
    hlocal,ht,hc] with z hu hx he ht hc
  have hmem : time T j+z.1 ∈ Ico (time T j) (time T (j+1)) := by
    refine ⟨le_add_right le_rfl,?_⟩
    rw [←next_time]
    exact add_lt_add_of_le_of_lt le_rfl ht
  rw [SwitchingGain.gain_on T hT K j (time T j+z.1) hmem] at he
  exact hu.trans (he.trans ((congrArg (K j) hx).symm.trans hc.symm))

/-- Raw feedback and all genuine translated class equations are equivalent. -/
theorem feedback_ae_iff (T : ℝ≥0) (hT : 0 < T) (K : ℕ → E →L[ℝ] U)
    (u : Lp U 2 (spacetimeMeasure 𝓕 μ T)) (X : Lp E 2 (spacetimeMeasure 𝓕 μ T))
    (R : ℝ≥0 → Ω → E)
    (hR : (X : ℝ≥0 × Ω → E) =ᵐ[(timeMeasureT T).prod μ] Function.uncurry R) :
    ((u : ℝ≥0 × Ω → U) =ᵐ[(timeMeasureT T).prod μ] Function.uncurry (feedback T K R)) ↔
      ∀ j, VectorH2Extension.shift c (time T j) (duration T j) T (mesh_inside T j) u =
        (K j).compLp (VectorH2Extension.shift b (time T j) (duration T j) T (mesh_inside T j) X) :=
  ⟨fun hf j => window_of_feedback b c T hT K u X R hR hf j,
    fun hw => feedback_ae b c T hT K u X R hR hw⟩

end LinearStochastic.SwitchingFeedbackWindows

end
end
end Papers.arxiv_2610_14975
