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


public import Papers.arxiv_2610_14975.LinearStochastic.CommonIntegralPaste

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Actual predictable classes of a pasted continuous process and linear matrix
coefficient compatibility. No state equation is assumed in these identities. -/
noncomputable section
namespace LinearStochastic.CommonPastedClasses
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.ENNReal _root_.BigOperators
open CommonItoL2 CommonItoCLM CommonVectorPicard CommonShiftH2
open CommonHorizonRestriction CommonProcessPaste
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  [CommonItoIsometry.ForwardIndependent W 𝓕 μ]
  (hWm : ∀ t, Measurable (W t))

/-- The prefix class of the pasted raw process is the original prefix class. -/
theorem restriction_paste {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    [CommonItoIsometry.ForwardIndependent W 𝓕 μ] (hWm : ∀ t, Measurable (W t))
    (a δ : ℝ≥0) (R S : ℝ≥0 → Ω → ℝ)
    (X : H2 𝓕 μ a) (Z : H2 𝓕 μ (a + δ))
    (hX : (X : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT a).prod μ] Function.uncurry R)
    (hZ : (Z : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT (a + δ)).prod μ] Function.uncurry (paste a R S)) :
    restriction hWm (show a ≤ a+δ from le_add_right le_rfl) Z = X := by
  have hAdapt : StronglyAdapted 𝓕 W :=
    (inferInstance : CommonItoIsometry.ForwardIndependent W 𝓕 μ).adapted
  have hMeas : ∀ t, Measurable (W t) :=
    fun t ↦ (hAdapt t).measurable.mono (𝓕.le t) le_rfl
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable (predictable_le_prod 𝓕)
      (Lp.stronglyMeasurable _)
  have hm : (timeMeasureT a).prod μ ≤ (timeMeasureT (a+δ)).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (show Ioc (0:ℝ≥0) a ⊆ Ioc 0 (a+δ) from fun t ht ↦
        ⟨ht.1,ht.2.trans (le_add_right le_rfl)⟩) le_rfl) le_rfl
  have ht : ∀ᵐ t ∂timeMeasureT a, t ≤ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.2
  filter_upwards [ae_of_ae_trim (predictable_le_prod 𝓕) (restriction_ae hMeas (show a ≤
    a+δ from le_add_right le_rfl) Z),
    hZ.filter_mono (ae_mono hm),hX,Measure.quasiMeasurePreserving_fst.ae ht] with z hr hz hx ht
  exact hr.trans (hz.trans ((ite_eq_left ht).trans hx.symm))

/-- Positive restarted times lie strictly after the joining point, so the
translated class of the pasted process is exactly the second actual class. -/
theorem shift_paste (a δ : ℝ≥0) (R S : ℝ≥0 → Ω → ℝ)
    (Y : H2 (CommonTimeShift.filtration 𝓕 a) μ δ) (Z : H2 𝓕 μ (a + δ))
    (hY : (Y : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT δ).prod μ] Function.uncurry S)
    (hZ : (Z : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT (a + δ)).prod μ] Function.uncurry (paste a R S)) :
    shiftCLM a δ (a+δ) le_rfl Z = Y := by
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable
    (predictable_le_prod (CommonTimeShift.filtration 𝓕 a)) (Lp.stronglyMeasurable _)
  have ht : ∀ᵐ t ∂timeMeasureT δ, 0 < t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.1
  filter_upwards [shift_ae a δ (a+δ) le_rfl Z,pull_ae a δ (a+δ) le_rfl hZ,hY,
    Measure.quasiMeasurePreserving_fst.ae ht] with z hs hz hy ht
  apply hs.trans (hz.trans _)
  change (if a+z.1 ≤ a then R (a+z.1) z.2 else S (a+z.1-a) z.2) = Y z
  rw [ite_eq_right (not_le_of_gt (lt_add_of_pos_right a ht)),add_tsub_cancel_left]
  exact hy.symm

omit [IsProbabilityMeasure μ] in
/-- Every actual scalar linear operator commutes with literal finite matrix rows. -/
theorem map_matrixAction {𝓖 : Filtration ℝ≥0 mΩ} {κ ν : Type*} [Fintype κ] [Fintype ν]
    (t T : ℝ≥0) (L : H2 𝓕 μ T →L[ℝ] H2 𝓖 μ t)
    (A : Matrix κ ν ℝ) (X : ν → H2 𝓕 μ T) (a : κ) :
    L (matrixAction T A X a) = matrixAction t A (fun b ↦ L (X b)) a := by
  simp only [matrixAction_apply,map_sum,map_smul]

omit [IsProbabilityMeasure μ] in
/-- The same genuine commutation applies to state and control coefficient sums. -/
theorem map_linearInput {𝓖 : Filtration ℝ≥0 mΩ} {κ ν : Type*} [Fintype κ] [Fintype ν]
    (t T : ℝ≥0) (L : H2 𝓕 μ T →L[ℝ] H2 𝓖 μ t)
    (A : Matrix κ κ ℝ) (B : Matrix κ ν ℝ)
    (X : κ → H2 𝓕 μ T) (u : ν → H2 𝓕 μ T) (a : κ) :
    L (CommonLocalSolution.driftInput T A B u X a) =
      CommonLocalSolution.driftInput t A B (fun b ↦ L (u b)) (fun b ↦ L (X b)) a := by
  simp only [CommonLocalSolution.driftInput,Pi.add_apply,map_add,map_matrixAction]
end LinearStochastic.CommonPastedClasses

end
end
end Papers.arxiv_2610_14975
