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


public import Papers.arxiv_2610_14975.LinearStochastic.VectorH2Extension
public import Papers.arxiv_2610_14975.LinearStochastic.PredictableConstant

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! True coefficient naturality for the constructed window extension. -/
noncomputable section
namespace LinearStochastic.VectorExtensionNaturality
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.InnerProductSpace _root_.BigOperators
open CommonItoMultichannel VectorItoProduct
variable {Ω E F κ τ : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fintype κ] [Fintype τ] (b : OrthonormalBasis κ ℝ E) (c : OrthonormalBasis τ ℝ F)
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  [CommonItoIsometry.ForwardIndependent W 𝓕 μ] (hWm : ∀ t, Measurable (W t))

/-- Coefficient maps commute with the actual zero extension, proved from the
ambient product-measure representatives, without any integral oracle. -/
theorem compLp (a δ T : ℝ≥0) (h : a + δ ≤ T) (L : E →L[ℝ] F)
    (f : Lp E 2 (spacetimeMeasure (CommonTimeShift.filtration 𝓕 a) μ δ)) :
    L.compLp (VectorH2Extension.extendShift b hWm a δ T h f) =
      VectorH2Extension.extendShift c hWm a δ T h (L.compLp f) := by
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable (predictable_le_prod 𝓕)
      (Lp.stronglyMeasurable _)
  have hw := VectorH2Extension.window_ae (μ:=μ) a δ T h
    (fun z ↦ L.compLp f z = L (f z))
    (ae_of_ae_trim (predictable_le_prod (CommonTimeShift.filtration 𝓕 a)) (L.coeFn_compLp f))
  filter_upwards [ae_of_ae_trim (predictable_le_prod 𝓕)
    (L.coeFn_compLp (VectorH2Extension.extendShift b hWm a δ T h f)),
    VectorH2Extension.extendShift_ae b hWm a δ T h f,
    VectorH2Extension.extendShift_ae c hWm a δ T h (L.compLp f),hw] with z hL hf hLf hw
  rw [hL,hf,hLf]
  by_cases hz : a < z.1 ∧ z.1 ≤ a+δ
  · simp only [ite_eq_left hz]
    exact (hw hz).symm
  · simp only [ite_eq_right hz,map_zero]

/-- In particular, an actual normalized constant window is transformed by its
literal coefficient, including singular and zero coefficient maps. -/
theorem normalized_constant (a δ T : ℝ≥0) (h : a + δ ≤ T) (L : E →L[ℝ] F) (v : E) :
    L.compLp (VectorH2Extension.extendShift b hWm a δ T h
      (PredictableConstant.constant (𝓕:=CommonTimeShift.filtration 𝓕 a)
        (μ:=μ) δ ((Real.sqrt (δ:ℝ))⁻¹ • v))) =
    VectorH2Extension.extendShift c hWm a δ T h
      (PredictableConstant.constant (𝓕:=CommonTimeShift.filtration 𝓕 a)
        (μ:=μ) δ ((Real.sqrt (δ:ℝ))⁻¹ • L v)) := by
  rw [compLp b c hWm,PredictableConstant.constant_compLp,map_smul]
end LinearStochastic.VectorExtensionNaturality

end
end
end Papers.arxiv_2610_14975
