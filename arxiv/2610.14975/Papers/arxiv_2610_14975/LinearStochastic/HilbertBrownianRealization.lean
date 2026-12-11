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


public import Papers.arxiv_2610_14975.LinearStochastic.HilbertSectionCoordinates
public import Papers.arxiv_2610_14975.LinearStochastic.CoordinatePathSolution
public import Papers.arxiv_2610_14975.LinearStochastic.CommonBrownianSections

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Every genuine Hilbert section solution is the same L² state and terminal
as a progressive continuous S² solution of the original equation. This closes
the analytic gap between section-based reachability and the paper's solution. -/
noncomputable section
namespace LinearStochastic.HilbertBrownianRealization
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.InnerProductSpace _root_.BigOperators
open CommonItoMultichannel CommonVectorPicard CommonLocalSolution LpOrthonormalCoordinates
open VectorItoProduct LinearDuality SectionLinearDuality HilbertLocalSolution
open HilbertSectionCoordinates CoordinatePathSolution

variable {Ω E U κ τ ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [Fintype κ] [Fintype τ] [Fintype ι] (b : OrthonormalBasis κ ℝ E)
  (c : OrthonormalBasis τ ℝ U)
  {W : ι → ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete μ]
  [∀ i, CommonItoIsometry.ForwardIndependent (W i) 𝓕 μ]
  (hW : ∀ i, IsBrownianReal (W i) μ) (hWm : ∀ i t, Measurable (W i t))
  (i₀ : ι) (T : ℝ≥0) (A : E →L[ℝ] E) (B : U →L[ℝ] E)
  (C : ι → E →L[ℝ] E) (D : ι → U →L[ℝ] E)
  (ξ : Ω → E) (hξ : StronglyMeasurable[𝓕 0] ξ) (hξ2 : MemLp ξ 2 μ)
  (u : Lp U 2 (spacetimeMeasure 𝓕 μ T)) (X : Lp E 2 (spacetimeMeasure 𝓕 μ T)) (XT : Ω → E)
  (hX : SectionIntegralSolution b (fun i => (hW i).toIsPreBrownianReal) hWm T ξ
      (A.compLp X + B.compLp u)
    (fun i => (C i).compLp X + (D i).compLp u) X XT)

/-- The actual scalar solution constructed from the supplied vector L² class. -/
@[expose]
def coordinateSolution : CommonSolutionData.Solution (𝓕:=𝓕)
    (fun i => (hW i).toIsPreBrownianReal) hWm T
    (coefficientMatrix b b A) (coefficientMatrix b c B)
    (fun i => coefficientMatrix b b (C i)) (fun i => coefficientMatrix b c (D i))
    (fun j ω => inner ℝ (b j) (ξ ω)) (fun j => coordinate c j u) :=
  CommonBrownianSections.ofSections hW hWm i₀ T _ _ _ _ _
    (fun j => (innerSL ℝ (b j)).continuous.comp_stronglyMeasurable hξ)
    (fun j => (innerSL ℝ (b j)).comp_memLp' hξ2) _ (fun j => coordinate b j X)
    (CommonSectionSolution.sections_of_real (fun i =>
        (hW i).toIsPreBrownianReal) hWm T _ _ _ _ _ _ _ (fun j => by
      have he := sections_coordinates b (fun i => (hW i).toIsPreBrownianReal) hWm T ξ XT _ _ X hX j
      filter_upwards [he] with s he
      filter_upwards [he] with ω he
      refine he.trans ?_
      apply congrArg₂ (· + ·)
      · rw [drift_coordinates b c T A B u X, innerSL_apply_apply]
      · apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun f : H2 𝓕 μ T ↦
          CommonItoProcessGeneral.itoProcessCLM ((hW i).toIsPreBrownianReal) T s.toNNReal (hWm i) f
            ω)
          (noise_coordinates b c T C D u X j i)))

/-- Endpoint identification uses the independent terminal integral equation. -/
theorem coordinateSolution_terminal (j : κ) :
    (fun ω => inner ℝ (b j) (XT ω)) =ᵐ[μ]
      (coordinateSolution b c hW hWm i₀ T A B C D ξ hξ hξ2 u X XT hX).path j T := by
  apply CommonBrownianSections.terminal_ofSections hW hWm i₀ T _ _ _ _ _ _ _ _ _ _
    (fun j ω => inner ℝ (b j) (XT ω)) _ j
  apply CommonSectionSolution.terminal_of_real (fun i => (hW i).toIsPreBrownianReal) hWm T
  intro a
  have he := terminal_coordinates b (fun i => (hW i).toIsPreBrownianReal) hWm T ξ XT _ _ X hX a
  filter_upwards [he] with ω he
  refine he.trans ?_
  apply congrArg₂ (· + ·)
  · rw [drift_coordinates b c T A B u X]
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun f : H2 𝓕 μ T ↦
      CommonItoProcessGeneral.itoProcessCLM ((hW i).toIsPreBrownianReal) T T (hWm i) f ω)
      (noise_coordinates b c T C D u X a i)

include c i₀ hξ hξ2 hX in
/-- The output path R is progressive, continuous and S², represents the very
same input X in product measure, has the supplied initial and terminal values,
and solves the original actual integral equation at every time. -/
theorem exists_realization : ∃ R : ℝ≥0 → Ω → E,
    IsStronglyProgressive 𝓕 R ∧
    (∀ᵐ ω ∂μ, ContinuousOn (fun t => R t ω) (Iic T)) ∧
    MemLp (ContinuousDoobL2.pathSup R T) 2 μ ∧
    ((X : ℝ≥0 × Ω → E) =ᵐ[(CommonItoCLM.timeMeasureT T).prod μ] Function.uncurry R) ∧
    (R 0 =ᵐ[μ] ξ) ∧ (R T =ᵐ[μ] XT) ∧
    (∀ t, t ≤ T → R t =ᵐ[μ] integralState b (fun i => (hW i).toIsPreBrownianReal) hWm T ξ
        (A.compLp X+B.compLp u)
      (fun i => (C i).compLp X+(D i).compLp u) (t:ℝ)) := by
  let q := coordinateSolution b c hW hWm i₀ T A B C D ξ hξ hξ2 u X XT hX
  have hq : assemble (mΛ:=𝓕.predictable) b q.X = X := assemble_coordinates (mΛ:=𝓕.predictable) b X
  have hspace : ((X : Lp E 2 (spacetimeMeasure 𝓕 μ T)) : ℝ≥0 × Ω → E)
      =ᵐ[(CommonItoCLM.timeMeasureT T).prod μ] Function.uncurry (reconstruct b q.path) := by
    have hall : ∀ᵐ z ∂(CommonItoCLM.timeMeasureT T).prod μ, ∀ j, q.X j z = q.path j z.1 z.2 := by
      rw [ae_all_iff]; exact q.representative
    have ha := ae_of_ae_trim (predictable_le_prod 𝓕) (assemble_ae (mΛ:=𝓕.predictable) b q.X)
    rw [hq] at ha
    filter_upwards [ha,hall] with z ha hq
    rw [ha]
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun x : ℝ => x • b j) (hq j))
  have hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => reconstruct b q.path t ω) (Iic T) := by
    have hall : ∀ᵐ ω ∂μ, ∀ j, ContinuousOn (fun t => q.path j t ω) (Iic T) := by
      rw [ae_all_iff]; exact q.continuous
    filter_upwards [hall] with ω hω
    exact continuousOn_finsetSum _ (fun j _ => (hω j).smul continuousOn_const)
  have hstart : reconstruct b q.path 0 =ᵐ[μ] ξ := by
    have hall : ∀ᵐ ω ∂μ, ∀ j, q.path j 0 ω = inner ℝ (b j) (ξ ω) := by
      rw [ae_all_iff]; exact q.initial
    filter_upwards [hall] with ω hω
    simpa only [reconstruct,hω] using b.sum_repr' (ξ ω)
  have hend : reconstruct b q.path T =ᵐ[μ] XT := by
    have hall : ∀ᵐ ω ∂μ, ∀ j, q.path j T ω = inner ℝ (b j) (XT ω) := by
      rw [ae_all_iff]
      exact fun j => (coordinateSolution_terminal b c hW hWm i₀ T A B C D ξ hξ hξ2 u X XT hX j).symm
    filter_upwards [hall] with ω hω
    simpa only [reconstruct,hω] using b.sum_repr' (XT ω)
  refine ⟨reconstruct b q.path,reconstruct_progressive b q.path
    (fun j => (q.progressive j).isStronglyProgressive),hc,
    reconstruct_S2 b T q.path (fun j => (q.progressive j).isStronglyProgressive) q.continuous
        q.squareSup,
    hspace,hstart,hend,?_⟩
  intro t ht
  have he := integral_ae b (fun i => (hW i).toIsPreBrownianReal) hWm T t ht _ _ _ q.path q.equation
  have hξeq : (fun ω => ∑ j, inner ℝ (b j) (ξ ω) • b j) = ξ := funext (fun ω => b.sum_repr' (ξ ω))
  have hd := assemble_driftInput b c T A B (fun j => coordinate c j u) q.X
  rw [hq,assemble_coordinates (mΛ:=𝓕.predictable)] at hd
  have hz : (fun i => assemble (mΛ:=𝓕.predictable) b
      (noiseInput T (fun i => coefficientMatrix b b (C i)) (fun i => coefficientMatrix b c (D i))
        (fun j => coordinate c j u) q.X i)) = fun i => (C i).compLp X+(D i).compLp u := by
    funext i
    rw [assemble_noiseInput,hq,assemble_coordinates (mΛ:=𝓕.predictable)]
  rw [hξeq,hd,hz] at he
  exact he

end LinearStochastic.HilbertBrownianRealization

end
end
end Papers.arxiv_2610_14975
