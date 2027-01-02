/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedOrientationOracleLimit
public import Papers.arxiv_2612_50207.GaussianGramPosDef
import Mathlib.Tactic

/-! # The fixed-orientation score law for Gaussian observations with common means -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory

attribute [local irreducible] sphericalOracleFreshScoreSquaredCorrelation

/-- At any fixed orientation, subtracting the known mean or centering independent
Gaussian rows gives the corresponding observation in the zero-mean experiment. -/
theorem gaussian_rows_spherical_analysis_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n p q : ℕ) (hn : 0 < n)
    (ρ : ℝ) (θ : SphericalParameters p q)
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)))
    (μ : EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ (SphericalDesign.covariance ρ
      θ.1.val.ofLp θ.2.val.ofLp)) P) (c : Bool) :
    HasLaw (fun ω i ↦ toLp 2 (ccaAnalysisRows R μ c ω i))
      ((sphericalSamplingKernel n p q ρ θ).map (sphericalAnalysisSample c)) P := by
  let V := SphericalDesign.covariance ρ θ.1.val.ofLp θ.2.val.ofLp
  let Z (ω : Ω) : SphericalSample n p q := fun i ↦ R i ω - μ
  have hZ : HasLaw Z (sphericalSamplingKernel n p q ρ θ) P := by
    have hInd := hi.comp (fun _ x ↦ x-μ) (fun _ ↦ by fun_prop)
    exact hInd.hasLaw_pi (fun i ↦ (gaussian_shift_to_zero μ V).fun_comp_hasLaw (hl i))
  have rows (ω : Ω) : (fun i ↦ toLp 2 (ccaAnalysisRows R μ c ω i)) =
      sphericalAnalysisSample c (Z ω) := by
    cases c with
    | false => rw [sphericalAnalysisSample_false]; rfl
    | true =>
      let W := rowData R ω
      have he := sampleCenter_add_mean hn W (-μ.ofLp)
      have hmat : rowData (fun i (d : SphericalSample n p q) ↦ d i) (Z ω) =
          (Matrix.of fun i j ↦ W i j + (-μ.ofLp) j) := by
        ext i j
        change (R i ω) j - μ j = (R i ω) j + -μ j
        ring
      change (fun i ↦ toLp 2 ((sampleCenter n * W) i)) =
        fun i ↦ toLp 2 ((sampleCenter n * rowData (fun j d ↦ d j) (Z ω)) i)
      rw [hmat,he]
  exact ((hasLaw_map (measurable_sphericalAnalysisSample n p q c).aemeasurable).fun_comp hZ).congr
    (.of_forall rows)

/-- A measurable randomized decision rule has the same output law on the actual
Gaussian observations, with any common mean, as on the spherical experiment.
The seed is independent of the observations at each fixed population orientation. -/
theorem gaussian_rows_randomized_rule_law {Ω T A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (n p q : ℕ) (hn : 0 < n)
    (ρ : ℝ) (θ : SphericalParameters p q)
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)))
    (μ : EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ (SphericalDesign.covariance ρ
      θ.1.val.ofLp θ.2.val.ofLp)) P) (c : Bool) (seed : Ω → T) (ν : Measure T)
    (hseed : HasLaw seed ν P)
    (hind : IndepFun seed (fun ω i ↦ toLp 2 (ccaAnalysisRows R μ c ω i)) P)
    (a : T × SphericalSample n p q → A) (ha : Measurable a) :
    HasLaw (fun ω ↦ a (seed ω, fun i ↦ toLp 2 (ccaAnalysisRows R μ c ω i)))
      ((ν.prod ((sphericalSamplingKernel n p q ρ θ).map (sphericalAnalysisSample c))).map a) P := by
  have h := gaussian_rows_spherical_analysis_hasLaw P n p q hn ρ θ R μ hi hl c
  exact (hasLaw_map ha.aemeasurable).fun_comp
    ((indepFun_iff_hasLaw_prodMk_prod hseed h).mp hind)

/-- For independent jointly Gaussian observations with any common mean, either analysis
of the original observations gives the same oracle score law as the spherical-prior
experiment. The left side uses the fixed true directions and the original divisor n. -/
theorem gaussian_rows_fixed_oracle_fresh_score_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n p q : ℕ) (hn : 2 ≤ n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (θ : SphericalParameters p q)
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)))
    (μ : EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ (SphericalDesign.covariance ρ
      θ.1.val.ofLp θ.2.val.ofLp)) P) (c : Bool) :
    P.map (fun ω ↦ sphericalOracleFreshScoreSquaredCorrelation n p q ρ
      (fun i ↦ toLp 2 (ccaAnalysisRows R μ c ω i)) θ) =
    (dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)).map
      (fun z ↦ sphericalOracleFreshScoreSquaredCorrelation n p q ρ
        (sphericalAnalysisSample c z.1) z.2) := by
  let F := fun d : SphericalSample n p q ↦ sphericalOracleFreshScoreSquaredCorrelation n p q ρ d θ
  have hF : Measurable F := (measurable_sphericalOracleFreshScoreSquaredCorrelation n p q ρ).comp
    (measurable_id.prodMk measurable_const)
  have h := gaussian_rows_spherical_analysis_hasLaw P n p q (by omega) ρ θ R μ hi hl c
  calc
    _ = ((sphericalSamplingKernel n p q ρ θ).map (sphericalAnalysisSample c)).map F :=
      ((hasLaw_map hF.aemeasurable).fun_comp h).map_eq
    _ = _ := by
      rw [Measure.map_map hF (measurable_sphericalAnalysisSample n p q c)]
      exact spherical_fixed_oracle_fresh_score_law n p q hn hρ hρ₁ c θ

end Papers.arxiv_2612_50207
