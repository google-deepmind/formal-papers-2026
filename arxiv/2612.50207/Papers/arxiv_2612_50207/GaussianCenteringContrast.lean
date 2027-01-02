/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteringContrast
public import Papers.arxiv_2612_50207.GaussianLinearForm
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic

/-! # Joint Gaussian law of the sample contrasts in Appendix B.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {m n : ℕ} {J : Type*} [Fintype J]
local notation "F" => EuclideanSpace ℝ J
local notation "rows[" A "]" => (fun i ↦ toLp 2 (A i))
local notation "coords[" r "]" => (Matrix.of fun i j ↦ r i j)

/-- Multiplication by the transpose of a centering contrast removes any common row. -/
theorem IsCenteringContrast.transpose_mul_const {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) {d : Type*} (μ : d → ℝ) :
    Oᵀ * (Matrix.of fun (_ : Fin (m+1)) j ↦ μ j) = 0 := by
  let D : Matrix (Fin (m+1)) d ℝ := Matrix.of fun _ j ↦ μ j
  have hD : sampleCenter (m+1) * D = 0 := by
    simpa [D] using sampleCenter_add_mean (Nat.zero_lt_succ m) (0 : Matrix (Fin (m+1)) d ℝ) μ
  have ht : Oᵀ * sampleCenter (m+1) = Oᵀ := by
    rw [← hO.2, ← Matrix.mul_assoc, hO.1, Matrix.one_mul]
  change Oᵀ * D = 0
  calc
    Oᵀ * D = (Oᵀ * sampleCenter (m+1)) * D := by rw [ht]
    _ = 0 := by rw [Matrix.mul_assoc, hD, Matrix.mul_zero]

/-- Absorbing the divisor change into the contrast rows preserves the centered empirical
Gram matrix exactly. The ridge fit can then use the original penalties. -/
theorem IsCenteringContrast.empiricalGram_scaledContrast {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) (hm : 0 < m) {d : Type*} (Z : Matrix (Fin (m+1)) d ℝ) :
    let c := (m : ℝ)/(m+1 : ℕ)
    empiricalGram (Real.sqrt c • (Oᵀ*Z)) = empiricalGram (sampleCenter (m+1)*Z) := by
  intro c
  have hc : 0 ≤ c := by dsimp [c]; positivity
  rw [hO.empiricalGram_eq hm Z]
  unfold empiricalGram
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hc]
  exact congrArg (· • ((Oᵀ*Z)ᵀ * (Oᵀ*Z))) (mul_comm _ c)

/-- Rows of the matrix OᵀZ expressed as Euclidean feature vectors. -/
def contrastRows (O : Matrix (Fin n) (Fin m) ℝ) (r : Fin n → F) : Fin m → F :=
  rows[Oᵀ * coords[r]]

omit [Fintype J] in
private theorem measurable_contrastRows (O : Matrix (Fin n) (Fin m) ℝ) :
    Measurable (contrastRows (J := J) O) := by
  apply Measurable.of_eval
  intro k
  apply (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro j
  change Measurable (fun r : Fin n → F ↦ ∑ i, O i k * r i j)
  fun_prop

private theorem sum_inner_trace {k : ℕ} (A B : Matrix (Fin k) J ℝ) :
    (∑ i, ⟪toLp 2 (A i), toLp 2 (B i)⟫) = trace (Aᵀ * B) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, trace, diag_apply,
    Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem contrast_test_inner (O : Matrix (Fin n) (Fin m) ℝ) (r : Fin n → F)
    (T : Matrix (Fin m) J ℝ) :
    ⟪toLp 2 (contrastRows O r), toLp 2 (rows[T])⟫ =
      ⟪toLp 2 r, toLp 2 (rows[O*T])⟫ := by
  change (∑ i, ⟪toLp 2 ((Oᵀ * coords[r]) i), toLp 2 (T i)⟫) =
    ∑ i, ⟪toLp 2 (coords[r] i), toLp 2 ((O*T) i)⟫
  rw [sum_inner_trace, sum_inner_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc]

private theorem contrast_test_mean {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O)
    (T : Matrix (Fin m) J ℝ) (μ : F) :
    (∑ i, ⟪toLp 2 ((O*T) i), μ⟫) = 0 := by
  let D : Matrix (Fin (m+1)) J ℝ := Matrix.of fun _ j ↦ μ j
  change (∑ i, ⟪toLp 2 ((O*T) i), toLp 2 (D i)⟫) = 0
  rw [sum_inner_trace, transpose_mul, Matrix.mul_assoc, hO.transpose_mul_const, Matrix.mul_zero,
    trace_zero]

private theorem contrast_test_quadratic {O : Matrix (Fin n) (Fin m) ℝ} (hO : Oᵀ*O = 1)
    (T : Matrix (Fin m) J ℝ) (S : Matrix J J ℝ) :
    (∑ i, (O*T) i ⬝ᵥ S *ᵥ (O*T) i) = ∑ i, T i ⬝ᵥ S *ᵥ T i := by
  change trace ((O*T) * (S * (O*T)ᵀ)) = trace (T * (S * Tᵀ))
  calc
    _ = trace (O * (T * (S * Tᵀ)) * Oᵀ) := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_cycle, hO, Matrix.one_mul]

variable [DecidableEq J]

/-- The product Gaussian measure on the original rows is sent by Oᵀ to the product
of centered Gaussian row measures, for every positive semidefinite covariance. -/
theorem IsCenteringContrast.measurePreserving_gaussianRows
    {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O)
    (μ : F) (S : Matrix J J ℝ) (hS : S.PosSemidef) :
    MeasurePreserving (contrastRows O)
      (Measure.pi fun _ : Fin (m+1) ↦ multivariateGaussian μ S)
      (Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S) := by
  let P := Measure.pi fun _ : Fin (m+1) ↦ multivariateGaussian μ S
  have hc := measurable_contrastRows (J := J) O
  refine ⟨hc, charFun_eq_pi_iff.mp fun t ↦ ?_⟩
  let T : Matrix (Fin m) J ℝ := coords[t]
  let u := toLp 2 (rows[O*T])
  have htest : charFun ((P.map (contrastRows O)).map (toLp 2)) t =
      charFun (P.map (toLp 2)) u := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
      integral_map hc.aemeasurable (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with r
    rw [show ⟪toLp 2 (contrastRows O r), t⟫ = ⟪toLp 2 r, u⟫ from contrast_test_inner O r T]
  rw [htest, show charFun (P.map (toLp 2)) u = _ from charFun_pi u]
  simp only [charFun_multivariateGaussian hS, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub, ← Complex.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    ← Complex.ofReal_sum, Finset.sum_neg_distrib]
  have hm : (∑ i, ⟪u i, μ⟫) = 0 := contrast_test_mean hO T μ
  have hv : (∑ i, (u i) ⬝ᵥ S *ᵥ (u i)) = ∑ i, (t i) ⬝ᵥ S *ᵥ (t i) :=
    contrast_test_quadratic hO.1 T S
  rw [hm, hv]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For independent Gaussian observations on any probability space, the actual rows
of OᵀZ have joint law N(0,S) raised to the m-fold product. -/
theorem IsCenteringContrast.hasLaw_gaussianContrastRows
    {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O)
    (R : Fin (m+1) → Ω → F) (μ : F) (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ rows[Oᵀ * rowData R ω])
      (Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S) P :=
  (hO.measurePreserving_gaussianRows μ S hS).fun_comp_hasLaw (hi.hasLaw_pi hlaw)

variable [IsProbabilityMeasure P]

/-- The marginal laws and independence hypotheses used by the known-means bounds
hold simultaneously for the contrast rows. -/
theorem IsCenteringContrast.independent_gaussianContrastRows
    {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O)
    (R : Fin (m+1) → Ω → F) (μ : F) (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P) :
    let Y := fun (k : Fin m) ω ↦ toLp 2 ((Oᵀ * rowData R ω) k)
    iIndepFun Y P ∧ ∀ k, HasLaw (Y k) (multivariateGaussian 0 S) P := by
  intro Y
  have hj := hO.hasLaw_gaussianContrastRows R μ S hS hi hlaw
  have hrow (k : Fin m) : HasLaw (Y k) (multivariateGaussian 0 S) P :=
    (measurePreserving_eval (fun _ : Fin m ↦ multivariateGaussian 0 S) k).fun_comp_hasLaw hj
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hrow).mpr hj, hrow⟩

omit [IsProbabilityMeasure P] in
/-- Scaling each contrast row by √c yields independent rows with covariance cS.
For c=m/(m+1) these rows have the same empirical Gram matrix as the centered data. -/
theorem IsCenteringContrast.hasLaw_scaledGaussianContrastRows
    {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O)
    (R : Fin (m+1) → Ω → F) (μ : F) (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P)
    {c : ℝ} (hc : 0 ≤ c) :
    HasLaw (fun ω (k : Fin m) ↦ Real.sqrt c • toLp 2 ((Oᵀ * rowData R ω) k))
      (Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 (c • S)) P := by
  have hscale : MeasurePreserving (fun v : F ↦ Real.sqrt c • v)
      (multivariateGaussian 0 S) (multivariateGaussian 0 (c • S)) := by
    refine ⟨by fun_prop, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    rw [charFun_map_smul, charFun_multivariateGaussian hS,
      charFun_multivariateGaussian (hS.smul hc)]
    have hq : (Real.sqrt c • (ofLp t)) ⬝ᵥ S *ᵥ (Real.sqrt c • (ofLp t)) =
        ofLp t ⬝ᵥ (c • S) *ᵥ ofLp t := by
      simp only [mulVec_smul, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt hc]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    exact congrArg (fun a : ℝ ↦ Complex.exp (-((a : ℂ)/2))) hq
  exact (measurePreserving_pi _ _ (fun _ : Fin m ↦ hscale)).fun_comp_hasLaw
    (hO.hasLaw_gaussianContrastRows R μ S hS hi hlaw)

end Papers.arxiv_2612_50207
