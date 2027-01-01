/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.CovarianceConcentration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian covariance deviations in rank one

The scalar concentration argument evaluates the chi-square moment generating
function and applies the Chernoff inequality to both tails.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal Real Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

/-- The moment generating function of a centered squared standard normal. -/
theorem integral_exp_centered_gaussian_sq {t : ℝ} (ht : t < 1 / 2) :
    (∫ x : ℝ, Real.exp (t * (x ^ 2 - 1)) ∂gaussianReal 0 1) =
      Real.exp (-t) / Real.sqrt (1 - 2*t) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have eq (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (t * (x ^ 2 - 1)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t)) * Real.exp (-(1/2 - t) * x ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
      ← Real.exp_add]
    congr 2; ring
  simp_rw [eq]
  rw [integral_const_mul, integral_gaussian]
  have hpos : 0 < 1/2 - t := by linarith
  have hpos' : 0 < 1 - 2*t := by linarith
  have he : Real.pi / (1/2-t) = (2 * Real.pi) / (1-2*t) := by field_simp
  rw [he, Real.sqrt_div (by positivity)]
  field_simp

/-- The centered chi-square statistic from `n` independent Gaussian scalars. -/
def centeredChiSquare {n : ℕ} (g : Fin n → ℝ) : ℝ := ∑ i, (g i ^ 2 - 1)

private noncomputable abbrev standardScalarRows (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private theorem mgf_centeredChiSquare (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    mgf (@centeredChiSquare n) (standardScalarRows n) t =
      (Real.exp (-t) / Real.sqrt (1 - 2*t)) ^ n := by
  simp only [mgf, centeredChiSquare, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (t * (x ^ 2 - 1))), Fintype.card_fin,
    integral_exp_centered_gaussian_sq ht]

private theorem integrable_exp_centeredChiSquare (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun g => Real.exp (t * centeredChiSquare g)) (standardScalarRows n) := by
  apply Integrable.of_integral_ne_zero
  change mgf _ _ t ≠ 0
  rw [mgf_centeredChiSquare n ht]
  have : 0 < 1 - 2*t := by linarith
  positivity

private theorem cgf_centeredChiSquare_le (n : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    cgf (@centeredChiSquare n) (standardScalarRows n) t ≤ (n : ℝ) * (4 * t ^ 2) := by
  have ht₁ := (abs_le.mp ht).2
  have hb : 0 < 1 - 2*t := by linarith
  rw [cgf, mgf_centeredChiSquare n (by linarith), Real.log_pow,
    Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hb).ne', Real.log_exp, Real.log_sqrt hb.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlog := Real.one_sub_inv_le_log_of_pos hb
  have haux : -t - (1 - (1 - 2*t)⁻¹) / 2 = 2 * t^2 / (1 - 2*t) := by
    generalize ha : 1 - 2*t = a at hb ⊢
    field_simp [hb.ne']; rw [← ha]; ring
  calc -t - Real.log (1 - 2*t) / 2 ≤ -t - (1 - (1 - 2*t)⁻¹) / 2 := by linarith
       _ = _ := haux
       _ ≤ 4 * t^2 := (div_le_iff₀ hb).mpr
         (by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)])

private theorem exists_chiSquare_tilt {N u : ℝ} (hN : 0 < N) (hu : 0 < u) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/4 ∧
      -t * (12 * max (Real.sqrt (u/N)) (u/N) * N) + N * (4 * t^2) ≤ -2*u := by
  let z := u/N
  have hz : 0 < z := div_pos hu hN
  have hNz : N*z = u := mul_div_cancel₀ _ hN.ne'
  have hroot := Real.sq_sqrt hz.le
  by_cases h : z ≤ 1
  · have h1 : Real.sqrt z ≤ 1 := by simpa using Real.sqrt_le_sqrt h
    refine ⟨Real.sqrt z / 4, by positivity, by linarith, ?_⟩
    change -(Real.sqrt z / 4) * (12 * max (Real.sqrt z) z * N) + _ ≤ _
    have hm : z ≤ Real.sqrt z := Real.le_sqrt_of_sq_le
      (by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr h)])
    rw [max_eq_left hm]
    calc _ = -(11/4) * (N * (Real.sqrt z)^2) := by ring
         _ ≤ _ := by rw [hroot, hNz]; linarith
  · have hz₁ : 1 ≤ z := le_of_lt (lt_of_not_ge h)
    have hNu : N ≤ u := by rw [← hNz, le_mul_iff_one_le_right hN]; exact hz₁
    have hm : Real.sqrt z ≤ z := (Real.sqrt_le_iff).mpr ⟨hz.le, by
      nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz₁)]⟩
    refine ⟨1/4, by norm_num, le_rfl, ?_⟩
    change -(1/4 : ℝ) * (12 * max (Real.sqrt z) z * N) + _ ≤ _
    rw [max_eq_right hm]
    calc _ = -3*(N*z) + N/4 := by ring
         _ ≤ _ := by
           rw [hNz]; linarith
/-- Dimension-free two-sided concentration of the empirical variance of `n`
independent standard normal observations, with no tail hypothesis. -/
theorem centeredChiSquare_empirical_tail {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 1 ≤ u) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {g | 12 * max (Real.sqrt (u/n)) (u/n) < |centeredChiSquare g / n|} ≤
        ENNReal.ofReal (Real.exp (-u)) := by
  let μ := standardScalarRows n
  let b := 12 * max (Real.sqrt (u/n)) (u/n) * n
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨t, ht, ht₁, hbudget⟩ := exists_chiSquare_tilt hN (by linarith : 0 < u)
  have hcgPos := cgf_centeredChiSquare_le n (t := t) (by rwa [abs_of_pos ht])
  have hcgNeg := cgf_centeredChiSquare_le n (t := -t) (by rwa [abs_neg, abs_of_pos ht])
  have hpos : μ.real {g | b ≤ centeredChiSquare g} ≤ Real.exp (-2*u) := by
    refine (measure_ge_le_exp_cgf b ht.le (integrable_exp_centeredChiSquare n
      (by linarith))).trans ?_
    exact Real.exp_le_exp.mpr ((add_le_add_right hcgPos _).trans hbudget)
  have hneg : μ.real {g | centeredChiSquare g ≤ -b} ≤ Real.exp (-2*u) := by
    refine (measure_le_le_exp_cgf (-b) (neg_nonpos.mpr ht.le)
      (integrable_exp_centeredChiSquare n (by linarith))).trans ?_
    rw [neg_sq] at hcgNeg
    exact Real.exp_le_exp.mpr
      (by simp only [neg_neg, mul_neg, neg_mul] at *; linarith only [hcgNeg, hbudget])
  have hsub : {g : Fin n → ℝ | 12 * max (Real.sqrt (u/n)) (u/n) < |centeredChiSquare g / n|} ⊆
      {g | b ≤ centeredChiSquare g} ∪ {g | centeredChiSquare g ≤ -b} := by
    intro g hg
    change _ < |centeredChiSquare g / n| at hg
    rw [abs_div, abs_of_pos hN, lt_div_iff₀ hN, lt_abs] at hg
    exact hg.elim (fun h => Or.inl h.le) (fun h => Or.inr (le_of_lt
      (by change centeredChiSquare g < -b; change b < -centeredChiSquare g at h; linarith)))
  have he : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  calc μ.real _ ≤ _ := measureReal_mono hsub
       _ ≤ _ := measureReal_union_le _ _
       _ ≤ Real.exp (-2*u) + Real.exp (-2*u) := add_le_add hpos hneg
       _ = 2 * Real.exp (-2*u) := by ring
       _ ≤ Real.exp u * Real.exp (-2*u) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
       _ = _ := by
         rw [← Real.exp_add]; congr 1; ring
/-- The design with rows `gᵢ v`, which has population covariance `v vᵀ`. -/
def oneFactorDesign {n p : ℕ} (v : Fin p → ℝ) (g : Fin n → ℝ) : Design n p :=
  fun i => g i • WithLp.toLp 2 v

@[fun_prop] theorem continuous_oneFactorDesign {n p : ℕ} (v : Fin p → ℝ) :
    Continuous (oneFactorDesign (n := n) v) := by
  unfold oneFactorDesign; fun_prop

/-- The whole sample covariance deviation of a one-factor design is a scalar
multiple of the population outer product. -/
theorem sampleCovariance_oneFactorDesign_sub {n p : ℕ} (hn : 0 <
    n) (v : Fin p → ℝ) (g : Fin n → ℝ) :
    sampleCovariance (oneFactorDesign v g) - vecMulVec v v =
      (centeredChiSquare g / n) • vecMulVec v v := by
  have des : designMatrix (oneFactorDesign v g) = vecMulVec g v := by ext; rfl
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ)⁻¹ * (g ⬝ᵥ g) - 1 = centeredChiSquare g / n := by
    simp only [centeredChiSquare, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, dotProduct, sq]
    field_simp
  rw [sampleCovariance, des, transpose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    smul_smul, ← hc, sub_smul, one_smul]

/-- Independent scalar factors pushed along `v` have the actual product Gaussian
design law, including its degeneracy off the line spanned by `v`. -/
theorem oneFactorDesign_map {n p : ℕ} (k : Fin p) (v : Fin p → ℝ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (oneFactorDesign v) =
      gaussianRows n (vecMulVec v v) := by
  let e : Fin p → ℝ := Pi.single k 1
  let A := vecMulVec v e
  let coord : Design n p → Fin n → ℝ := fun X i => X i k
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hB : A * (1 : Covariance p) * Aᵀ = vecMulVec v v := by
    simp only [A, Matrix.mul_one, transpose_vecMulVec, vecMulVec_mul_vecMulVec, he, one_smul]
  have hrow : MeasurePreserving (fun x : Feature p =>
    x k) (multivariateGaussian 0 (1 : Covariance p))
      (gaussianReal 0 1) := by
    simpa using (measurePreserving_eval_multivariateGaussian (μ := (0 : Feature p)) (i := k)
      (PosSemidef.one : (1 : Covariance p).PosSemidef))
  have hcoord : MeasurePreserving coord (gaussianRows n (1 :
    Covariance p)) (standardScalarRows n) :=
    measurePreserving_pi _ _ fun _ => hrow
  have hcomp : oneFactorDesign v ∘ coord = transformRows (n := n) A := by
    funext X i
    apply WithLp.ofLp_injective
    rw [transformRows, ofLp_toEuclideanCLM, vecMulVec_mulVec]
    ext j
    simp [oneFactorDesign, coord, e, mul_comm]
  change (standardScalarRows n).map (oneFactorDesign v) = _
  rw [← hcoord.map_eq, Measure.map_map (continuous_oneFactorDesign
    v).measurable hcoord.measurable, hcomp,
    gaussianRows_map_transformRows n A PosSemidef.one, hB]

/-- The universal effective-rank tail specialized to **every Gaussian outer-product
covariance**, in every ambient dimension. It follows from the chi-square calculation. -/
theorem gaussianEffectiveRankTail_oneFactor {n p : ℕ} (hn : 0 < n) (v : Fin p → ℝ) :
    let B := vecMulVec v v
    CovarianceTailBound (gaussianRows n B) (fun X => ‖sampleCovariance X - B‖)
      (12 * ‖B‖) (B.trace / ‖B‖) n := by
  intro B u hu
  cases isEmpty_or_nonempty (Fin p) with
  | inl hi =>
    have he : {X : Design n p | covarianceThreshold (12 * ‖B‖) (B.trace /
      ‖B‖) n u < ‖sampleCovariance X - B‖} = ∅ := by
      ext X; simp [Subsingleton.elim B 0, Subsingleton.elim (sampleCovariance X) 0,
        covarianceThreshold]
    simp only [he, measure_empty, zero_le]
  | inr hi =>
    obtain ⟨k⟩ := hi
    have htr : 0 ≤ B.trace := by
      rw [show B = vecMulVec v v from rfl, trace_vecMulVec]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have hd := div_nonneg htr (norm_nonneg B)
    have hy : u / n ≤ (B.trace / ‖B‖ + u) / n :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hthreshold : (12 * max (Real.sqrt (u/n)) (u/n)) * ‖B‖ ≤ covarianceThreshold (12 *
      ‖B‖) (B.trace / ‖B‖) n u := by
      unfold covarianceThreshold
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (max_le_max (Real.sqrt_le_sqrt hy) hy) (by positivity)
    let E := {X : Design n p | covarianceThreshold (12 * ‖B‖) (B.trace /
      ‖B‖) n u < ‖sampleCovariance X - B‖}
    have hE : MeasurableSet E := measurableSet_lt measurable_const
      (continuous_sampleCovariance.sub continuous_const).norm.measurable
    change gaussianRows n B E ≤ _
    rw [← oneFactorDesign_map k v, Measure.map_apply (continuous_oneFactorDesign v).measurable hE]
    refine (measure_mono ?_).trans (centeredChiSquare_empirical_tail hn hu)
    intro g hg
    change _ < ‖sampleCovariance (oneFactorDesign v g) - B‖ at hg
    rw [sampleCovariance_oneFactorDesign_sub hn, norm_smul, Real.norm_eq_abs] at hg
    change _ < |centeredChiSquare g / n|
    by_contra! hle
    exact hg.not_ge ((mul_le_mul_of_nonneg_right hle (norm_nonneg B)).trans hthreshold)

/-- A fixed directional empirical covariance is the mean of the squared row scores. -/
theorem quadraticLoss_sampleCovariance_eq {n p : ℕ} (X : Design n p) (v : Feature p) :
    quadraticLoss (sampleCovariance X) v = (∑ i, predict (X i) v ^ 2) / n := by
  rw [quadraticLoss, sampleCovariance, smul_mulVec, dotProduct_smul,
    ← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [smul_eq_mul, div_eq_inv_mul, sq]
  rfl

/-- The centered covariance error along any fixed vector obeys a two-sided chi-square
tail with the exact directional population variance. The direction may have zero variance. -/
theorem gaussianRows_directional_covariance_tail {n p : ℕ} (hn : 0 < n) {B : Covariance p}
    (hB : B.PosSemidef) (v : Feature p) {u : ℝ} (hu : 1 ≤ u) :
    gaussianRows n B {X | quadraticLoss B v * (12 * max (Real.sqrt (u/n)) (u/n)) <
      |quadraticLoss (sampleCovariance X - B) v|} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  let q := quadraticLoss B v
  have hq : 0 ≤ q := quadraticLoss_nonneg hB v
  let score : Design n p → Fin n → ℝ := fun X i => predict (X i) v
  let scale : (Fin n → ℝ) → Fin n → ℝ := fun g i => Real.sqrt q * g i
  let μq : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 q.toNNReal
  have hscoreRow : MeasurePreserving (fun x : Feature p =>
    predict x v) (multivariateGaussian 0 B) (gaussianReal 0 q.toNNReal) :=
    ⟨measurable_predict_fixed v, (gaussianPredictionScore HasLaw.id hB v).map_eq⟩
  have hscaleRow : MeasurePreserving (Real.sqrt q * ·) (gaussianReal 0 1)
    (gaussianReal 0 q.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; apply NNReal.eq; exact (Real.sq_sqrt hq).trans (Real.coe_toNNReal _ hq).symm
  have hscore : MeasurePreserving score (gaussianRows n B) μq :=
    measurePreserving_pi _ _ fun _ => hscoreRow
  have hscale : MeasurePreserving scale (standardScalarRows n) μq :=
    measurePreserving_pi _ _ fun _ => hscaleRow
  let a := 12 * max (Real.sqrt (u/n)) (u/n)
  let E := {s : Fin n → ℝ | q*a < |(∑ i, s i ^ 2) / n - q|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  have hmap : {X : Design n p | q*a < |quadraticLoss (sampleCovariance X -
    B) v|} = score ⁻¹' E := by
    ext X
    have hl : quadraticLoss (sampleCovariance X - B) v =
      quadraticLoss (sampleCovariance X) v - q := by
      simp only [quadraticLoss, sub_mulVec, dotProduct_sub, q]
    simp only [Set.mem_ofPred_eq, hl, quadraticLoss_sampleCovariance_eq, Set.mem_preimage, score, E]
  change gaussianRows n B {X | q*a < |quadraticLoss (sampleCovariance X - B) v|} ≤ _
  rw [hmap, ← Measure.map_apply hscore.measurable hE, hscore.map_eq, ← hscale.map_eq,
    Measure.map_apply hscale.measurable hE]
  refine (measure_mono ?_).trans (centeredChiSquare_empirical_tail hn hu)
  intro g hg
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (∑ i, scale g i ^ 2) / n - q = q * (centeredChiSquare g/n) := by
    simp only [scale, mul_pow, Real.sq_sqrt hq, ← Finset.mul_sum, centeredChiSquare,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  change q*a < |(∑ i, scale g i ^ 2) / n - q| at hg
  rw [he, abs_mul, abs_of_nonneg hq] at hg
  exact lt_of_mul_lt_mul_left hg hq

end Papers.arxiv_2612_42617
