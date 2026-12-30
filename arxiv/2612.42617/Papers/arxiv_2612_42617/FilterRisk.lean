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

public import Papers.arxiv_2612_42617.MinimaxModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Covariance

/-! # Exact risk of design-dependent response-linear estimators

Disintegrating over the observed design permits unbounded filter coefficients:
the residual has finite second moments on almost every conditional law, and
the final averaging uses a nonnegative integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Use continuity of the extended norm on the space of real matrix entries. -/
noncomputable local instance : ContinuousENorm (Covariance n) :=
  inferInstanceAs (ContinuousENorm (Fin n → Fin n → ℝ))

private theorem quadraticLoss_expansion (Q : Covariance p) (a : Feature p) :
    quadraticLoss Q a = ∑ i, ∑ j, Q i j * (a i * a j) := by
  simp only [quadraticLoss, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Conditional quadratic risk for a centered response vector with an arbitrary
second moment matrix. The two indices of the moment are written in trace order. -/
theorem affineResidualRisk_secondMoment (ρ : Measure (Response n)) [IsProbabilityMeasure ρ]
    (hLp : ∀ i, MemLp (fun z : Response n => z i) 2 ρ)
    (hm : ∀ i, (∫ z, z i ∂ρ) = 0) (A : Matrix (Fin p) (Fin n) ℝ)
    (b : Feature p) (Q : Covariance p) :
    let C : Covariance n := fun i j => ∫ z, z i * z j ∂ρ
    let loss := fun z : Response n => quadraticLoss Q (b + WithLp.toLp 2 (A *ᵥ z))
    Integrable loss ρ ∧ (∫ z, loss z ∂ρ) = quadraticLoss Q b + (Q * (A * C * Aᵀ)).trace := by
  classical
  intro C loss
  let l (i : Fin p) (z : Response n) := ∑ j, A i j * z j
  let d (i : Fin p) (z : Response n) := b i + l i z
  have hl i : MemLp (l i) 2 ρ := memLp_finsetSum _ fun j _ => (hLp j).const_mul _
  have hd i : MemLp (d i) 2 ρ := (memLp_const _).add (hl i)
  have hlm i : (∫ z, l i z ∂ρ) = 0 := by
    unfold l
    rw [integral_finsetSum _ fun j _ => ((hLp j).const_mul _).integrable (by norm_num)]
    simp [integral_const_mul, hm]
  have hdm i : (∫ z, d i z ∂ρ) = b i := by
    unfold d
    rw [integral_add (integrable_const _) ((hl i).integrable (by norm_num)), hlm]
    simp
  have hprod (i k : Fin p) : (∫ z, d i z * d k z ∂ρ) = b i * b k + (A * C * Aᵀ) k i := by
    have hc : cov[d i, d k; ρ] = (A * C * Aᵀ) k i := by
      unfold d
      rw [covariance_const_add_left ((hl i).integrable (by norm_num)),
        covariance_const_add_right ((hl k).integrable (by norm_num))]
      change cov[fun z => ∑ j, A i j * z j, l k; ρ] = _
      rw [covariance_fun_sum_left (fun j => (hLp j).const_mul (A i j)) (hl k)]
      simp_rw [covariance_const_mul_left]
      apply Finset.sum_congr rfl
      intro j _
      change A i j * _ = (A * C) k j * A i j
      rw [mul_comm (A i j)]
      apply congrArg (· * A i j)
      unfold l
      rw [covariance_fun_sum_right (fun a => (hLp a).const_mul (A k a)) (hLp j)]
      apply Finset.sum_congr rfl
      intro a _
      rw [covariance_const_mul_right]
      simp [covariance, hm, C, mul_comm]
    rw [covariance_eq_sub (hd i) (hd k), hdm, hdm] at hc
    change (∫ z, d i z * d k z ∂ρ) - b i * b k = _ at hc
    linarith
  let t (i j : Fin p) (z : Response n) := Q i j * (d i z * d j z)
  have ht i j : Integrable (t i j) ρ := ((hd i).integrable_mul (hd j)).const_mul _
  have he : loss = fun z => ∑ i, ∑ j, t i j z := by
    funext z
    exact quadraticLoss_expansion Q _
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ht i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ht i j]
  simp_rw [integral_finsetSum _ fun j _ => ht _ j, t, integral_const_mul, hprod]
  simp only [quadraticLoss_expansion, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    mul_add, Finset.sum_add_distrib]

/-- Quadratic risk of an affine image of a centered isotropic residual. No
independence or Gaussianity of the residual coordinates is required. -/
theorem affineResidualRisk (ν : Measure (Response n)) [IsProbabilityMeasure ν] {v : ℝ}
    (hLp : ∀ i, MemLp (fun z : Response n => z i) 2 ν)
    (hMean : ∀ i, (∫ z, z i ∂ν) = 0)
    (hCov : ∀ i j, (∫ z, z i * z j ∂ν) = (v • (1 : Covariance n)) i j)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Feature p) (Q : Covariance p) :
    Integrable (fun z => quadraticLoss Q (b + WithLp.toLp 2 (A *ᵥ z))) ν ∧
      (∫ z, quadraticLoss Q (b + WithLp.toLp 2 (A *ᵥ z)) ∂ν) =
        quadraticLoss Q b + v * (Q * (A * Aᵀ)).trace := by
  obtain ⟨hi, hval⟩ := affineResidualRisk_secondMoment ν hLp hMean A b Q
  have hC : (fun i j => ∫ z : Response n, z i * z j ∂ν) = v • (1 : Covariance n) :=
    Matrix.ext hCov
  rw [hC] at hval
  exact ⟨hi, by simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul] using hval⟩

section GivenDesign

variable {Ω E : Type*} [MeasurableSpace Ω] [mE : MeasurableSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → E} {ξ : Ω → Response n} {v : ℝ}

/-- Coordinate second moments remain finite on almost every conditional response law. -/
theorem ae_memLp_response_condDistrib (hX : Measurable X) (hξ : Measurable ξ)
    (hLp : ∀ i, MemLp (fun s => ξ s i) 2 μ) :
    ∀ᵐ x ∂μ.map X, ∀ i, MemLp (fun z : Response n => z i) 2 (condDistrib ξ X μ x) := by
  let K := condDistrib ξ X μ
  have hInt (i : Fin n) : ∀ᵐ x ∂μ.map X, MemLp (fun z : Response n => z i) 2 (K x) := by
    have h : Integrable (fun z : Response n => z i ^ 2) (K ∘ₘ μ.map X) := by
      rw [condDistrib_comp_map hX.aemeasurable hξ.aemeasurable,
        integrable_map_measure ((measurable_pi_apply i).pow_const
          2).aestronglyMeasurable hξ.aemeasurable]
      exact (hLp i).integrable_sq
    filter_upwards [Measure.ae_integrable_of_integrable_comp h] with x hx
    exact (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2 hx
  exact ae_all_iff.2 hInt

/-- One design-null set works for every matrix, offset and loss matrix.
Consequently the coefficients can be selected after seeing the design. -/
theorem conditionalAffineResidualRisk (hX : Measurable X) (hξ : Measurable ξ)
    (hLp : ∀ i, MemLp (fun s => ξ s i) 2 μ)
    (hMean : CondCentered μ (mE.comap X) ξ)
    (hCov : condSecondMoment μ (mE.comap X) ξ =ᵐ[μ] fun _ => v • (1 : Covariance n)) :
    ∀ᵐ x ∂μ.map X, ∀ (A : Matrix (Fin p) (Fin n) ℝ) (b : Feature p) (Q : Covariance p),
      Integrable (fun z => quadraticLoss Q (b + WithLp.toLp 2 (A *ᵥ z)))
          (condDistrib ξ X μ x) ∧
      (∫ z, quadraticLoss Q (b + WithLp.toLp 2 (A *ᵥ z)) ∂condDistrib ξ X μ x) =
        quadraticLoss Q b + v * (Q * (A * Aᵀ)).trace := by
  let K := condDistrib ξ X μ
  have hMoment (f : Response n → ℝ) (hf : Measurable f) (hfi : Integrable (fun s => f (ξ s)) μ)
      (c : ℝ) (hc : μ[(fun s => f (ξ s)) | mE.comap X] =ᵐ[μ] fun _ => c) :
      ∀ᵐ x ∂μ.map X, (∫ z, f z ∂K x) = c := by
    apply (ae_map_iff hX.aemeasurable (measurableSet_eq_fun
      (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable measurable_const)).2
    exact (condExp_ae_eq_integral_condDistrib hX hξ.aemeasurable
      hf.stronglyMeasurable hfi).symm.trans hc
  have hm (i : Fin n) : ∀ᵐ x ∂μ.map X, (∫ z, z i ∂K x) = 0 :=
    hMoment _ (measurable_pi_apply i) ((hLp i).integrable (by norm_num)) 0 (hMean i)
  have hc (i j : Fin n) : ∀ᵐ x ∂μ.map X,
      (∫ z, z i * z j ∂K x) = (v • (1 : Covariance n)) i j := by
    apply hMoment _ ((measurable_pi_apply i).mul (measurable_pi_apply j))
      ((hLp i).integrable_mul (hLp j))
    filter_upwards [hCov] with s hs using congrArg (fun B : Covariance n => B i j) hs
  filter_upwards [ae_memLp_response_condDistrib hX hξ hLp, ae_all_iff.2 hm,
    ae_all_iff.2 (fun i => ae_all_iff.2 (hc i))] with x hi hm' hc'
  exact affineResidualRisk (K x) hi hm' hc'

/-- The global risk is an extended nonnegative integral over designs. The filter
and its offset need only be measurable, even if the learning risk is infinite. -/
theorem designDependentAffineRisk (hX : Measurable X) (hξ : Measurable ξ)
    (hLp : ∀ i, MemLp (fun s => ξ s i) 2 μ)
    (hMean : CondCentered μ (mE.comap X) ξ)
    (hCov : condSecondMoment μ (mE.comap X) ξ =ᵐ[μ] fun _ => v • (1 : Covariance n))
    {A : E → Matrix (Fin p) (Fin n) ℝ} (hA : Measurable A) {b : E → Feature p}
    (hb : Measurable b) {Q : Covariance p} (hQ : Q.PosSemidef) :
    (∫⁻ s, ENNReal.ofReal (quadraticLoss Q
        (b (X s) + WithLp.toLp 2 (A (X s) *ᵥ ξ s))) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (quadraticLoss Q (b x) + v * (Q * (A x * (A x)ᵀ)).trace) ∂μ.map X := by
  let loss (w : E × Response n) :=
    ENNReal.ofReal (quadraticLoss Q (b w.1 + WithLp.toLp 2 (A w.1 *ᵥ w.2)))
  have hLoss : Measurable loss := by
    unfold loss quadraticLoss Matrix.mulVec dotProduct
    fun_prop
  change (∫⁻ s, loss (X s, ξ s) ∂μ) = _
  rw [← lintegral_map hLoss (hX.prodMk hξ),
    ← compProd_map_condDistrib hX.aemeasurable hξ.aemeasurable, Measure.lintegral_compProd hLoss]
  apply lintegral_congr_ae
  filter_upwards [conditionalAffineResidualRisk (p := p) hX hξ hLp hMean hCov] with x hx
  obtain ⟨hi, he⟩ := hx (A x) (b x) Q
  unfold loss
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => quadraticLoss_nonneg hQ _), he]

end GivenDesign

/-- A response-linear rule may choose its matrix after observing the whole design. -/
def linearResponseFit (A : Design n p → Matrix (Fin p) (Fin n) ℝ)
    (s : ObservedTraining n p) : Feature p :=
  WithLp.toLp 2 (A s.1 *ᵥ s.2)

/-- Conditional mean error of the response-linear rule in coefficient space. -/
def linearResponseBias (A : Design n p → Matrix (Fin p) (Fin n) ℝ)
    (β : Feature p) (x : Design n p) : Feature p :=
  linearResponseFit A (x, fittedResponse β x) - β

theorem measurable_linearResponseFit {A : Design n p → Matrix (Fin p) (Fin n) ℝ}
    (hA : Measurable A) : Measurable (linearResponseFit A) := by
  unfold linearResponseFit Matrix.mulVec dotProduct
  fun_prop

theorem measurable_linearResponseBias {A : Design n p → Matrix (Fin p) (Fin n) ℝ}
    (hA : Measurable A) (β : Feature p) : Measurable (linearResponseBias A β) := by
  unfold linearResponseBias
  apply Measurable.sub _ measurable_const
  apply (measurable_linearResponseFit hA).comp
  fun_prop


private theorem linearResponseFit_add_residual (A : Design n p → Matrix (Fin p) (Fin n) ℝ)
    (β : Feature p) (x : Design n p) (z : Response n) :
    linearResponseFit A (x, fittedResponse β x + z) - β =
      linearResponseBias A β x + WithLp.toLp 2 (A x *ᵥ z) := by
  unfold linearResponseBias linearResponseFit
  rw [Matrix.mulVec_add, WithLp.toLp_add]
  abel

/-- At almost every observed design the conditional response law translates
the conditional residual law by the fitted response. -/
theorem condDistrib_response_eq_map_residual {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Design n p} {y ξ : Ω → Response n}
    (hX : Measurable X) (hy : Measurable y) (hξ : Measurable ξ)
    {β : Feature p} (hyEq : y =ᵐ[μ] fun s => fittedResponse β (X s) + ξ s) :
    ∀ᵐ x ∂μ.map X, condDistrib y X μ x =
      (condDistrib ξ X μ x).map (fun z => fittedResponse β x + z) := by
  let K := condDistrib ξ X μ
  let f := fun w : Design n p × Response n => fittedResponse β w.1 + w.2
  have hf : Measurable f := (measurable_fittedResponse β |>.comp measurable_fst).add measurable_snd
  let T := (Kernel.id ×ₖ K).map f
  have hT (x : Design n p) : T x = (K x).map (fun z => fittedResponse β x + z) := by
    rw [show T = (Kernel.id ×ₖ K).map f from rfl, Kernel.map_apply _ hf, Kernel.prod_apply,
      Kernel.id_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  let := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ K) hf
  have hpair : Measurable (fun w : Design n p × Response n =>
    (w.1, f w)) := measurable_fst.prodMk hf
  have hK : condDistrib y X μ =ᵐ[μ.map X] T := by
    apply condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hy.aemeasurable
    calc μ.map (fun s => (X s, y s))
      _ = μ.map (fun s => (X s, f (X s, ξ s))) := by
        apply Measure.map_congr
        filter_upwards [hyEq] with s hs using congrArg (fun z => (X s, z)) hs
      _ = ((μ.map X) ⊗ₘ K).map (fun w => (w.1, f w)) := by
        rw [compProd_map_condDistrib hX.aemeasurable hξ.aemeasurable,
          Measure.map_map hpair (hX.prodMk hξ)]
        rfl
      _ = μ.map X ⊗ₘ T := by
        ext s hs
        rw [Measure.map_apply hpair hs, Measure.compProd_apply (hpair hs),
          Measure.compProd_apply hs]
        congr 1
        funext x
        have hz : Measurable (fun z : Response n => fittedResponse β x + z) := by fun_prop
        rw [hT, Measure.map_apply hz (measurable_prodMk_left hs)]
        rfl
  exact hK.trans (ae_of_all _ hT)

/-- Conditional bias--variance identity for the actual response law.
The same full-measure set works simultaneously for every response matrix. -/
theorem conditionalLinearResponseRisk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Design n p} {y ξ : Ω → Response n}
    (hX : Measurable X) (hy : Measurable y) (hξ : Measurable ξ)
    {β : Feature p} (hyEq : y =ᵐ[μ] fun s => fittedResponse β (X s) + ξ s)
    (hLp : ∀ i, MemLp (fun s => ξ s i) 2 μ)
    (hMean : CondCentered μ (MeasurableSpace.comap X inferInstance) ξ) {v : ℝ}
    (hCov : condSecondMoment μ (MeasurableSpace.comap X inferInstance) ξ
      =ᵐ[μ] fun _ => v • (1 : Covariance n)) :
    ∀ᵐ x ∂μ.map X, ∀ (A : Design n p → Matrix (Fin p) (Fin n) ℝ) (Q : Covariance p),
      Integrable (fun t => quadraticLoss Q (linearResponseFit A (x, t) - β)) (condDistrib y X μ x) ∧
      (∫ t, quadraticLoss Q (linearResponseFit A (x, t) - β) ∂condDistrib y X μ x) =
        quadraticLoss Q (linearResponseBias A β x) + v * (Q * (A x * (A x)ᵀ)).trace := by
  filter_upwards [condDistrib_response_eq_map_residual hX hy hξ hyEq,
    conditionalAffineResidualRisk (p := p) hX hξ hLp hMean hCov] with x hx hz
  intro A Q
  have hfit : Measurable (fun t => linearResponseFit A (x,t)) :=
    (measurable_linearResponseFit (A := fun _ => A x) measurable_const).comp
      (measurable_const.prodMk measurable_id)
  have hQ : Measurable (quadraticLoss Q) := by
    unfold quadraticLoss Matrix.mulVec dotProduct
    fun_prop
  have hLoss : Measurable (fun t => quadraticLoss Q (linearResponseFit A (x,t) - β)) :=
    hQ.comp (hfit.sub measurable_const)
  have hshift : Measurable (fun z : Response n => fittedResponse β x + z) := by fun_prop
  rw [hx, integrable_map_measure hLoss.aestronglyMeasurable hshift.aemeasurable,
    integral_map hshift.aemeasurable hLoss.aestronglyMeasurable]
  simpa only [Function.comp_def, linearResponseFit_add_residual] using hz (A x)
    (linearResponseBias A β x) Q

/-- The observed-data version, for any experiment with the displayed exact
conditional moments. The training distribution only enters through its
observed design marginal after disintegration. -/
theorem linearResponseRisk_of_residual {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Design n p} {y ξ : Ω → Response n}
    (hX : Measurable X) (hy : Measurable y) (hξ : Measurable ξ)
    {β : Feature p} (hyEq : y =ᵐ[μ] fun s => fittedResponse β (X s) + ξ s)
    (hLp : ∀ i, MemLp (fun s => ξ s i) 2 μ)
    (hMean : CondCentered μ (MeasurableSpace.comap X inferInstance) ξ) {v : ℝ}
    (hCov : condSecondMoment μ (MeasurableSpace.comap X inferInstance) ξ
      =ᵐ[μ] fun _ => v • (1 : Covariance n))
    {A : Design n p → Matrix (Fin p) (Fin n) ℝ} (hA : Measurable A)
    {Q : Covariance p} (hQ : Q.PosSemidef) :
    (∫⁻ t, ENNReal.ofReal (quadraticLoss Q (linearResponseFit A t - β))
        ∂μ.map (fun s => (X s, y s))) =
      ∫⁻ x, ENNReal.ofReal (quadraticLoss Q (linearResponseBias A β x) +
        v * (Q * (A x * (A x)ᵀ)).trace) ∂μ.map X := by
  have hf := measurable_linearResponseFit hA
  have hloss : Measurable (fun t => ENNReal.ofReal (quadraticLoss Q
    (linearResponseFit A t - β))) := by
    unfold quadraticLoss Matrix.mulVec dotProduct
    fun_prop
  rw [lintegral_map hloss (hX.prodMk hy)]
  refine Eq.trans (lintegral_congr_ae ?_)
    (designDependentAffineRisk hX hξ hLp hMean hCov hA (measurable_linearResponseBias hA β) hQ)
  filter_upwards [hyEq] with s hs
  apply congrArg (fun a => ENNReal.ofReal (quadraticLoss Q a))
  rw [hs, linearResponseFit_add_residual]

private theorem trainingResponse_measurable (θ : Feature p) :
    Measurable (trainingResponse (n := n) θ) := by
  unfold trainingResponse predict dotProduct
  fun_prop

private theorem design_measurable : Measurable (trainingCovariates :
    LatentTraining n p → Design n p) :=
  trainingCovariates_measurable_latent.mono latentTrainingSigma_le le_rfl

private theorem residual_measurable (D : Covariance p) (c : ℝ≥0) (θ : Feature p) :
    Measurable (responseResidual (n := n) D c θ) :=
  (trainingResponse_measurable θ).sub ((measurable_fittedResponse _).comp design_measurable)

/-- The observed residual's exact moments under an admissible training law.
The original response variance may vanish. -/
theorem admissible_observedResidualMoments {μ : Measure (LatentTraining n p)} {D : Covariance p}
    {c σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hc : 0 < c)
    (hadm : AdmissibleTraining μ D c σ₀sq) (θ : Feature p) :
    (∀ i, MemLp (fun s => responseResidual D c θ s i) 2 μ) ∧
      CondCentered μ (observedTrainingSigma n p) (responseResidual D c θ) ∧
      (condSecondMoment μ (observedTrainingSigma n p) (responseResidual D c θ)
        =ᵐ[μ] fun _ => ((σ₀sq : ℝ) + measurementLoss D c θ) • (1 : Covariance n)) := by
  let := hadm.probability
  obtain ⟨hLp, hm, hmat⟩ := observedResponseMoments hD hc hadm.design hadm.centered θ
  have hcst := (condExp_congr_ae (m := observedTrainingSigma n p) hadm.covariance).trans
    (Filter.EventuallyEq.of_eq (condExp_const (design_measurable (n := n) (p :=
      p)).comap_le ((σ₀sq : ℝ) • (1 : Covariance n))))
  have hcov : condSecondMoment μ (observedTrainingSigma n p) (responseResidual D c θ)
      =ᵐ[μ] fun _ => ((σ₀sq : ℝ) + measurementLoss D c θ) • (1 : Covariance n) := by
    filter_upwards [hmat, hcst] with s hs he
    simpa [he, add_smul, add_comm] using hs
  exact ⟨hLp, hm, hcov⟩

/-- The conditional bias and trace variance under the actual observed
response law. The filter can depend arbitrarily on the fixed design. -/
theorem observedConditionalLinearResponseRisk {μ : Measure (LatentTraining n p)}
    [IsProbabilityMeasure μ] {D : Covariance p} {c σ₀sq : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) (hadm : AdmissibleTraining μ D c σ₀sq) (θ : Feature p) :
    ∀ᵐ x ∂gaussianRows n (observedCovariance D c),
      ∀ A : Design n p → Matrix (Fin p) (Fin n) ℝ,
        (∫ t, quadraticLoss (observedCovariance D c) (linearResponseFit A (x,t) -
          predictiveCoefficient D c θ) ∂condDistrib (trainingResponse θ) trainingCovariates μ x) =
        quadraticLoss (observedCovariance D c) (linearResponseBias A
          (predictiveCoefficient D c θ) x) +
          ((σ₀sq : ℝ) + measurementLoss D c θ) *
            (observedCovariance D c * (A x * (A x)ᵀ)).trace := by
  obtain ⟨hLp, hm, hcov⟩ := admissible_observedResidualMoments hD hc hadm θ
  obtain ⟨hlaw, _, _, _⟩ := gaussianRemainder_training n p μ D c θ inferInstance hD hc hadm.design
  rw [← hlaw.map_eq]
  have hy := ae_of_all μ fun s => funext (trainingResponse_eq_predict_add_residual D c θ s)
  filter_upwards [conditionalLinearResponseRisk design_measurable (trainingResponse_measurable θ)
    (residual_measurable D c θ) hy hLp hm hcov] with x hx using fun A =>
      (hx A (observedCovariance D c)).2

/-- Exact learning risk in the positive measurement-variance model for every
admissible response law and every measurable response-linear estimator. -/
theorem observedLinearResponseRisk {μ : Measure (LatentTraining n p)} {D : Covariance p}
    {c σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hc : 0 < c)
    (hadm : AdmissibleTraining μ D c σ₀sq) (θ : Feature p)
    {A : Design n p → Matrix (Fin p) (Fin n) ℝ} (hA : Measurable A) :
    learningRisk (observedTrainingLaw μ θ) D c θ (linearResponseFit A) =
      ∫⁻ x, ENNReal.ofReal (quadraticLoss (observedCovariance D c)
        (linearResponseBias A (predictiveCoefficient D c θ) x) +
        ((σ₀sq : ℝ) + measurementLoss D c θ) *
          (observedCovariance D c * (A x *
            (A x)ᵀ)).trace) ∂gaussianRows n (observedCovariance D c) := by
  let := hadm.probability
  obtain ⟨hLp, hm, hcov⟩ := admissible_observedResidualMoments hD hc hadm θ
  obtain ⟨hlaw, _, _, _⟩ := gaussianRemainder_training n p μ D c θ inferInstance hD hc hadm.design
  rw [← hlaw.map_eq]
  apply linearResponseRisk_of_residual design_measurable (trainingResponse_measurable θ)
    (residual_measurable D c θ) _ hLp hm hcov hA
    (observedCovariance_posDef hD hc).posSemidef
  exact ae_of_all _ fun s => funext (trainingResponse_eq_predict_add_residual D c θ s)

/-- At zero measurement variance the same trace formula uses the clean signal
as the coefficient representative, including for a singular clean covariance. -/
theorem noiselessLinearResponseRisk {μ : Measure (LatentTraining n p)} {D : Covariance p}
    {σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hadm : AdmissibleTraining μ D 0 σ₀sq) (θ : Feature p)
    {A : Design n p → Matrix (Fin p) (Fin n) ℝ} (hA : Measurable A) :
    modelLearningRisk (observedTrainingLaw μ θ) D 0 θ (linearResponseFit A) =
      ∫⁻ x, ENNReal.ofReal (quadraticLoss D (linearResponseBias A θ x) +
        (σ₀sq : ℝ) * (D * (A x * (A x)ᵀ)).trace) ∂gaussianRows n D := by
  let := hadm.probability
  have hx : Measurable (trainingCovariates : LatentTraining n p → Design n p) :=
    trainingCovariates_measurable_latent.mono latentTrainingSigma_le le_rfl
  have hc := trainingCovariates_eq_clean_noiseless hadm.design
  have hlaw : HasLaw trainingCovariates (gaussianRows n D) μ :=
    (measurePreserving_fst.hasLaw.fun_comp hadm.design).congr hc
  let e : LatentTraining n p → Response n := Prod.snd
  have hm : CondCentered μ (observedTrainingSigma n p) e := fun i =>
    condExp_zero_of_tower observedTrainingSigma_le_latent latentTrainingSigma_le (hadm.centered.2 i)
  have hentry (i j : Fin n) : μ[(fun t => e t i * e t j) | observedTrainingSigma n p] =ᵐ[μ]
      fun _ => ((σ₀sq : ℝ) • (1 : Covariance n)) i j := by
    have hlatent : μ[(fun t => e t i * e t j) | latentTrainingSigma n p] =ᵐ[μ]
        fun _ => ((σ₀sq : ℝ) • (1 : Covariance n)) i j := by
      filter_upwards [hadm.covariance] with s hs using congrArg (fun M : Covariance n => M i j) hs
    exact (condExp_condExp_of_le observedTrainingSigma_le_latent latentTrainingSigma_le).symm.trans
      ((condExp_congr_ae hlatent).trans (Filter.EventuallyEq.of_eq (condExp_const hx.comap_le _)))
  have hcov : condSecondMoment μ (observedTrainingSigma n p) e =ᵐ[μ]
      fun _ => (σ₀sq : ℝ) • (1 : Covariance n) := by
    filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (hentry i))] with s hs
    exact Matrix.ext hs
  simp only [modelLearningRisk]
  rw [← hlaw.map_eq]
  apply linearResponseRisk_of_residual hx (trainingResponse_measurable θ) measurable_snd _
    hadm.centered.1 hm hcov hA hD
  filter_upwards [hc] with s hs
  rw [hs]
  rfl

end Papers.arxiv_2612_42617
