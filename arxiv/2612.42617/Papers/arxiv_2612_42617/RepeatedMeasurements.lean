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

public import Papers.arxiv_2612_42617.MeasurementStatements
import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Repeated measurements of one latent vector -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {p m : ℕ}

/-- Average over the repeated measurements of one individual. -/
noncomputable def featureAverage (v : Fin m → Feature p) : Feature p :=
  (m : ℝ)⁻¹ • ∑ i, v i

theorem featureAverage_add_shared (hm : 0 < m) (z : Feature p) (v : Fin m → Feature p) :
    featureAverage (fun i => z + v i) = z + featureAverage v := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [featureAverage, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul,
    inv_mul_cancel₀ hm', one_smul, featureAverage]

private theorem isotropic_charFun (c : ℝ≥0) (t : Feature p) :
    charFun (multivariateGaussian (0 : Feature p) (isotropicCovariance p c)) t =
      Complex.exp (-((c : ℝ) : ℂ) * (t.ofLp ⬝ᵥ t.ofLp : ℝ) / 2) := by
  have hc : (isotropicCovariance p c).PosSemidef :=
    (PosSemidef.one : (1 : Covariance p).PosSemidef).smul c.val_nonneg
  rw [charFun_multivariateGaussian hc, inner_zero_right, isotropicCovariance, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul]
  push_cast
  congr 1
  ring

/-- Independent centered Gaussian errors with per-coordinate variance v have
an average with per-coordinate variance v / m. This includes zero variance. -/
theorem featureAverage_isotropicGaussian (hm : 0 < m) {v : ℝ≥0}
    {u : Fin m → Ω → Feature p} (hu : ∀ i, HasLaw (u i)
      (multivariateGaussian 0 (isotropicCovariance p v)) P) (hi : iIndepFun u P) :
    HasLaw (fun ω => featureAverage (fun i => u i ω))
      (multivariateGaussian 0 (isotropicCovariance p (v / m))) P := by
  have hmeas (i) := (hu i).aemeasurable
  have hs : AEMeasurable (fun ω => ∑ i, u i ω) P :=
    Finset.aemeasurable_fun_sum _ (fun i _ => hmeas i)
  refine ⟨?_, ?_⟩
  · unfold featureAverage
    exact hs.const_smul (m : ℝ)⁻¹
  apply Measure.ext_of_charFun
  funext t
  unfold featureAverage
  rw [charFun_map_smul_comp hs, hi.charFun_map_fun_sum_eq_prod hmeas, Finset.prod_apply]
  simp_rw [fun i => (hu i).map_eq, isotropic_charFun]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_natCast_mul,
    WithLp.ofLp_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

/-- The independence assumption concerns the entire error vector and the latent
feature. No distributional assumption on the feature is needed here. -/
theorem repeated_measurement_model (hm : 0 < m) (ω₀ : ℝ≥0)
    {z : Ω → Feature p} {u : Fin m → Ω → Feature p}
    (hu : ∀ i, HasLaw (u i) (multivariateGaussian 0 (isotropicCovariance p (ω₀ ^ 2))) P)
    (hi : iIndepFun u P) (hz : IndepFun z (fun ω i => u i ω) P) :
    let ubar := fun ω => featureAverage (fun i => u i ω)
    (∀ ω, featureAverage (fun i => z ω + u i ω) = z ω + ubar ω) ∧
    HasLaw ubar (multivariateGaussian 0 (isotropicCovariance p (ω₀^2 / m))) P ∧
    IndepFun z ubar P := by
  refine ⟨fun ω => featureAverage_add_shared hm (z ω) _,
    featureAverage_isotropicGaussian hm hu hi, ?_⟩
  have hmeas : Measurable (featureAverage (p := p) (m := m)) := by
    unfold featureAverage
    fun_prop
  exact hz.comp measurable_id hmeas

theorem repeated_measurement_variance_tendsto (ω₀ : ℝ≥0) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => ((ω₀^2 / k n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
  exact (tendsto_const_div_atTop_nhds_zero_nat ((ω₀ : ℝ)^2)).comp hk

end Papers.arxiv_2612_42617
