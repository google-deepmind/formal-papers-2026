/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedTraceGaussian
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # Posterior radial errors for the two centering conventions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology

local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)
local notation "S[" d "]" => empiricalGram (fun i ↦ WithLp.ofLp (d i))

/-- The posterior on the signal directions given either the raw rows or their centered residuals. -/
noncomputable def sphericalOverlapPosterior (c : Bool) (n p q : ℕ) (ρ : ℝ) :
    SphericalSample n p q → Measure (SphericalParameters p q) :=
  match c, n with
  | false, k => fun d ↦ (J[k,p,q,ρ]).condKernel d
  | true, 0 => fun d ↦ (J[0,p,q,ρ]).condKernel d
  | true, m+1 => fun d ↦ (sphericalCenteredJointLaw m p q ρ).condKernel
      (sphericalAnalysisSample true d)

instance (c : Bool) (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q) :
    IsProbabilityMeasure (sphericalOverlapPosterior c n p q ρ d) := by
  cases c <;> cases n <;> simp only [sphericalOverlapPosterior] <;> infer_instance

private noncomputable abbrev radial (c : Bool) (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q) :=
  posteriorRadialMeanNorm (sphericalOverlapPosterior c n p q ρ d)
    S[sphericalAnalysisSample c d] ρ

private theorem radial_nonneg (c : Bool) (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q) :
    0 ≤ radial c n p q ρ d := integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- For known means the Gaussian second moments bound the posterior radial error in probability. -/
private theorem known_radial (p q : ℕ → ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
      (fun n ↦ radial false n (p n) (q n) ρ) := by
  let b := fun n : ℕ ↦ Real.sqrt (2 * (ρ^2 / (n * (1-ρ^2))))
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (2 * (ρ^2 / (1-ρ^2)))
    have he (n : ℕ) : 2 * (ρ^2 / ((n:ℝ) * (1-ρ^2))) = (2*(ρ^2/(1-ρ^2)))/(n:ℝ) := by
      simp only [div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc]
    simpa only [b, he, Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0:ℝ)).comp h
  intro t ht
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top _ _)).mp
  have hu := hb.div_const t
  rw [zero_div] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) _
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨hi, hav⟩ := spherical_mean_posterior_radial_error_le n (p n) (q n) ρ hn hρ
  let D := radial false n (p n) (q n) ρ
  have he : ∀ d, D d = posteriorRadialMeanNorm ((J[n,p n,q n,ρ]).condKernel d) S[d] ρ := by
    intro d
    simp only [D,radial,sphericalOverlapPosterior,sphericalAnalysisSample_false]
  have hD : Integrable D (sphericalDataLaw n (p n) (q n) ρ) := by
    simpa only [funext he, posteriorRadialMeanNorm, sphericalDataLaw] using hi
  have hav' : (∫ d, D d ∂sphericalDataLaw n (p n) (q n) ρ) ≤ b n := by
    simpa only [funext he, posteriorRadialMeanNorm, sphericalDataLaw, b] using hav
  have hM := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (radial_nonneg false n (p n) (q n) ρ)) hD t
  apply (le_div_iff₀ ht).2
  simpa only [measureReal_def, abs_of_nonneg (radial_nonneg false n (p n) (q n) ρ _),
    mul_comm t] using hM.trans hav'

private theorem radial_mean_smul {p q : ℕ} (μ : Measure (SphericalParameters p q))
    (S : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ)
    (ρ k : ℝ) (hk : 0 ≤ k) :
    posteriorRadialMeanNorm μ (k • S) ρ = k * posteriorRadialMeanNorm μ S ρ := by
  have hx (u : EuclideanSpace ℝ (Fin (p+1))) (v : EuclideanSpace ℝ (Fin (q+1))) :
      posteriorRadialX (k • S) ρ u v = k * posteriorRadialX S ρ u v := by
    simp only [posteriorRadialX, show (k • S).toBlocks₁₂ = k • S.toBlocks₁₂ from rfl,
      show (k • S).toBlocks₁₁ = k • S.toBlocks₁₁ from rfl,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hy (u : EuclideanSpace ℝ (Fin (p+1))) (v : EuclideanSpace ℝ (Fin (q+1))) :
      posteriorRadialY (k • S) ρ u v = k * posteriorRadialY S ρ u v := by
    simp only [posteriorRadialY, show (k • S).toBlocks₂₁ = k • S.toBlocks₂₁ from rfl,
      show (k • S).toBlocks₂₂ = k • S.toBlocks₂₂ from rfl,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  unfold posteriorRadialMeanNorm
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ ↦ ?_
  dsimp only
  rw [hx,hy,mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq hk]

/-- The original divisor gives a factor m/(m+1) relative to the independent contrasts. -/
theorem IsCenteringContrast.posterior_radial_mean_centered {m p q : ℕ}
    {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (hm : 0 < m) :
    ∀ᵐ d ∂sphericalDataLaw (m+1) p q ρ,
      posteriorRadialMeanNorm (sphericalOverlapPosterior true (m+1) p q ρ d)
        S[sphericalAnalysisSample true d] ρ =
      ((m:ℝ)/(m+1:ℕ)) *
        posteriorRadialMeanNorm (sphericalOverlapPosterior false m p q ρ (contrastRows O d))
          S[contrastRows O d] ρ := by
  filter_upwards [hO.spherical_centered_condKernel_ae (p := p) (q := q) hρ] with d hd
  have he : S[sphericalAnalysisSample true d] =
      ((m:ℝ)/(m+1:ℕ)) • S[contrastRows O d] := hO.empiricalGram_eq hm (fun i ↦ (d i).ofLp)
  simp only [sphericalOverlapPosterior,hd,he]
  exact radial_mean_smul _ _ _ _ (by positivity)

/-- Gaussian radial errors vanish under both posterior laws, with the original divisor n. -/
theorem spherical_posterior_radial_tendsToZero (p q : ℕ → ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (c : Bool) :
    TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
      (fun n d ↦ posteriorRadialMeanNorm (sphericalOverlapPosterior c n (p n) (q n) ρ d)
        S[sphericalAnalysisSample c d] ρ) := by
  cases c with
  | false => exact known_radial p q hρ
  | true =>
    intro ε hε
    apply (tendsto_add_atTop_iff_nat 1).1
    have h := known_radial (fun m ↦ p (m+1)) (fun m ↦ q (m+1)) hρ ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ zero_le) _
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    obtain ⟨O,hO⟩ := exists_centeringContrast m
    let u := p (m+1)
    let v := q (m+1)
    have hT := hO.spherical_data_contrasts (p := u) (q := v) hρ.le
    let E := {d | ε ≤ |radial false m u v ρ d|}
    apply le_trans _ (hT.measure_preimage_le E)
    apply measure_mono_ae
    filter_upwards [hO.posterior_radial_mean_centered (p := u) (q := v) hρ.le hm] with d hd
    intro hbad
    change ε ≤ |radial true (m+1) u v ρ d| at hbad
    change ε ≤ |radial false m u v ρ (contrastRows O d)|
    have he : radial true (m+1) u v ρ d = ((m:ℝ)/(m+1:ℕ)) * radial false m u v ρ (contrastRows O d) := by
      simpa only [radial,sphericalAnalysisSample_false] using (show _ = _ from hd)
    rw [he, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)/(m+1:ℕ))] at hbad
    apply hbad.trans
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).2 (by simp))
end Papers.arxiv_2612_50207
