/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianPosteriorCoupling
public import Papers.arxiv_2612_50207.GaussianPosteriorResidualLimit
import Mathlib.Tactic

/-! # The joint sample Gram matrix under the spherical prior -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory Filter Metric SphericalDesign
open scoped Topology Matrix.Norms.L2Operator MatrixOrder

/-- Conditionally on the two directions, the rows have a Gaussian covariance with
norm at most two. Integrating the same tail bound over the prior gives this bound
for the observed sample. -/
theorem spherical_prior_gram_norm_tail (n p q : ℕ) {ρ D : ℝ} (hρ : |ρ| ≤ 1)
    (hn : 0 < n) (hD : 0 ≤ D)
    (hdim : (Fintype.card (Fin (p+1) ⊕ Fin (q+1)) : ℝ) ≤ D*n) :
    sphericalDataLaw n p q ρ {d | (gaussianDesignBound D 2)^2 <
      ‖empiricalGram (fun i ↦ (d i).ofLp)‖} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  let S := fun d : SphericalSample n p q ↦ empiricalGram (fun i ↦ (d i).ofLp)
  let E := {d | (gaussianDesignBound D 2)^2 < ‖S d‖}
  have hS : Continuous S := by
    apply continuous_matrix
    intro a b
    change Continuous (fun d : SphericalSample n p q ↦ (n : ℝ)⁻¹ * ∑ i, d i a * d i b)
    fun_prop
  have hE : MeasurableSet E := measurableSet_lt measurable_const hS.norm.measurable
  change sphericalDataLaw n p q ρ E ≤ _
  rw [sphericalDataLaw, dataParameterLaw, Measure.fst_map_swap, Measure.snd_apply hE,
    Measure.compProd_apply (measurable_snd hE)]
  change (∫⁻ θ, sphericalSamplingKernel n p q ρ θ E ∂sphericalDirectionPrior p q) ≤ _
  calc
    _ ≤ ∫⁻ _ : SphericalParameters p q, ENNReal.ofReal (Real.exp (-(n : ℝ)))
        ∂sphericalDirectionPrior p q := by
      apply lintegral_mono
      intro θ
      let P := sphericalSamplingKernel n p q ρ θ
      let R (i : Fin n) (d : SphericalSample n p q) := d i
      have hu := mem_sphere_zero_iff_norm.mp θ.1.property
      have hv := mem_sphere_zero_iff_norm.mp θ.2.property
      obtain ⟨hi, hl⟩ := sphericalSamplingKernel_rows n p q ρ θ
      have htail := gaussian_sampleCovariance_tail
        (posterior_spherical_covariance_posSemidef θ.1.val θ.2.val ρ hu hv hρ)
        hn R hi hl hD hdim (covariance_norm_le_two θ.1.val θ.2.val hu hv hρ)
      have hreal : P.real E ≤ Real.exp (-(n : ℝ)) := by
        apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) htail
        intro d hd
        exact Or.inl hd
      change P E ≤ _
      rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
      exact ENNReal.ofReal_le_ofReal hreal
    _ = _ := by simp

/-- In proportional dimensions, one fixed positive constant bounds the joint
sample Gram norm with probability tending to one under the spherical prior. -/
theorem spherical_prior_gram_norm_bound (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : |ρ| ≤ 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) :
    ∃ C > (0 : ℝ), Tendsto (fun n ↦ sphericalDataLaw n (p n) (q n) ρ
      {d | C < ‖empiricalGram (fun i ↦ (d i).ofLp)‖}) atTop (𝓝 0) := by
  let D := g+k+1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(gaussianDesignBound D 2)^2, by unfold gaussianDesignBound; positivity, ?_⟩
  have hsum := (hp.add hq).add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  rw [add_zero] at hsum
  have hd := hsum.eventually_lt_const (show g+k < D by dsimp [D]; linarith)
  have hx : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have he := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hx
  rw [ENNReal.ofReal_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hd,eventually_gt_atTop (0 : ℕ)] with n hdim hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change (p n : ℝ)/n + (q n : ℝ)/n + 2/n < D at hdim
  rw [← add_div, ← add_div, div_lt_iff₀ hn'] at hdim
  have hj : (Fintype.card (Fin (p n+1) ⊕ Fin (q n+1)) : ℝ) ≤ D*n := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    linarith
  exact spherical_prior_gram_norm_tail n (p n) (q n) hρ hn hD.le hj

end Papers.arxiv_2612_50207
