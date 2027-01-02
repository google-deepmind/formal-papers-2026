/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorCouplingNorm
public import Papers.arxiv_2612_50207.GaussianSampleCovariance
public import Papers.arxiv_2612_50207.SphericalExteriorLimit
public import Papers.arxiv_2612_50207.PosteriorGaussianInnovations
import Mathlib.Tactic

/-! # A common high-probability bound on the Gaussian posterior coupling -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

/-- The joint covariance has operator norm at most two for every pair of unit directions. -/
theorem covariance_norm_le_two {p q : ℕ}
    (u : EuclideanSpace ℝ (Fin (p+1))) (v : EuclideanSpace ℝ (Fin (q+1))) {ρ : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hρ : |ρ| ≤ 1) : ‖covariance ρ u v‖ ≤ 2 := by
  let S := covariance ρ u v
  have hs : S.PosSemidef := posterior_spherical_covariance_posSemidef u v ρ hu hv hρ
  have hb : covariance (-ρ) u v = (2:ℝ) • 1 - S := by
    ext (i|i) (j|j) <;> simp [S, covariance, fromBlocks, Matrix.one_apply, smul_eq_mul]
      <;> split_ifs <;> ring
  have hcov := posterior_spherical_covariance_posSemidef u v (-ρ) hu hv (by rwa [abs_neg])
  rw [hb] at hcov
  let h := hs.isHermitian
  have he i := hcov.dotProduct_mulVec_nonneg (h.eigenvectorBasis i)
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    h.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dot_self_eq_normSq,
    WithLp.toLp_ofLp, OrthonormalBasis.norm_eq_one, one_pow, mul_one, sub_nonneg] at he
  calc
    ‖S‖ = ‖diagonal h.eigenvalues‖ := by
      conv_lhs => rw [h.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
        ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    _ ≤ _ := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hs.eigenvalues_nonneg i)] using he i

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- A single bound for the rotated posterior coupling works with known means and
sample centering. The proof uses the joint sample covariance at the original divisor. -/
theorem gaussian_posterior_coupling_bound (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    (B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ)
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) :
    ∃ C > (0 : ℝ), ∀ c, Tendsto (fun n ↦ P n {ω | C <
      ‖(sphericalPosteriorSignalBlocks n (p n) (q n) ρ
        (fun i ↦ WithLp.toLp 2 (ccaAnalysisRows (R n) (μ n) c ω i))
        (B.rotation n)).toBlocks₁₂‖}) atTop (𝓝 0) := by
  let D := g+k+1
  have hD : 0 < D := by dsimp [D]; positivity
  let H := (gaussianDesignBound D 2)^2
  let C := D + (1-ρ^2)⁻¹ * (2*ρ^2+ρ) * H
  have hr : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have hC : 0 < C := by dsimp [C, H]; positivity
  refine ⟨C,hC,?_⟩
  intro c
  let V n i (ω : Ω n) := R n i ω - μ n
  have hV n := (hi n).comp (fun _ z ↦ z - μ n) (fun _ ↦ by fun_prop)
  have hL n i : HasLaw (V n i) (multivariateGaussian 0 (covariance ρ (u n) (v n))) (P n) :=
    (gaussian_shift_to_zero (μ n) _).fun_comp_hasLaw (hl n i)
  have hρa : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact hρ₁.le
  have hsum := (hp.add hq).add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  rw [add_zero] at hsum
  have hd := hsum.eventually_lt_const (show g+k < D by dsimp [D]; linarith)
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with n hdim hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change (p n : ℝ)/n + (q n : ℝ)/n + 2/n < D at hdim
  rw [← add_div, ← add_div, div_lt_iff₀ hn'] at hdim
  have hj : (Fintype.card (J n) : ℝ) ≤ D*n := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    linarith
  have hx : (((p n+1 : ℕ) : ℝ)/n) ≤ D := by
    rw [div_le_iff₀ hn', Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (q n)]
  have hy : (((q n+1 : ℕ) : ℝ)/n) ≤ D := by
    rw [div_le_iff₀ hn', Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (p n)]
  have ht := gaussian_sampleCovariance_tail
    (posterior_spherical_covariance_posSemidef (u n) (v n) ρ (hu n) (hv n) hρa)
    hn (V n) (hV n) (hL n) hD.le hj (covariance_norm_le_two (u n) (v n) (hu n) (hv n) hρa)
  apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ht
  intro ω hbad
  change H < ‖empiricalGram (rowData (V n) ω)‖ ∨ H < ‖empiricalGram (sampleCenter n * rowData (V n) ω)‖
  by_contra! hgood
  have hgram : ‖empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)‖ ≤ H := by
    cases c with
    | false => exact hgood.1
    | true =>
      change ‖empiricalGram (sampleCenter n * rowData (R n) ω)‖ ≤ H
      have hshift : rowData (R n) ω = Matrix.of (fun i j ↦ rowData (V n) ω i j + μ n j) := by
        ext i j
        change R n i ω j = (R n i ω j - μ n j) + μ n j
        abel
      rw [hshift, sampleCenter_add_mean hn]
      exact hgood.2
  exact (not_lt_of_ge (posterior_coupling_norm_le (ccaAnalysisRows (R n) (μ n) c ω)
    (B.rotation n) (B.orthogonal n) hρ hρ₁ hx hy hgram)) hbad

end Papers.arxiv_2612_50207.SphericalDesign
