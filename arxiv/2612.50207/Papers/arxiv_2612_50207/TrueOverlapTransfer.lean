/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorOverlapMoments
public import Papers.arxiv_2612_50207.GaussianExpectedOracleRegret
import Mathlib.Tactic

/-! # Comparing the two squared overlaps at the unshifted oracle penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp NormedSpace MeasureTheory Set
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

/-- Squared overlaps of the two separately normalized oracle coefficients. -/
noncomputable def sphericalOracleSquaredOverlaps (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) (θ : SphericalParameters p q) : ℝ × ℝ :=
  let v := sphericalOracleDirection n p q ρ d
  (⟪normalize (toLp 2 (v ∘ Sum.inl)),θ.1.val⟫^2,
   ⟪normalize (toLp 2 (v ∘ Sum.inr)),θ.2.val⟫^2)

/-- Measurability in both observations and true population directions. -/
theorem measurable_sphericalOracleSquaredOverlaps (n p q : ℕ) (ρ : ℝ) :
    Measurable (Function.uncurry (sphericalOracleSquaredOverlaps n p q ρ)) := by
  have hS : Continuous (fun d : SphericalSample n p q ↦ empiricalGram (fun i ↦ (d i).ofLp)) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun d : SphericalSample n p q ↦ (n : ℝ)⁻¹ * ∑ k, d k a * d k b)
    fun_prop
  let v := sphericalOracleDirection n p q ρ
  have hv : Measurable v := (measurable_selectedRidgeDirection _ _ _).comp hS.measurable
  have block {j : ℕ} (f : Fin j → Fin (p+1) ⊕ Fin (q+1)) :
      Measurable (fun d ↦ normalize (toLp 2 (v d ∘ f))) := by
    have h : Measurable (fun d ↦ toLp 2 (v d ∘ f)) :=
      (MeasurableEquiv.toLp 2 (Fin j → ℝ)).measurable.comp
        (.of_eval fun i ↦ (measurable_pi_apply (f i)).comp hv)
    exact h.norm.inv.smul h
  let a := fun d ↦ normalize (toLp 2 (v d ∘ Sum.inl))
  let b := fun d ↦ normalize (toLp 2 (v d ∘ Sum.inr))
  have ha : Measurable a := block _
  have hb : Measurable b := block _
  change Measurable (fun z : SphericalSample n p q × SphericalParameters p q ↦
    (⟪a z.1,z.2.1.val⟫^2,⟪b z.1,z.2.2.val⟫^2))
  fun_prop

/-- The two squared overlaps lie in the unit interval, including when a block vanishes. -/
theorem sphericalOracleSquaredOverlaps_mem_unit (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) (θ : SphericalParameters p q) :
    (sphericalOracleSquaredOverlaps n p q ρ d θ).1 ∈ Icc (0 : ℝ) 1 ∧
    (sphericalOracleSquaredOverlaps n p q ρ d θ).2 ∈ Icc (0 : ℝ) 1 := by
  have unit {j : ℕ} (a u : EuclideanSpace ℝ (Fin j)) (hu : ‖u‖ = 1) :
      ⟪normalize a,u⟫^2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sq_nonneg _,(sq_le_one_iff_abs_le_one _).2 ?_⟩
    by_cases hz : a = 0
    · simp [hz]
    · simpa only [norm_normalize hz,hu,one_mul] using abs_real_inner_le_norm (normalize a) u
  let v := sphericalOracleDirection n p q ρ d
  exact ⟨unit (toLp 2 (v ∘ Sum.inl)) θ.1.val (mem_sphere_zero_iff_norm.mp θ.1.property),
    unit (toLp 2 (v ∘ Sum.inr)) θ.2.val (mem_sphere_zero_iff_norm.mp θ.2.property)⟩

private theorem inner_sq_lipschitz_sign {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x u : E) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    |⟪a,u⟫^2 - ⟪x,u⟫^2| ≤ 2 * min ‖a-x‖ ‖a+x‖ := by
  have bound (y : E) (hy : ‖y‖ = 1) : |⟪a,u⟫^2 - ⟪y,u⟫^2| ≤ 2 * ‖a-y‖ := by
    rw [sq_sub_sq, abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) zero_le_two
    · have h₁ := abs_real_inner_le_norm a u
      have h₂ := abs_real_inner_le_norm y u
      rw [ha,hu,one_mul] at h₁
      rw [hy,hu,one_mul] at h₂
      linarith only [abs_add_le ⟪a,u⟫ ⟪y,u⟫,h₁,h₂]
    · simpa only [inner_sub_left,hu,mul_one] using abs_real_inner_le_norm (a-y) u
  rcases le_total ‖a-x‖ ‖a+x‖ with h | h
  · rw [min_eq_left h]
    exact bound x hx
  · rw [min_eq_right h]
    simpa [inner_neg_left] using bound (-x) ((norm_neg _).trans hx)

/-- Uniformly over data sets on the oracle spectral event and all true directions,
both oracle overlaps differ from the least-mode overlaps by at most a constant
times the magnitude of the common penalty shift. -/
theorem empirical_oracle_squared_overlaps_close (ρ g M C ℓ : ℝ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hM : 0 < M) (hC : 0 < C) (hℓ : 0 < ℓ) :
    ∃ K > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (n p q : ℕ) (d : SphericalSample n p q),
      d ∈ sphericalOracleSpectralEvent n p q ρ g M C ℓ →
      |(1-ρ^2)*(sphericalPosteriorLowEigenvalues n p q ρ d).1/ρ^2| < η →
      ∀ θ : SphericalParameters p q, dist (sphericalOracleSquaredOverlaps n p q ρ d θ)
        (sphericalPosteriorSquaredOverlaps n p q ρ d θ) ≤
          K * |(1-ρ^2)*(sphericalPosteriorLowEigenvalues n p q ρ d).1/ρ^2| := by
  obtain ⟨L,hL,η,hη,hfit⟩ := empirical_oracle_directions_of_least_posterior_eigenvector
    ρ g M C ℓ hρ hρ₁ hg hM hC hℓ
  refine ⟨2*Real.sqrt 2*L,by positivity,η,hη,?_⟩
  intro n p q d hsp hsmall θ
  obtain ⟨hgap,hB,hS,hx,hy⟩ := hsp
  let Z := fun k ↦ (d k).ofLp
  let dim : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1)) := by simp; omega
  let hK := posteriorTraceDataMatrix_hermitian n p q ρ d
  let i := posteriorLeastModeIndex (Fin (p+1) ⊕ Fin (q+1)) dim
  let w := (hK.eigenvectorBasis i).ofLp
  let v := sphericalOracleDirection n p q ρ d
  let ε := (1-ρ^2)*(sphericalPosteriorLowEigenvalues n p q ρ d).1/ρ^2
  have hw : w ≠ 0 := by
    intro hz
    have h : hK.eigenvectorBasis i = 0 := congrArg (toLp 2) hz
    exact (hK.eigenvectorBasis.toBasis.ne_zero i) h
  have he := hK.mulVec_eigenvectorBasis i
  rw [show hK.eigenvalues i = _ from posteriorLeastModeIndex_eigenvalue hK dim] at he
  have hd : normalizedBlocksWithin v w (L * |ε|) := hfit Z dim hgap hB hS hx hy hsmall w hw he
  let a := normalize (toLp 2 (v ∘ Sum.inl))
  let b := normalize (toLp 2 (v ∘ Sum.inr))
  let x := normalize (toLp 2 (w ∘ Sum.inl))
  let y := normalize (toLp 2 (w ∘ Sum.inr))
  have hsum : min ‖a-x‖ ‖a+x‖ + min ‖b-y‖ ‖b+y‖ ≤ Real.sqrt 2 * (L * |ε|) := by
    rcases normalizedBlocksWithin_sum_distances v w hd with h | h
    · exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans h
    · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans h
  have h₁ := inner_sq_lipschitz_sign a x θ.1.val hd.1.1 hd.2.1.1
    (mem_sphere_zero_iff_norm.mp θ.1.property)
  have h₂ := inner_sq_lipschitz_sign b y θ.2.val hd.1.2 hd.2.1.2
    (mem_sphere_zero_iff_norm.mp θ.2.property)
  change dist (⟪a,θ.1.val⟫^2,⟪b,θ.2.val⟫^2) (⟪x,θ.1.val⟫^2,⟪y,θ.2.val⟫^2) ≤ 2*Real.sqrt 2*L*|ε|
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  have hx₀ : 0 ≤ min ‖a-x‖ ‖a+x‖ := le_min (norm_nonneg _) (norm_nonneg _)
  have hy₀ : 0 ≤ min ‖b-y‖ ‖b+y‖ := le_min (norm_nonneg _) (norm_nonneg _)
  constructor <;> linarith only [h₁,h₂,hsum,hx₀,hy₀]

end Papers.arxiv_2612_50207
