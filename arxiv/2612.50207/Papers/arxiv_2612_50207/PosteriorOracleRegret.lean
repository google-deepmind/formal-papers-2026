/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorRegretTransfer
public import Papers.arxiv_2612_50207.PosteriorOracleLeastDirection
public import Papers.arxiv_2612_50207.GaussianBayesResidual
import Mathlib.Tactic

/-! # Conditional regret of the original oracle ridge fit in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp NormedSpace MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

/-- An adjacent gap and a small oracle penalty shift give the positive lower
bound on the second posterior eigenvalue used in the conditional regret bound. -/
theorem second_eigenvalue_ge_of_small_oracle_shift {ρ κ₁ κ₂ g c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hgap : κ₁ + g ≤ κ₂)
    (hsmall : |(1 - ρ ^ 2) * κ₁ / ρ ^ 2| ≤ (1 - ρ ^ 2) * (g - c) / ρ ^ 2) :
    c ≤ κ₂ := by
  have hr : 0 < 1 - ρ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have ha := div_pos hr (sq_pos_of_pos hρ)
  have hm : ((1 - ρ ^ 2) / ρ ^ 2) * (-(g - c)) ≤ ((1 - ρ ^ 2) / ρ ^ 2) * κ₁ := by
    convert (abs_le.mp hsmall).1 using 1 <;> ring
  linarith only [le_of_mul_le_mul_left hm ha, hgap]

private theorem exists_unit_least_direction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : P.IsHermitian) (dim : 2 ≤ Fintype.card ι) :
    let κ₁ := hP.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩
    let κ₂ := hP.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩
    ∃ w : EuclideanSpace ℝ ι, ‖w‖ = 1 ∧ P *ᵥ w.ofLp = κ₁ • w.ofLp ∧
      ∀ (s : ℝ) (z : EuclideanSpace ℝ ι), z ≠ 0 → ⟪w, z⟫_ℝ = 0 →
        P *ᵥ z.ofLp = s • z.ofLp → κ₂ ≤ s := by
  intro κ₁ κ₂
  obtain ⟨u, hu, he, hform⟩ := exists_least_eigenvector_gap P hP dim κ₁ (κ₂ - κ₁)
    rfl (by change κ₁ + (κ₂ - κ₁) ≤ κ₂; linarith)
  let x := toLp 2 u
  let w := normalize x
  have hx : x ≠ 0 := fun h ↦ hu (congrArg ofLp h)
  refine ⟨w, norm_normalize hx, ?_, ?_⟩
  · change P *ᵥ (‖x‖⁻¹ • u) = κ₁ • (‖x‖⁻¹ • u)
    rw [mulVec_smul, he, smul_comm]
  · intro s z hz ho hez
    have horth : ⟪x, z⟫_ℝ = 0 := by
      calc
        _ = ⟪‖x‖ • w, z⟫_ℝ := by rw [show ‖x‖ • w = x from norm_smul_normalize x]
        _ = 0 := by rw [real_inner_smul_left, ho, mul_zero]
    have hzorth : u ⬝ᵥ z.ofLp = 0 := by
      rw [dotProduct_comm]
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using horth
    have hβ := hform z.ofLp hzorth
    simp only [sub_mulVec, smul_mulVec, one_mulVec, hez, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hβ
    have hzpos : 0 < z.ofLp ⬝ᵥ z.ofLp := by
      rw [dot_self_eq_normSq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hz)
    exact le_of_mul_le_mul_right (by nlinarith only [hβ]) hzpos

local notation "U[" p "," q "]" => (fun θ : SphericalParameters p q ↦ Subtype.val (Prod.fst θ))
local notation "V[" p "," q "]" => (fun θ : SphericalParameters p q ↦ Subtype.val (Prod.snd θ))

/-- Conditional on the observations in the spherical Gaussian experiment, the original
oracle ridge fit has regret at most the posterior residual bound plus the penalty
shift error. The constants are uniform over sample sizes, dimensions and data. -/
theorem spherical_gaussian_oracle_conditional_regret (ρ g M C ℓ : ℝ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hM : 0 < M) (hC : 0 < C) (hℓ : 0 < ℓ) :
    ∃ K > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (n p q : ℕ) (d : SphericalSample n p q) (c : ℝ),
      let Z := fun i ↦ (d i).ofLp
      let S := empiricalGram Z
      let γx := ((p + 1 : ℕ) : ℝ) / n
      let γy := ((q + 1 : ℕ) : ℝ) / n
      let P := posteriorOracleMatrix S γx γy ρ
      let hP := posteriorOracleMatrix_isHermitian S (empiricalGram_posSemidef Z).isHermitian γx γy ρ
      let N := Fintype.card (Fin (p+1) ⊕ Fin (q+1))
      let dim : 2 ≤ N := by simp [N]; omega
      let κ₁ := hP.eigenvalues₀ ⟨N - 1, by omega⟩
      let κ₂ := hP.eigenvalues₀ ⟨N - 2, by omega⟩
      let ε := (1 - ρ ^ 2) * κ₁ / ρ ^ 2
      let x := oracleRidgePenalty γx ρ
      let y := oracleRidgePenalty γy ρ
      let B' := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (x - ε) (y - ε)
      let v := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
      let a := normalize (toLp 2 (v ∘ Sum.inl))
      let b := normalize (toLp 2 (v ∘ Sum.inr))
      let μ := (dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)).condKernel d
      let δ := ‖P * posteriorSecondMoment μ U[p,q] V[p,q]‖
      let regret := posteriorOptimalUtility μ U[p,q] V[p,q] - posteriorUtility μ U[p,q] V[p,q] a b
      κ₁ + g ≤ κ₂ → B' ≤ M • 1 → ‖S‖ ≤ C → ℓ ≤ x → ℓ ≤ y → |ε| < η →
      0 < c → c ≤ κ₂ → 0 ≤ regret ∧ regret ≤ 4 * Real.sqrt (δ / c) + 2 * Real.sqrt 2 * K * |ε| := by
  obtain ⟨K, hK, η, hη, hfit⟩ :=
    empirical_oracle_directions_of_least_posterior_eigenvector ρ g M C ℓ hρ hρ₁ hg hM hC hℓ
  refine ⟨K, hK, η, hη, ?_⟩
  intro n p q d c Z S γx γy P hP N dim κ₁ κ₂ ε x y B' v a b μ δ regret hgap hBM hS hx hy hε hc hc₂
  obtain ⟨w, hw, he, hcomplement⟩ := exists_unit_least_direction P hP dim
  have hw' : w.ofLp ≠ 0 := by
    intro h
    have : w = 0 := congrArg (toLp 2) h
    simp [this] at hw
  have hd := hfit Z dim hgap hBM hS hx hy hε w.ofLp hw' he
  have h := posterior_regret_of_normalizedBlocksWithin μ U[p,q] V[p,q]
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property)
    S (empiricalGram_posSemidef Z).isHermitian γx γy ρ hc w hw κ₁ he
    (fun s z hz ho hez ↦ (hc₂.trans (hcomplement s z hz ho hez)).trans (le_abs_self s)) v hd
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

end Papers.arxiv_2612_50207
