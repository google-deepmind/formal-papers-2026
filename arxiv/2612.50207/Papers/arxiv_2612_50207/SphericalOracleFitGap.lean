/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalSupercriticalOracleRegret
public import Papers.arxiv_2612_50207.PencilPenaltyBounds
import Mathlib.Tactic

/-! # Separation of the leading root at the original oracle penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

private theorem original_gap_pos {n p q : ℕ} (z : SphericalSample n p q)
    {ρ G M C ℓ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hG : 0 < G)
    (hM : 0 < M) (hC : 0 < C) (hℓ : 0 < ℓ)
    (hz : z ∈ sphericalOracleSpectralEvent n p q ρ G M C ℓ) :
    let Z := fun i ↦ (z i).ofLp
    let S := empiricalGram Z
    let x := oracleRidgePenalty (((p+1 : ℕ) : ℝ) / n) ρ
    let y := oracleRidgePenalty (((q+1 : ℕ) : ℝ) / n) ρ
    let ε := (1 - ρ^2) * (sphericalPosteriorLowEigenvalues n p q ρ z).1 / ρ^2
    let δ := (1 - ρ^2)*G/(ρ*M)
    let dim : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1)) := by simp; omega
    |ε| < min (ℓ/2) (δ*(ℓ/2)^2/(4*C)) → 0 < leadingRidgeGap dim x y S := by
  intro Z S x y ε δ dim hε
  obtain ⟨hgap, hBM, hS, hx, hy⟩ := hz
  change ℓ ≤ x at hx
  change ℓ ≤ y at hy
  have hf := half_pos hℓ
  have hr := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ] : |ρ| < 1))
  have hδ : 0 < δ := div_pos (mul_pos hr hG) (mul_pos hρ hM)
  have hs := (le_abs_self ε).trans ((lt_min_iff.mp hε).1.le)
  have hxs : ℓ/2 ≤ x-ε := by linarith
  have hys : ℓ/2 ≤ y-ε := by linarith
  have hpsd : S.PosSemidef := empiricalGram_posSemidef Z
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (x-ε) (y-ε)
  have hB : B.PosDef := (posDef_and_inverse_norm_of_lower_bound B hf
    (ridgeMatrix_lower_bound _ _ (hpsd.submatrix Sum.inl) (hpsd.submatrix Sum.inr) hxs hys)).1
  obtain ⟨hfirst,hsecond⟩ := empirical_shifted_ridge_root_gap Z ρ G M hρ hρ₁ hG hM dim
    hgap hB hBM
  have hd : δ ≤ leadingRidgeGap dim (x-ε) (y-ε) S := by
    change selectedRidgeRoot (x-ε) (y-ε) ((0 : Fin 2).castLE dim) S = ρ at hfirst
    change selectedRidgeRoot (x-ε) (y-ε) ((1 : Fin 2).castLE dim) S ≤ ρ - δ at hsecond
    unfold leadingRidgeGap
    linarith only [hfirst, hsecond]
  apply (half_pos hδ).trans_le (leadingRidgeGap_ge_half_of_penalty_dist S hpsd dim hS hC hf
    hxs hys ((half_le_self hℓ.le).trans hx) ((half_le_self hℓ.le).trans hy) hd ?_)
  rw [show x-ε-x = -ε by ring, show y-ε-y = -ε by ring, abs_neg, max_self]
  exact (lt_min_iff.mp hε).2.le

/-- Above threshold, the largest root at the original oracle penalties is simple with
probability tending to one under the spherical prior. -/
theorem spherical_prior_supercritical_fit_gap
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hthr : g * k < (ρ ^ 2) ^ 2) :
    Tendsto (fun n ↦ sphericalDataLaw n (p n) (q n) ρ {z |
      let dim : 2 ≤ Fintype.card (Fin (p n+1) ⊕ Fin (q n+1)) := by simp; omega
      leadingRidgeGap dim (oracleRidgePenalty (((p n+1 : ℕ) : ℝ) / n) ρ)
        (oracleRidgePenalty (((q n+1 : ℕ) : ℝ) / n) ρ)
        (empiricalGram (fun i ↦ (z i).ofLp)) ≤ 0}) atTop (𝓝 0) := by
  obtain ⟨G,hG,M,hM,C,hC,ℓ,hℓ,hκ,hgood⟩ :=
    spherical_prior_supercritical_oracle_event hFSW p q hρ hρ₁ hg hk hp hq hthr
  let a := (1-ρ^2)/ρ^2
  let δ := (1-ρ^2)*G/(ρ*M)
  have hr := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ] : |ρ| < 1))
  have ha : 0 < a := div_pos hr (sq_pos_of_pos hρ)
  have hδ : 0 < δ := div_pos (mul_pos hr hG) (mul_pos hρ hM)
  let η := min (ℓ/2) (δ*(ℓ/2)^2/(4*C))
  have hη : 0 < η := lt_min (half_pos hℓ) (by positivity)
  have h := hgood.add (hκ (η/a) (div_pos hη ha))
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
  intro n
  let E := sphericalOracleSpectralEvent n (p n) (q n) ρ G M C ℓ
  let κ := fun z ↦ (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ z).1
  refine (measure_mono (t := Eᶜ ∪ {z | η/a ≤ |κ z|}) ?_).trans (measure_union_le _ _)
  intro z hz
  by_cases he : z ∈ E
  · right
    by_contra hlarge
    have hs : |κ z| * a < η := (lt_div_iff₀ ha).1 (lt_of_not_ge hlarge)
    have hshift : |(1-ρ^2) * κ z / ρ^2| < η := by
      rw [show (1-ρ^2) * κ z / ρ^2 = κ z * a by dsimp [a]; ring, abs_mul, abs_of_pos ha]
      exact hs
    exact (not_lt_of_ge hz) (original_gap_pos z hρ hρ₁ hG hM hC hℓ he hshift)
  · exact Or.inl he

end Papers.arxiv_2612_50207
