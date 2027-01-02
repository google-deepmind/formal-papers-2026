/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianExpectedOracleRegret
public import Papers.arxiv_2612_50207.RidgeMatrixBounds
import Mathlib.Tactic

/-! # Bounds for the finite-sample oracle penalties and shifted ridge matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- Positive limiting aspect ratios keep the original oracle penalties away from zero.
On samples with bounded joint Gram norm, a sufficiently small posterior eigenvalue
also gives a uniform upper bound on the shifted ridge matrix. -/
theorem eventually_oracle_shifted_metric_bounds (p q : ℕ → ℕ) {ρ g k C : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k) (hC : 0 < C)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) :
    ∃ M > (0 : ℝ), ∃ ℓ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ d : SphericalSample n (p n) (q n),
        let S := empiricalGram (fun i ↦ (d i).ofLp)
        let κ := (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ d).1
        let ε := (1 - ρ ^ 2) * κ / ρ ^ 2
        let x := oracleRidgePenalty (((p n + 1 : ℕ) : ℝ) / n) ρ
        let y := oracleRidgePenalty (((q n + 1 : ℕ) : ℝ) / n) ρ
        ‖S‖ ≤ C → |κ| < η →
          ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (x - ε) (y - ε) ≤ M • 1 ∧ ℓ ≤ x ∧ ℓ ≤ y := by
  have hpen (f : ℕ → ℕ) (a : ℝ) (ha : Tendsto (fun n ↦ (f n : ℝ) / n) atTop (𝓝 a)) :
      Tendsto (fun n ↦ oracleRidgePenalty (((f n + 1 : ℕ) : ℝ) / n) ρ) atTop
        (𝓝 (oracleRidgePenalty a ρ)) := by
    have h := ha.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have h' : Tendsto (fun n ↦ (((f n + 1 : ℕ) : ℝ) / n)) atTop (𝓝 a) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using h
    exact (h'.mul_const _).div_const _
  let a := oracleRidgePenalty g ρ
  let b := oracleRidgePenalty k ρ
  let ℓ := min a b / 2
  let u := max a b + 1
  let m := (1 - ρ ^ 2) / ρ ^ 2
  have hnum : 0 < 1 - ρ ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr hρ₁) (by linarith : 0 < 1 + ρ)]
  have hm : 0 < m := div_pos hnum (sq_pos_of_pos hρ)
  have ha : 0 < a := div_pos (mul_pos hg hnum) (sq_pos_of_pos hρ)
  have hb : 0 < b := div_pos (mul_pos hk hnum) (sq_pos_of_pos hρ)
  have hab := lt_min ha hb
  have hℓ : 0 < ℓ := half_pos hab
  have hal : ℓ < a := (half_lt_self hab).trans_le (min_le_left _ _)
  have hbl : ℓ < b := (half_lt_self hab).trans_le (min_le_right _ _)
  have hau : a < u := (le_max_left a b).trans_lt (lt_add_one _)
  have hbu : b < u := (le_max_right a b).trans_lt (lt_add_one _)
  refine ⟨C + (u + ℓ / 2), add_pos hC (add_pos (ha.trans hau) (half_pos hℓ)), ℓ, hℓ,
    (ℓ / 2) / m, div_pos (half_pos hℓ) hm, ?_⟩
  filter_upwards [(hpen p g hp).eventually_const_lt hal, (hpen q k hq).eventually_const_lt hbl,
    (hpen p g hp).eventually_lt_const hau, (hpen q k hq).eventually_lt_const hbu]
    with n hxlo hylo hxhi hyhi
  intro d S κ ε x y hGram hκ
  change ℓ < x at hxlo
  change ℓ < y at hylo
  change x < u at hxhi
  change y < u at hyhi
  have heq : ε = κ * m := by dsimp only [ε, m]; ring
  have he : |ε| < ℓ / 2 := by
    rw [heq, abs_mul, abs_of_pos hm]
    exact (lt_div_iff₀ hm).mp hκ
  obtain ⟨he₁, he₂⟩ := abs_lt.mp he
  let f : Fin (p n + 1) ↪ (Fin (p n + 1) ⊕ Fin (q n + 1)) :=
    ⟨Sum.inl, fun _ _ h ↦ Sum.inl.inj h⟩
  let j : Fin (q n + 1) ↪ (Fin (p n + 1) ⊕ Fin (q n + 1)) :=
    ⟨Sum.inr, fun _ _ h ↦ Sum.inr.inj h⟩
  have hblocks : maxMarginalNorm f j S ≤ C :=
    (max_le (marginal_opNorm_le S f) (marginal_opNorm_le S j)).trans hGram
  have hB := empirical_ridgeMatrix_uniform_bounds (L := u + ℓ / 2)
    (fun i ↦ (d i).ofLp) f j (half_pos hℓ) hblocks
  exact ⟨(hB (x - ε) ⟨by linarith only [hxlo, he₂], by linarith only [hxhi, he₁]⟩
    (y - ε) ⟨by linarith only [hylo, he₂], by linarith only [hyhi, he₁]⟩).2.1, hxlo.le, hylo.le⟩

end Papers.arxiv_2612_50207
