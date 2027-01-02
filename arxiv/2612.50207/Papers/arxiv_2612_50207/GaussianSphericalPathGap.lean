/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNoiseEdgeFromGOE
public import Papers.arxiv_2612_50207.SphericalPathExteriorWitness
public import Papers.arxiv_2612_50207.SphericalPathSchurThresholds
public import Papers.arxiv_2612_50207.SphericalPathCompactGap
import Mathlib.Tactic

/-! # Uniform separation on the Gaussian spherical path of Proposition B.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalPath

open Filter MeasureTheory ProbabilityTheory SphericalDesign
open scoped Topology

private theorem noise_dimension_ratio {d : ℕ → ℕ} {γ : ℝ}
    (h : Tendsto (fun n ↦ ((d n + 1 : ℕ) : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n ↦ (d n : ℝ) / n) atTop (𝓝 γ) := by
  simpa only [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_right, sub_zero] using
    h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- Proposition B.1. On the whole closed penalty path a single positive gap
works for both centering conventions on the same Gaussian observations.
The aspect ratios refer to the full views, including their signal coordinates. -/
theorem gaussian_uniform_separation_of_fanSunWang (hFSW : FanSunWangGOEPolynomialConvergence)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n + 1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n + 1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance (4/5) (u n) (v n))) (P n))
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ) / n) atTop (𝓝 (1/5 : ℝ)))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ) / n) atTop (𝓝 (3/5 : ℝ))) :
    ∃ g > (0 : ℝ), Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool,
      uniformRidgeSeparation (ccaAnalysisRows (R n) (μ n) c ω) (by simp; omega) path g})
      atTop (𝓝 1) := by
  have hg : (0 : ℝ) < 1/5 := by norm_num
  have hk : (0 : ℝ) < 3/5 := by norm_num
  obtain ⟨B, hB⟩ := gaussian_paired_exterior_limits_of_fanSunWang hFSW P R μ u v hu hv
    (by norm_num : |(4/5 : ℝ)| < 1) hi hl
  let dim (n : ℕ) : 2 ≤ Fintype.card (J n) := by simp; omega
  apply uniform_separation_of_local_gap P R μ dim
  intro a ha
  have ha₀ : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hx : 0 < (penalty a).1 := by change 0 < a/5; positivity
  have hy : 0 < (penalty a).2 := by change 0 < 3*a/5; positivity
  obtain ⟨ht, hneg⟩ := sphericalPath_exterior_witness ha
  apply positive_gap_of_exterior_schur_neg P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c)
    (e := fun n ↦ order (p n) (q n)) (fun n ↦ IsUnit.of_mul_eq_one_right _ (B.orthogonal n))
    dim hg hk hx hy ht hneg
  intro s hs c
  exact (hB hg hk hx hy (noise_dimension_ratio hp) (noise_dimension_ratio hq) s hs c).2.2

end Papers.arxiv_2612_50207.SphericalPath
