/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TraceNetConcentration
import Mathlib.Tactic

/-! # Uniform concentration of the smoothed trace in the spherical one-pair model -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- In the one-pair model the dimension-ratio limits supply the dimension bound,
and the joint covariance norm is at most two. The uniform statistic is eventually
a.e. measurable and tends to zero in probability for either centering, jointly. -/
theorem gaussian_centeredTrace_uniform_on_compact
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n k, HasLaw (R n k) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / log n) atTop atTop) :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let G := fun n c (i j : Fin 2) (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows (R n) (m n) c ω)) (dim n) z.1 z.2 (η n) i j
    let U := fun n (ω : Ω n) ↦ ⨆ c : Bool, ⨆ i : Fin 2, ⨆ j : Fin 2, ⨆ z : K,
      |G n c i j z ω - ∫ w, G n c i j z w ∂P n|
    (∀ᶠ n in atTop, AEMeasurable (U n) (P n)) ∧ TendsToZeroInProbability P U := by
  intro dim G U
  let D := g+k+1
  have ratio : ∀ᶠ n in atTop, (((p n+1:ℕ):ℝ)+(q n+1:ℕ))/n ≤ D := by
    filter_upwards [(hp.add hq).eventually_lt_const (show g+k < D by dsimp [D]; linarith)] with n hn
    simpa only [add_div] using hn.le
  exact gaussian_smoothedTrace_uniform_concentration P R m _ (fun n ↦
    posterior_spherical_covariance_posSemidef (u n) (v n) ρ (hu n) (hv n) hρ) hi hlaw dim ratio
    (by norm_num : (0:ℝ)<2) (.of_forall fun n ↦ covariance_norm_le_two (u n) (v n) (hu n) (hv n) hρ)
    hK hpos hη hzero hquartic

end Papers.arxiv_2612_50207.SphericalDesign
