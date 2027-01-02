/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TraceSphericalConcentration
import Mathlib.Tactic

/-! # Centering the fitted trace matrix by its finite-sample expectation -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set Real
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- In the spherical model the probability of an entry differing from its
own expectation by a fixed amount anywhere on the compact penalty set tends to zero. -/
theorem gaussian_fittedTrace_entry_sub_expectation_uniform_tail
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / log n) atTop atTop)
    (c : Bool) (i j : Fin 2) :
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (m n) c ω)
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let fit := fun c n (z : ℝ × ℝ) (ω : Ω n) ↦
      smoothedRidgeTraceMatrix n (S c n ω) (dim n) z.1 z.2 (η n)
    ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ z ∈ K, δ ≤ |fit c n z ω i j -
      ∫ w, fit c n z w i j ∂P n|}) atTop (𝓝 0) := by
  intro S dim fit δ hδ
  let D := g+k+1
  have ratio : ∀ᶠ n in atTop, (((p n+1:ℕ):ℝ)+(q n+1:ℕ))/n ≤ D := by
    filter_upwards [(hp.add hq).eventually_lt_const (show g+k < D by dsimp [D]; linarith)] with n hn
    simpa only [add_div] using hn.le
  have bound := gaussian_smoothedTrace_entry_uniform_tail P R m _ (fun n ↦
    posterior_spherical_covariance_posSemidef (u n) (v n) ρ (hu n) (hv n) hρ) hi hl dim ratio
    (by norm_num : (0:ℝ)<2) (.of_forall fun n ↦ covariance_norm_le_two (u n) (v n) (hu n) (hv n) hρ)
    hK hpos hη hzero hquartic c i j δ hδ
  have h := ENNReal.tendsto_ofReal bound
  simpa only [ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_zero] using h

/-- Along every deterministic penalty sequence eventually in the search set,
the fitted entry minus its finite-sample expectation converges to zero in probability.
The sequence need not converge. -/
theorem gaussian_fittedTrace_entry_sub_expectation_on_sequence
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / log n) atTop atTop)
    (x y : ℕ → ℝ) (hxy : ∀ᶠ n in atTop, (x n,y n) ∈ K) (c : Bool) (i j : Fin 2) :
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (m n) c ω)
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let fit := fun c n (ω : Ω n) ↦ smoothedRidgeTraceMatrix n (S c n ω) (dim n) (x n) (y n) (η n)
    TendsToZeroInProbability P (fun n ω ↦ fit c n ω i j - ∫ w, fit c n w i j ∂P n) := by
  intro S dim fit δ hδ
  have h := gaussian_fittedTrace_entry_sub_expectation_uniform_tail P R m u v hu hv hρ hi hl
    hp hq hK hpos hη hzero hquartic c i j δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) _
  filter_upwards [hxy] with n hn
  exact measure_mono (fun ω hω ↦ ⟨(x n,y n),hn,hω⟩)

/-- Real-valued probabilities for the centered entry along the same penalty sequence. -/
theorem gaussian_fittedTrace_entry_sub_expectation_on_sequence_real
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / log n) atTop atTop)
    (x y : ℕ → ℝ) (hxy : ∀ᶠ n in atTop, (x n,y n) ∈ K) (c : Bool) (i j : Fin 2) :
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (m n) c ω)
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let fit := fun c n (ω : Ω n) ↦ smoothedRidgeTraceMatrix n (S c n ω) (dim n) (x n) (y n) (η n)
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      |fit c n ω i j - ∫ w, fit c n w i j ∂P n|}) atTop (𝓝 0) := by
  intro S dim fit δ hδ
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mpr
  exact gaussian_fittedTrace_entry_sub_expectation_on_sequence P R m u v hu hv hρ hi hl
    hp hq hK hpos hη hzero hquartic x y hxy c i j δ hδ

end Papers.arxiv_2612_50207.SphericalDesign
