/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSignalColumnTrace
public import Papers.arxiv_2612_50207.RestoredNoiseGram
public import Papers.arxiv_2612_50207.DeletedInverseFrame
import Mathlib.Tactic

/-! # The rate for the smoothed trace of the two restored samples -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Difference from the trace computed with the independent noise rows.
The divisor is n even when sample centering leaves n−1 contrasts. -/
noncomputable def PairedBulkRestoration.smoothedTraceError
    {P : ∀ n, Measure (Ω n)} {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) (c : Bool) (n : ℕ) (ω : Ω n) (x y η t : ℝ) : ℝ :=
  ‖smoothedRidgeTrace n (empiricalGram (T c n ω)) x y η t -
    smoothedRidgeTrace n (bulkGram n (B.noise c n ω)) x y η t‖

/-- A common Gram norm bound gives the simultaneous rate. Penalties and evaluation
levels may use the data and may differ across the two centering conventions. -/
theorem PairedBulkRestoration.smoothedTraceError_max_isBoundedInProbabilityAtRate
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ} (B : PairedBulkRestoration P T ρ)
    {ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 < C)
    (hGram : Tendsto (fun n ↦ P n {ω | ∃ c : Bool, C < ‖empiricalGram (T c n ω)‖}) atTop (𝓝 0))
    (x y t : Bool → ∀ n, Ω n → ℝ) {η : ℕ → ℝ}
    (hpen : ∀ᶠ n in atTop, ∀ c ω, ℓ ≤ x c n ω ∧ ℓ ≤ y c n ω)
    (hη : ∀ᶠ n in atTop, 0 < η n) :
    IsBoundedInProbabilityAtRate P (fun n ω ↦
      let err := fun c ↦ B.smoothedTraceError c n ω (x c n ω) (y c n ω) (η n) (t c n ω)
      max (err false) (err true)) (fun n ↦ 1/((n:ℝ)*η n)) := by
  let bad n := {ω : Ω n | ∃ c : Bool, C < ‖empiricalGram (T c n ω)‖}
  have hsmall : Tendsto (fun n ↦ (P n).real (bad n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (bad n))).mpr hGram
  intro ε hε
  refine ⟨8*C/ℓ, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hpen, hη, hsmall.eventually_lt_const hε]
    with n hn hp hηn htail
  apply (measureReal_mono (μ := P n) (s₂ := bad n) ?_).trans htail.le
  intro ω hω
  by_contra hb
  have hnorm (c : Bool) : ‖empiricalGram (T c n ω)‖ ≤ C :=
    le_of_not_gt (fun h ↦ hb ⟨c,h⟩)
  let err := fun c ↦ B.smoothedTraceError c n ω (x c n ω) (y c n ω) (η n) (t c n ω)
  have hside (c : Bool) : err c ≤ (8*C/ℓ)*(1/((n:ℝ)*η n)) := by
    obtain ⟨H,hH⟩ := B.restore c n hn
    obtain ⟨A,D,hA,hD,hU⟩ := H.rotation_frame ω (B.orthogonal n)
    have hnoise := H.noise_bulkGram_eq ω
    rw [hH, hU] at hnoise
    change ‖_ - smoothedRidgeTrace n (bulkGram n (B.noise c n ω)) _ _ _ _‖ ≤ _
    rw [hnoise]
    have hbnd := signalColumnTraceError_le (T c n ω) A D hA hD hℓ (hp c ω).1 (hp c ω).2
      hηn (t c n ω)
    apply hbnd.trans
    calc _ ≤ 8*C/(n*ℓ*η n) := by gcongr; exact hnorm c
         _ = _ := by ring
  change (8*C/ℓ)*(1/((n:ℝ)*η n)) < |max (err false) (err true)| at hω
  rw [abs_of_nonneg ((norm_nonneg _).trans (le_max_left (err false) (err true)))] at hω
  exact (max_le (hside false) (hside true)).not_gt hω

/-- Under the spherical Gaussian model the simultaneous rate holds for every paired
restoration of the two centered samples. -/
theorem gaussian_paired_smoothedTraceError_rate (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ)
    (x y t : Bool → ∀ n, Ω n → ℝ) {η : ℕ → ℝ}
    (hpen : ∀ᶠ n in atTop, ∀ c ω, ℓ ≤ x c n ω ∧ ℓ ≤ y c n ω)
    (hη : ∀ᶠ n in atTop, 0 < η n) :
    IsBoundedInProbabilityAtRate P (fun n ω ↦
      let err := fun c ↦ B.smoothedTraceError c n ω (x c n ω) (y c n ω) (η n) (t c n ω)
      max (err false) (err true)) (fun n ↦ 1/((n:ℝ)*η n)) := by
  obtain ⟨C,hC,hGram⟩ := gaussian_paired_gram_norm_bound P R μ u v hu hv hρ hi hl hg hk hp hq
  exact B.smoothedTraceError_max_isBoundedInProbabilityAtRate hℓ hC hGram x y t hpen hη

end Papers.arxiv_2612_50207.SphericalDesign
