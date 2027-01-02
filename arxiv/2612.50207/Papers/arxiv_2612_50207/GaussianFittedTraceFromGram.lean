/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianFittedTraceLimit
public import Papers.arxiv_2612_50207.FittedBulkGaussianMap
public import Papers.arxiv_2612_50207.GaussianRandomLevelExtension
import Mathlib.Tactic

/-! # The weighted trace of the full Gaussian ridge CCA fit -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The common Gaussian bulk measure determines the full fitted trace, including when
the fitted root tends to the bulk edge. The measure is chosen before the signal
directions, the correlation and the bandwidth. Both centerings use divisor `n`. -/
theorem gaussian_fittedTraceMatrix_tendsTo_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {g k x₀ y₀ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] :
    let e := (candidateEdgeValues g k (x₀,y₀)).1
    ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
      (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
      (∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
        (fun n ↦ canonicalBulkGram n (p n) (q n) c) x y μ) ∧
      ∀ (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
        (m : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
        (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1))),
        (∀ n, ‖u n‖=1) → (∀ n, ‖v n‖=1) → ∀ ρ : ℝ, |ρ| < 1 →
        (∀ n, iIndepFun (R n) (P n)) →
        (∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n)) →
        ∀ (η : ℕ → ℝ) (ε : ℝ), EdgeTruncationBandwidth η ε →
        let s := fullRootLimit g k ρ (x₀,y₀)
        let dim := fun n ↦ (show 2 ≤ Fintype.card (Fin (p n+1) ⊕ Fin (q n+1)) by simp; omega)
        let fit := fun c n (ω : Ω n) ↦ smoothedRidgeTraceMatrix n
          (empiricalGram (ccaAnalysisRows (R n) (m n) c ω)) (dim n) (x n) (y n) (η n)
        let limitAt := fun a : ℝ ↦ μ.Integrable (fun z ↦ (a-z)⁻¹) ∧
          ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤
            ‖fit c n ω - (-(∫ᵛ z, (a-z)⁻¹ ∂•μ))‖}) atTop (𝓝 0)
        limitAt s ∧ (ρ^2 ≤ scalarCriticalSquaredCorrelation g k x₀ y₀
          (stationaryPoint g k (x₀,y₀)) → limitAt e) := by
  intro e
  have hp' := (bulk_aspect_of_full_aspect hg hp).1
  have hq' := (bulk_aspect_of_full_aspect hk hq).1
  obtain ⟨μ,ν,hν,hpos,htr,hweak⟩ := canonicalBulk_weakLimit p q hg hk hx₀ hy₀ hp' hq' x y hx hy
  let _ : IsFiniteMeasure ν := hν
  refine ⟨μ,ν,hν,hpos,htr,hweak,?_⟩
  intro R m u v hu hv ρ hρ hi hl η ε hη s dim fit limitAt
  choose A B hA hB ha hb using fun n ↦ exists_aligned_view_frames (u n) (v n) (hu n) (hv n)
  let D (n : ℕ) (ω : Ω n) : CanonicalBulkSample n (p n) (q n) :=
    fun i ↦ reducedBulkRow (R n) (m n) (A n) (B n) i ω
  have hD (n : ℕ) : HasLaw (D n) (canonicalBulkLaw n (p n) (q n)) (P n) :=
    reducedBulkSample_hasLaw (R n) (m n) (u n) (v n) (hu n) (hv n) ρ hρ (hi n) (hl n)
      (A n) (B n) (hA n) (hB n) (ha n) (hb n)
  let Z := fun c n ↦ ccaAnalysisRows (R n) (m n) c
  let t := fun c n (ω : Ω n) ↦ selectedRidgeRoot (x n) (y n) ⟨0,by simp⟩ (empiricalGram (Z c n ω))
  have hroot := (gaussian_fittedLeadingRoot_tendsTo_fullRootLimit hFSW P R m u v hu hv hρ hi hl
    hg hk hp hq x y hx hy hx₀ hy₀).2
  have hedge := fittedLeadingRoot_limit_edge (ρ := ρ) hg hk hx₀ hy₀
  have habove : ∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c (j : Fin (Fintype.card (Fin (p n) ⊕ Fin (q n)))),
      selectedRidgeRoot (x n) (y n) j (canonicalBulkGram n (p n) (q n) c (D n ω)) ≤ t c n ω := by
    filter_upwards [hx.eventually_const_lt hx₀, hy.eventually_const_lt hy₀] with n hxn hyn
    exact .of_forall fun ω c j ↦ reducedBulk_root_le_full (R n) (m n) (A n) (B n)
      (hA n) (hB n) c ω hxn hyn j
  obtain ⟨hint,hbulk⟩ := canonicalBulk_randomLevel_on_extension hGram hEdge hLaw p q P D hD
    hg hk hp' hq' x y hx hy hx₀ hy₀ μ ν hpos htr hweak hη hedge.1 t hroot habove
  have hsame (c : Bool) (n : ℕ) (ω : Ω n) :
      canonicalBulkGram n (p n) (q n) c (D n ω) =
        empiricalGram (bulkRows (Z c n ω * frame (A n) (B n))) :=
    canonicalBulkGram_reducedBulkSample (R n) (m n) (A n) (B n) c ω
  simp only [hsame] at hbulk
  let ℓ := min x₀ y₀ / 2
  have hℓ : 0 < ℓ := half_pos (lt_min hx₀ hy₀)
  have hhalf : ℓ < min x₀ y₀ := half_lt_self (lt_min hx₀ hy₀)
  have hpen : ∀ᶠ n in atTop, ℓ ≤ x n ∧ ℓ ≤ y n :=
    ((hx.eventually_const_lt (hhalf.trans_le (min_le_left _ _))).and
      (hy.eventually_const_lt (hhalf.trans_le (min_le_right _ _)))).mono fun _ h ↦ ⟨h.1.le,h.2.le⟩
  obtain ⟨_,_,hgram⟩ := gaussian_paired_gram_norm_bound P R m u v hu hv hρ hi hl hg hk hp hq
  have result : limitAt s := ⟨hint, fittedTraceMatrix_tendsTo_of_bulk P Z A B hA hB x y η
    hℓ hpen hη.eventually_pos hη.inv_sampleSize_mul_tendsTo_zero hgram _ hbulk⟩
  exact ⟨result, fun hcrit ↦ (congrArg limitAt (hedge.2.mpr hcrit)).mp result⟩

end Papers.arxiv_2612_50207.SphericalDesign
