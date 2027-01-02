/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedBulkEdgeEstimates
public import Papers.arxiv_2612_50207.FittedLeadingRootLimit
public import Papers.arxiv_2612_50207.FittedTraceTransfer
public import Papers.arxiv_2612_50207.ReducedCenteredBulkGram
import Mathlib.Tactic

/-! # The full smoothed trace at the fitted leading ridge root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The pointwise full trace limit following Lemma C.3. Along a deterministic penalty
sequence with positive limit, the trace matrix of the fitted leading root converges in
probability jointly for known means and sample centering. Both fits use divisor n.
At and below the detection threshold the inverse kernel is evaluated at the bulk edge
and is integrable against the variation of the weighted spectral measure. -/
theorem gaussian_fittedTraceMatrix_tendsTo_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k)) (hp₁ : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) {x₀ y₀ : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) {η : ℕ → ℝ} {ε : ℝ} (hη : EdgeTruncationBandwidth η ε)
    (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
    (B : ∀ n, Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ)
    (hA : ∀ n, (A n)ᵀ*A n=1) (hB : ∀ n, (B n)ᵀ*B n=1)
    (ha : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) (hb : ∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1)
    (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htrace : ∀ D, MeasurableSet D → (μ D).trace = ν.real D) :
    let e := (candidateEdgeValues g k (x₀,y₀)).1
    let s := fullRootLimit g k ρ (x₀,y₀)
    let X := fun c n ↦ ccaAnalysisRows (reducedBulkXRow (R n) (m n) (A n) (B n)) 0 c
    let Y := fun c n ↦ ccaAnalysisRows (reducedBulkYRow (R n) (m n) (A n) (B n)) 0 c
    let S₀ := fun c n (ω : Ω n) ↦ bulkGram n (fromCols (X c n ω) (Y c n ω))
    (∀ᵐ z ∂ν, z ≤ e) → HasBulkSchurEdgeEstimates P X Y x y hp₁ g x₀ e →
    (∀ c, HasRidgeMatrixWeakLimit P (S₀ c) x y μ) →
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (m n) c ω)
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let fit := fun c n (ω : Ω n) ↦ smoothedRidgeTraceMatrix n (S c n ω) (dim n) (x n) (y n) (η n)
    let limitAt := fun a : ℝ ↦ μ.Integrable (fun z ↦ (a-z)⁻¹) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤ ‖fit c n ω - (-(∫ᵛ z, (a-z)⁻¹ ∂•μ))‖})
        atTop (𝓝 0)
    limitAt s ∧
      (ρ^2 ≤ scalarCriticalSquaredCorrelation g k x₀ y₀ (stationaryPoint g k (x₀,y₀)) → limitAt e) := by
  intro e s X Y S₀ hsupp hlocal hweak S dim fit limitAt
  let Z := fun c n ↦ ccaAnalysisRows (R n) (m n) c
  let t := fun c n (ω : Ω n) ↦ selectedRidgeRoot (x n) (y n) ⟨0,by simp⟩ (S c n ω)
  have hroot := (gaussian_fittedLeadingRoot_tendsTo_fullRootLimit hFSW P R m u v hu hv hρ hi hl
    hg hk hp hq x y hx hy hx₀ hy₀).2
  have hedge := fittedLeadingRoot_limit_edge (ρ := ρ) hg hk hx₀ hy₀
  have hrows n := reducedBulkRows_gaussian (R n) (m n) (u n) (v n) (hu n) (hv n) ρ hρ
    (hi n) (hl n) (A n) (B n) (hA n) (hB n) (ha n) (hb n)
  have habove : ∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c, selectedRidgeRoot (x n) (y n)
      ⟨0,by have := hp₁ n; simp; omega⟩ (S₀ c n ω) ≤ t c n ω := by
    filter_upwards [hx.eventually_const_lt hx₀, hy.eventually_const_lt hy₀] with n hxn hyn
    exact .of_forall fun ω c ↦ reducedBulk_root_le_full (R n) (m n) (A n) (B n)
      (hA n) (hB n) c ω hxn hyn _
  obtain ⟨hint,hbulk⟩ := bulkTrace_randomCenter_of_schurEdgeEstimates P
    (fun n ↦ reducedBulkXRow (R n) (m n) (A n) (B n))
    (fun n ↦ reducedBulkYRow (R n) (m n) (A n) (B n))
    (fun n ↦ (hrows n).1.1) (fun n ↦ (hrows n).1.2) hp₁ hg
    (bulk_aspect_of_full_aspect hg hp).1 (bulk_aspect_of_full_aspect hk hq).1
    x y hx hy hx₀ hy₀ μ ν hpos htrace hsupp hη hedge.1 t hroot hlocal hweak habove
  have hsame (c : Bool) (n : ℕ) (ω : Ω n) :
      S₀ c n ω = empiricalGram (bulkRows (Z c n ω * frame (A n) (B n))) := by
    change bulkGram n (fromCols (X c n ω) (Y c n ω)) = _
    rw [show fromCols (X c n ω) (Y c n ω) = _ from
      reducedBulk_analysisRows (R n) (m n) (A n) (B n) c ω]
    rfl
  change ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤
    ‖smoothedRidgeTrace n (S₀ c n ω) (x n) (y n) (η n) (t c n ω) -
      (-(∫ᵛ z, (s-z)⁻¹ ∂•μ))‖}) atTop (𝓝 0) at hbulk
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
  refine ⟨result, fun hcrit ↦ ?_⟩
  have hse : s = e := hedge.2.mpr hcrit
  exact (congrArg limitAt hse).mp result

end Papers.arxiv_2612_50207.SphericalDesign
