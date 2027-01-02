/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExpectedTraceSpectralInputs
public import Papers.arxiv_2612_50207.GaussianFittedTraceFromGram
public import Papers.arxiv_2612_50207.GaussianWeightedBoundaryFromGram
public import Papers.arxiv_2612_50207.GaussianWeightedExteriorFromGram
import Mathlib.Tactic

/-! # The explicit Schur formula for the Gaussian weighted trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Every canonical Gaussian weak limit satisfies the Schur identity on the closed
exterior interval. The inverse formula includes the bulk edge. At level one the
coefficient is singular and the forward identity still holds. -/
theorem canonicalBulk_weightedResolventIntegral_eq_schur_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (hw : ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) x y μ) :
    let e := (candidateEdgeValues g k (x₀,y₀)).1
    let F := schurTraceMatrixAt g k (x₀,y₀)
    let G := fun t : ℝ ↦ -(∫ᵛ z, (t-z)⁻¹ ∂•μ)
    μ.Integrable (fun z ↦ (e-z)⁻¹) ∧ ∀ t ≥ e,
      let E := dysonCoefficient t
      F t = E + E * G t * E ∧ (t ≠ 1 → G t = -E⁻¹ + E⁻¹ * F t * E⁻¹) := by
  intro e F G
  obtain ⟨hsupp,_,hint,hright⟩ := canonicalBulk_weightedIntegral_boundary_of_gramLimits
    hGram hEdge hLaw p q hg hk hp hq x y hx hy hx₀ hy₀ μ ν hpos htr hw
  have hsup := ae_mono (matrixTrace_variation_le μ ν hpos htr) hsupp
  have hext (t : ℝ) (ht : e < t) := canonicalBulk_weightedResolvent_exterior
    hFSW p q hg hk hx₀ hy₀ hp hq x y hx hy μ hw hsup ht
  refine ⟨hint, ?_⟩
  intro t ht E
  have hF : F t = E + E * G t * E := by
    rcases lt_or_eq_of_le ht with h | rfl
    · change (if t = e then _ else _) = _
      rw [ite_eq_right h.ne']
      exact hext t h
    · change (if e = e then _ else _) = _
      rw [ite_eq_left rfl]
      exact weightedTrace_boundary_identity hg hk hx₀ hy₀ G (hright e le_rfl) hext
  refine ⟨hF, fun hne ↦ weightedTrace_eq_explicit ?_ hF⟩
  have htpos := (candidateEdgeValues_spec (p := (x₀,y₀)) hg hk hx₀ hy₀).1.1.trans_le ht
  intro hsq
  rcases mul_self_eq_one_iff.mp (by simpa only [sq] using hsq) with h | h
  · exact hne h
  · linarith only [htpos,h]

/-- Equation (G-limit) along each convergent sequence of penalties. A single bulk
measure gives the explicit Schur trace for every fitted root, including roots whose
limit is the edge. The full trace converges to that same matrix for both centerings. -/
theorem gaussian_fittedTraceMatrix_tendsTo_explicitSchur_of_gramLimits
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] :
    let s := fun ρ ↦ fullRootLimit g k ρ (x₀,y₀)
    ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
      (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
      (∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
        (fun n ↦ canonicalBulkGram n (p n) (q n) c) x y μ) ∧
      (∀ ρ : ℝ, |ρ| ≤ 1 → -(∫ᵛ z, (s ρ-z)⁻¹ ∂•μ) = fittedSchurTraceLimit g k ρ (x₀,y₀)) ∧
      ∀ (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
        (m : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
        (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1))),
        (∀ n, ‖u n‖=1) → (∀ n, ‖v n‖=1) → ∀ ρ : ℝ, |ρ| < 1 →
        (∀ n, iIndepFun (R n) (P n)) →
        (∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n)) →
        ∀ (η : ℕ → ℝ) (ε : ℝ), EdgeTruncationBandwidth η ε →
        let dim := fun n ↦ (show 2 ≤ Fintype.card (Fin (p n+1) ⊕ Fin (q n+1)) by simp; omega)
        let fit := fun c n (ω : Ω n) ↦ smoothedRidgeTraceMatrix n
          (empiricalGram (ccaAnalysisRows (R n) (m n) c ω)) (dim n) (x n) (y n) (η n)
        μ.Integrable (fun z ↦ (s ρ-z)⁻¹) ∧ ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c,
          δ ≤ ‖fit c n ω - fittedSchurTraceLimit g k ρ (x₀,y₀)‖}) atTop (𝓝 0) := by
  intro s
  obtain ⟨μ,ν,hν,hpos,htr,hw,hfit⟩ := gaussian_fittedTraceMatrix_tendsTo_of_gramLimits
    hGram hEdge hLaw hFSW p q hg hk hx₀ hy₀ hp hq x y hx hy P
  let _ : IsFiniteMeasure ν := hν
  have hschur := (canonicalBulk_weightedResolventIntegral_eq_schur_of_gramLimits
    hGram hEdge hLaw hFSW p q hg hk hx₀ hy₀ (bulk_aspect_of_full_aspect hg hp).1
      (bulk_aspect_of_full_aspect hk hq).1 x y hx hy μ ν hpos htr hw).2
  have ident (ρ : ℝ) (hρ : |ρ| ≤ 1) :
      -(∫ᵛ z, (s ρ-z)⁻¹ ∂•μ) = fittedSchurTraceLimit g k ρ (x₀,y₀) :=
    (hschur (s ρ) (fittedLeadingRoot_limit_edge (ρ := ρ) hg hk hx₀ hy₀).1).2
      (fullRootLimit_lt_one hg hk hx₀ hy₀ hρ).ne
  refine ⟨μ,ν,hν,hpos,htr,hw,ident,?_⟩
  intro R m u v hu hv ρ hρ hi hl η ε hη dim fit
  obtain ⟨hint,hconv⟩ := (hfit R m u v hu hv ρ hρ hi hl η ε hη).1
  refine ⟨hint, ?_⟩
  rw [← ident ρ hρ.le]
  exact hconv

end Papers.arxiv_2612_50207.SphericalDesign
