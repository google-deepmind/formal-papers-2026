/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianFittedTraceLimit
public import Papers.arxiv_2612_50207.SchurWeightedDysonBoundary
public import Papers.arxiv_2612_50207.SchurWeightedAtOne
public import Papers.arxiv_2612_50207.SchurWeightedExteriorGaussian
public import Papers.arxiv_2612_50207.SchurWeightedRestoration
public import Papers.arxiv_2612_50207.SchurWeightedFullRootLtOne
import Mathlib.Tactic

/-! # The explicit Schur formula for the weighted resolvent and fitted trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The limiting effective trace matrix, with its boundary value at the bulk edge. -/
noncomputable def schurTraceMatrixAt (g k : ℝ) (z : ℝ × ℝ) (t : ℝ) : Two :=
  if t = (candidateEdgeValues g k z).1 then boundaryTraceMatrix g k z
  else let u := exteriorTracePair g k z.1 z.2 t
       dysonTraceMatrix t u.1 u.2

/-- Equation (G-limit) identifies the negative weighted resolvent integral for every
exterior level with invertible coefficient matrix and at the edge itself. The forward
identity and the formula in the marginal traces also hold at the singular level t=1. -/
theorem gaussian_weightedResolventIntegral_eq_schur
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
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
    (B : ∀ n, Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ)
    (hA : ∀ n, (A n)ᵀ*A n=1) (hB : ∀ n, (B n)ᵀ*B n=1)
    (ha : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) (hb : ∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1)
    (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htrace : ∀ D, MeasurableSet D → (μ D).trace = ν.real D) :
    let e := (candidateEdgeValues g k (x₀,y₀)).1
    let X := fun c n ↦ ccaAnalysisRows (reducedBulkXRow (R n) (m n) (A n) (B n)) 0 c
    let Y := fun c n ↦ ccaAnalysisRows (reducedBulkYRow (R n) (m n) (A n) (B n)) 0 c
    let S₀ := fun c n (ω : Ω n) ↦ bulkGram n (fromCols (X c n ω) (Y c n ω))
    (∀ᵐ z ∂ν, z ≤ e) → HasBulkSchurEdgeEstimates P X Y x y hp₁ g x₀ e →
    (∀ c, HasRidgeMatrixWeakLimit P (S₀ c) x y μ) →
    let G := fun t : ℝ ↦ -(∫ᵛ z, (t-z)⁻¹ ∂•μ)
    let F := schurTraceMatrixAt g k (x₀,y₀)
    ∀ t ≥ e, F t = dysonCoefficient t + dysonCoefficient t * G t * dysonCoefficient t ∧
      (t ≠ 1 → G t = -(dysonCoefficient t)⁻¹ + (dysonCoefficient t)⁻¹ * F t * (dysonCoefficient t)⁻¹) ∧
      (e < t → let z := exteriorTracePair g k x₀ y₀ t
               G t = dysonWeightedTrace t z.1 z.2) := by
  intro e X Y S₀ hsupp hlocal hweak G F
  obtain ⟨D,hD⟩ := gaussian_paired_restoration_with_aligned_weak_limit P R m u v hu hv hρ hi hl
    A B hA hB ha hb x y μ hweak
  have hsup := ae_mono (matrixTrace_variation_le μ ν hpos htrace) hsupp
  have hright := gaussian_aligned_weightedInverseIntegral_boundary P R m u v hu hv hρ hi hl
    A B hA hB ha hb hp₁ hg hp x y hx hy hx₀ hy₀ μ ν hpos htrace hsupp hlocal hweak (s := e) le_rfl
  have hExt (t : ℝ) (ht : e < t) := D.schurWeightedExterior_of_FSW hFSW hg hk hx₀ hy₀
    (bulk_aspect_of_full_aspect hg hp).1 (bulk_aspect_of_full_aspect hk hq).1 false
    x y hx hy μ (hD false) hsup ht
  intro t ht
  have hF : F t = dysonCoefficient t + dysonCoefficient t * G t * dysonCoefficient t := by
    obtain h | h := lt_or_eq_of_le ht
    · change (if t = e then _ else _) = _
      rw [ite_eq_right (h.ne')]
      exact hExt t h
    · subst t
      change (if e = e then _ else _) = _
      rw [ite_eq_left rfl]
      exact weightedTrace_boundary_identity hg hk hx₀ hy₀ G hright hExt
  refine ⟨hF, ?_, ?_⟩
  · intro hne
    apply weightedTrace_eq_explicit _ hF
    have hepos : 0 < e := (candidateEdgeValues_spec (p := (x₀,y₀)) hg hk hx₀ hy₀).1.1
    have hplus : t + 1 ≠ 0 := ne_of_gt (by linarith)
    exact fun heq ↦ (mul_ne_zero (sub_ne_zero.mpr hne) hplus) (by nlinarith)
  · intro h
    have he₁ : e < 1 := scalarSpectral_stationary_lt_one hg hk hx₀ hy₀
    have h₁ := gaussian_aligned_weightedInverseIntegral_boundary P R m u v hu hv hρ hi hl
      A B hA hB ha hb hp₁ hg hp x y hx hy hx₀ hy₀ μ ν hpos htrace hsupp hlocal hweak he₁.le
    exact weightedTrace_eq_dysonWeightedTrace_exterior hg hk hx₀ hy₀ G h₁ hExt h

/-- At the limiting fitted root the inverse formula is always defined. The smoothed
trace of the original fit converges to it jointly for the two centering conventions. -/
theorem gaussian_fittedTraceMatrix_tendsTo_explicitSchur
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
    let F := schurTraceMatrixAt g k (x₀,y₀) s
    let Gstar := -(dysonCoefficient s)⁻¹ + (dysonCoefficient s)⁻¹ * F * (dysonCoefficient s)⁻¹
    s < 1 ∧ (-(∫ᵛ z, (s-z)⁻¹ ∂•μ)) = Gstar ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤ ‖fit c n ω - Gstar‖}) atTop (𝓝 0) := by
  intro e s X Y S₀ hsupp hlocal hweak S dim fit F Gstar
  have hse := (fittedLeadingRoot_limit_edge (ρ := ρ) hg hk hx₀ hy₀).1
  have hlt : s < 1 := fullRootLimit_lt_one hg hk hx₀ hy₀ hρ.le
  have ident := (gaussian_weightedResolventIntegral_eq_schur hFSW P R m u v hu hv hρ hi hl
    hg hk hp hq hp₁ x y hx hy hx₀ hy₀ A B hA hB ha hb μ ν hpos htrace hsupp hlocal hweak s hse).2.1 hlt.ne
  have H := (gaussian_fittedTraceMatrix_tendsTo_of_fanSunWang hFSW P R m u v hu hv hρ hi hl hg hk
    hp hq hp₁ x y hx hy hx₀ hy₀ hη A B hA hB ha hb μ ν hpos htrace hsupp hlocal hweak).1.2
  refine ⟨hlt,ident,?_⟩
  have htarget : (-(∫ᵛ z, (s-z)⁻¹ ∂•μ)) = Gstar := ident
  rw [← htarget]
  exact H

end Papers.arxiv_2612_50207.SphericalDesign
