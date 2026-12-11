module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Control.ConformingRegionWeightedData
public import Papers.arxiv_2610_02983.Control.FullP1WeightedTest
public import Papers.arxiv_2610_02983.Spatial.FullP1ApproximationInterface
public import Papers.arxiv_2610_02983.Spatial.DirichletForm

/-! Actual consistent-mass P1 N1--N5 data with the original L²(omega)
control space, full Dirichlet P1 state space, and h/h² error scales.
The continuous H² domain inclusion remains exactly the original A1 input. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
attribute [local instance] Classical.propDecidable

/-- The piecewise linear error scales with energy error `C * h`, L² error `C * h ^ 2` and zero
operator error. -/
@[expose] def p1ErrorScales (C h : ℝ) (hC : 0 ≤ C) (hh : 0 ≤ h) : ErrorScales where
  aE := C*h
  a₀ := C*h^2
  ηA := 0
  aE_nonneg := mul_nonneg hC hh
  a₀_nonneg := mul_nonneg hC (sq_nonneg h)
  ηA_nonneg := le_rfl

theorem full_p1_numericalData {d : ℕ} (hdpos : 0 < d) (hdim : d ≤ 3)
    {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (ρ : SpatialProfile (volume.restrict S)) (hρ : ContDiffOn ℝ 2 ρ.value (closure S))
    (κ c B γ β τStar : ℝ) (hκ : 0 < κ) (hcpos : 0 < c) (hBpos : 0 < B)
    (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit d) (hβ : 0 < β) (hτStar : 0 ≤ τStar)
    (ω₀ ω : Set (SpatialCoordinates d)) (hω₀ : MeasurableSet ω₀) (hinc : ω₀ ⊆ ω) :
    letI : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa using (hcompact.isBounded.subset subset_closure).measure_lt_top (μ := volume)⟩
    let a := boundedDirichletOriginalForm hS hdpos (hcompact.isBounded.subset subset_closure)
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∃ Ctime > (0:ℝ), ∃ Csuper > (0:ℝ),
      ∃ (Capp : ℝ) (hCa : 0 < Capp),
    ∀ (ι : Type*) [Fintype ι] (M : SimplicialPartition S ι),
      M.FaceMatching → M.BoundaryFitted →
    ∀ (centers : ι → SpatialCoordinates d) (r ℓ : ι → ℝ),
      (∀ i, 0 < r i) → (∀ i, Metric.ball (centers i) (r i) ⊆ M.cell i) →
      (∀ i, M.cellDiameter i ≤ κ*r i) → (∀ i, 0 < ℓ i) →
      (∀ i, c*M.cellDiameter i ≤ ℓ i) → (∀ i, ℓ i ≤ B*M.cellDiameter i) →
      (∀ i j, M.VertexNeighbors i j → ℓ j ≤ γ*ℓ i) →
    ∀ (hD : a.model.domain ≤ sobolevSubspace d (2*1) (volume.restrict S) S)
      (w : TimeWeight) (g : TimeGrid) (_H : TimeWeightRegularity w g β), M.maxDiameter*w.max ≤ δ →
    let X := M.conformingSpace (dirichletSubspace S)
    let hX := M.conformingSpace_le (dirichletSubspace S)
    Nonempty (Section5.NumericalData a hD (Physical.conformingReconstruction
        (dirichletSubspace S) X hX)
      (Physical.galerkinStiffness a X hX).toLinearMap 0 (Physical.conformingLoad
          (dirichletSubspace S) X hX)
      (Physical.conformingRegionControl X ω).adjoint.toLinearMap g w ρ ω₀ hω₀
      (Physical.conformingWeightedState X ρ w) (fun t => (ρ.multiplier w 0 t).seminorm)
      (fun t => ((ρ.multiplier w 0 t).restrictMeasure Measure.restrict_le_self).seminorm)
      τStar Ctime Csuper 1 M.maxDiameter (p1ErrorScales Capp M.maxDiameter hCa.le
          M.maxDiameter_nonneg)) := by
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using (hcompact.isBounded.subset subset_closure).measure_lt_top (μ := volume)⟩
  let a := boundedDirichletOriginalForm hS hdpos (hcompact.isBounded.subset subset_closure)
  have hρ₁ := hρ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have testFamily := full_p1_weightedTest_interface hS hc hcompact ρ hρ
    κ c B γ β τStar hκ hcpos hBpos hγ hΓ hβ hτStar
  let δₜ := testFamily.choose
  have hδₜ := testFamily.choose_spec.1
  have ht1 := testFamily.choose_spec.2.1
  have time := testFamily.choose_spec.2.2
  let Ctime := time.choose
  have hCt := time.choose_spec.1
  have super := time.choose_spec.2
  let Csuper := super.choose
  have hCs := super.choose_spec.1
  have htest := @super.choose_spec.2
  have approximation := full_p1_weightedApproximation_interface hdim hS hc hcompact ρ hρ₁
    κ c B γ hκ hcpos hBpos hγ hΓ
  let δₐ := approximation.choose
  have hδₐ := approximation.choose_spec.1
  have coeff := approximation.choose_spec.2.2
  let Capp := coeff.choose
  have hCa := coeff.choose_spec.1
  have happrox := coeff.choose_spec.2
  refine ⟨min δₜ δₐ,lt_min hδₜ hδₐ,(min_le_left _ _).trans ht1,Ctime,hCt,Csuper,hCs,Capp,hCa,?_⟩
  intro ι _ M hM hBnd centers r ℓ hr hball hshape hℓ hlow hupp hg hD w g H hm
  let X := M.conformingSpace (dirichletSubspace S)
  let hX := M.conformingSpace_le (dirichletSubspace S)
  have hsigned (e : Bool) : ∃ η : ℝ, |η|=1 ∧ ρ.scaled η=ρ.signed e := by
    cases e
    · exact ⟨1,abs_one,ρ.scaled_one⟩
    · exact ⟨-1,by norm_num,ρ.scaled_neg_one⟩
  refine ⟨Physical.galerkinRegionNumericalData a hD X hX ρ ω₀ ω hω₀ hinc g w τStar Ctime Csuper
    M.maxDiameter (p1ErrorScales Capp M.maxDiameter hCa.le M.maxDiameter_nonneg) ?_ ?_⟩
  · intro e τ _
    let η := (hsigned e).choose
    have hη := (hsigned e).choose_spec.1
    have he := (hsigned e).choose_spec.2
    exact he ▸ happrox ι M hM hBnd centers r ℓ hr hball hshape hℓ hlow hupp hg a.model.domain hD
        a.domain_le
      w g τ η hη (hm.trans (min_le_right _ _))
  · intro e τ hτ
    let η := Classical.choose (hsigned e)
    have hη := (Classical.choose_spec (hsigned e)).1
    have he := (Classical.choose_spec (hsigned e)).2
    exact he ▸ Classical.choose (htest M hM hBnd centers r ℓ hr hball hshape hℓ hlow hupp hg w
      (hm.trans (min_le_left _ _)) g H τ η hτ hη)

end Papers.arxiv_2610_02983
