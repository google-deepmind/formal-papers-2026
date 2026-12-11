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

public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertTestJet
public import Papers.arxiv_2610_02983.Spatial.StretchedChartTestTime
public import Papers.arxiv_2610_02983.Transfer.StretchedTransportedData

/-! The original N4 test data on a fixed chart box, uniformly before the spatial and time grids. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}

private theorem transported_neg_multiplier (G : TensorGrid d) {S : Set (SpatialCoordinates d)}
    (eqS : G.domain = S) (ρ : SpatialProfile (volume.restrict S)) (e : Bool) (w : TimeWeight)
    (τ t : ℝ) :
    (((G.profileOnGrid eqS ρ).signed e).neg.multiplier w τ t) =
      (((ρ.signed e).neg.multiplier w τ t).onSubdomain eqS.le) := by
  subst S
  rfl

namespace ChartFamily

/-- The squared nodal weight and its differential realize all the original N4 fields.
The threshold and both constants precede the positive tensor counts and the time discretization. -/
theorem hilbert_weighted_test (F : ChartFamily d) (hd : 0 < d) {γ β τStar : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hτ : 0 ≤ τStar)
    (ρ : SpatialProfile (volume.restrict
      (openCoordinateBox (fun j => F.coord j 0) (fun j => F.coord j 1))))
    (hρ : ContDiffOn ℝ 2 ρ.value (closure
      (openCoordinateBox (fun j => F.coord j 0) (fun j => F.coord j 1)))) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∃ Ctime > (0 : ℝ), ∃ Csuper > (0 : ℝ),
      ∀ (N : Fin d → ℕ) (hN : ∀ j, 0 < N j), (∀ j k, (N j : ℝ) ≤ γ * N k) →
      let G := F.grid N
      let h := F.meshSize N
      let hS : IsOpen G.domain := openCoordinateBox_isOpen _ _
      ∀ (w : TimeWeight) (g : TimeGrid) (_ : TimeWeightRegularity w g β), h * w.max ≤ ε →
      ∀ (e : Bool) (τ : ℝ), |τ| ≤ τStar →
        Nonempty (Section4.WeightedTest hS (ae_restrict_mem hS.measurableSet)
          (dirichletSubspace_sobolev G.domain)
          G.hilbertReconstruction g ((G.profileOnGrid (F.grid_domain N hN) ρ).signed e) w τ
          Ctime Csuper h) := by
  obtain ⟨δ, hδ, Cs, hCs, HS⟩ := F.chart_test_residual hd hγ ρ hρ
  obtain ⟨Ct, hCt, HT⟩ := F.chart_test_time hd hβ hτ ρ.value (hρ.of_le (by norm_num))
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, min_le_left _ _, Ct, hCt, Cs, hCs, ?_⟩
  intro N hN hshape G h hS w g H hm e τ hτ'
  let dom := F.grid_domain N hN
  let p := G.profileOnGrid dom ρ
  let η : ℝ := if e then -1 else 1
  have hη : |η| = 1 := by cases e <;> norm_num [η]
  have signed (s : SpatialProfile (volume.restrict G.domain)) : s.scaled η = s.signed e := by
    cases e <;> simp [η, SpatialProfile.signed, SpatialProfile.scaled_one,
      SpatialProfile.scaled_neg_one]
  have he : ρ.scaled η = ρ.signed e := by
    cases e <;> simp [η, SpatialProfile.signed, SpatialProfile.scaled_one,
      SpatialProfile.scaled_neg_one]
  have he' : ρ.scaled (-η) = (ρ.signed e).neg := by
    cases e <;> simp [η, SpatialProfile.signed, SpatialProfile.scaled_one,
      SpatialProfile.scaled_neg_one, SpatialProfile.neg_neg_profile]
  have hv : p.value = ρ.value := G.profileOnGrid_value dom ρ
  have hσ (t : ℝ) : (p.signed e).multiplier w τ t =
      (((ρ.scaled η).multiplier w τ t).onSubdomain dom.le) := by
    rw [he]
    exact G.profileOnGrid_signed_multiplier dom ρ e w τ t
  have hξ (t : ℝ) : (p.signed e).neg.multiplier w (-τ) t =
      (((ρ.scaled (-η)).multiplier w (-τ) t).onSubdomain dom.le) := by
    rw [he']
    exact transported_neg_multiplier G dom ρ e w (-τ) t
  have hh : 0 ≤ h := NNReal.coe_nonneg _
  have hnode (t : ℝ) : h * w.q t ≤ min 1 δ :=
    (mul_le_mul_of_nonneg_left (w.upper t) hh).trans hm
  refine ⟨{
    op := fun t => (G.hilbertTest p.value w τ η t).toLinearMap
    derivative := fun t => (G.hilbertTestDerivative p.value H τ η t).toLinearMap
    endpoint := congrArg ContinuousLinearMap.toLinearMap (G.hilbertTest_endpoints p.value H τ η)
    hasDeriv := fun z _ ht => G.hilbertTest_pairing_hasDeriv p.value H τ η ht z
    symmetric := fun t _ v z => G.hilbertTest_symmetric p w τ η t v z
    nonneg := fun t _ z => G.hilbertTest_nonneg p w τ η t z
    time_bound := ?_
    superapprox := ?_
  }⟩
  · intro z t ht
    obtain ⟨f, rfl⟩ := G.massCoordinates.surjective z
    change |inner ℝ _ (G.hilbertConjugate (G.testDerivative p.value H τ η t) _)| ≤ _
    rw [G.hilbertConjugate_pairing, G.hilbertReconstruction_RH]
    have htime := (HT N hN p hv w g H τ η t hτ' hη ht ((hnode t).trans (min_le_left _ _)) f).2.2
    rw [signed] at htime
    exact htime
  · intro t _ hw z
    obtain ⟨f, rfl⟩ := G.massCoordinates.surjective z
    let σ := (p.signed e).multiplier w τ t
    let ξ := (p.signed e).neg.multiplier w (-τ) t
    obtain ⟨J, hJ, hb⟩ := HS N hN hshape w τ t η hη ((hnode t).trans (min_le_right _ _)) f
    have hJ' : WeakSobolevJet.value J = G.reconstruction (G.diagonalTest σ.value f) -
        (σ.mul σ).map (G.reconstruction f) := by
      dsimp only [σ]
      rw [hσ t]
      exact hJ
    have heq := G.hilbert_test_residual_norm hd σ ξ (w.q t) f J hJ' hw
    have hop : G.hilbertTest p.value w τ η t (G.massCoordinates f) =
        G.massCoordinates (G.diagonalTest σ.value f) := by
      unfold TensorGrid.hilbertTest
      rw [G.hilbertConjugate_encode, G.testOperator_diagonal, signed]
    change conformingWeightedNorm hS _ (dirichletSubspace_sobolev G.domain) _ ξ
      (G.hilbertReconstruction.R (G.hilbertTest p.value w τ η t (G.massCoordinates f)) -
        conformingWeight σ hw (conformingWeight σ hw (G.hilbertReconstruction.R
          (G.massCoordinates f)))) ≤ _
    rw [hop]
    have hbound : WeakSobolevJet.weightedNorm (w.q t) ξ J ≤
        Cs * h * w.max * WeakSobolevJet.weightedNorm (w.q t) σ (G.reconstructionJet f) := by
      dsimp only [ξ, σ]
      rw [hξ t, hσ t]
      exact hb
    have hnorm := G.hilbert_reconstruction_weightedNorm hd (w.q t) σ f
    exact heq.le.trans (hbound.trans_eq (congrArg (Cs * h * w.max * ·) hnorm.symm))

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
