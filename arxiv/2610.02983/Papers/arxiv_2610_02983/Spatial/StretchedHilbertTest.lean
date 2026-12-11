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

public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertState
public import Papers.arxiv_2610_02983.Spatial.StretchedTestTime

/-! The time-dependent diagonal physical tests in the operator norm of the mass Hilbert space. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}
namespace TensorGrid
variable (G : TensorGrid d)

/-- Conjugate nodal operators by the physical square-root mass coordinate equivalence. -/
@[expose] def hilbertConjugate :
    ((CartesianInteriorIndex G.count → ℝ) →L[ℝ] (CartesianInteriorIndex G.count → ℝ)) ≃L[ℝ]
      (G.HilbertState →L[ℝ] G.HilbertState) :=
  G.massCoordinates.toContinuousLinearEquiv.arrowCongr G.massCoordinates.toContinuousLinearEquiv

theorem hilbertConjugate_encode
    (B : (CartesianInteriorIndex G.count → ℝ) →L[ℝ] (CartesianInteriorIndex G.count → ℝ))
    (f : CartesianInteriorIndex G.count → ℝ) :
    G.hilbertConjugate B (G.massCoordinates f) = G.massCoordinates (B f) := by
  change G.massCoordinates (B (G.massCoordinates.symm (G.massCoordinates f))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem hilbertConjugate_pairing
    (B : (CartesianInteriorIndex G.count → ℝ) →L[ℝ] (CartesianInteriorIndex G.count → ℝ))
    (f k : CartesianInteriorIndex G.count → ℝ) :
    inner ℝ (G.massCoordinates f) (G.hilbertConjugate B (G.massCoordinates k)) =
      G.nodePair f (B k) := by
  rw [G.hilbertConjugate_encode]
  exact G.massCoordinates_inner _ _

/-- The squared weight multiplier on the mass Hilbert space at time t. -/
@[expose] def hilbertTest (ρ : SpatialCoordinates d → ℝ) (w : TimeWeight) (τ η t : ℝ) :
    G.HilbertState →L[ℝ] G.HilbertState := G.hilbertConjugate (G.testOperator ρ w τ η t)

/-- The derivative of the squared weight operator on the mass Hilbert space at time t. -/
@[expose] def hilbertTestDerivative (ρ : SpatialCoordinates d → ℝ) {w : TimeWeight} {g : TimeGrid}
    {β : ℝ} (H : TimeWeightRegularity w g β) (τ η t : ℝ) : G.HilbertState →L[ℝ] G.HilbertState :=
  G.hilbertConjugate (G.testDerivative ρ H τ η t)

theorem hilbertTest_hasDeriv (ρ : SpatialCoordinates d → ℝ) {w : TimeWeight} {g : TimeGrid}
    {β : ℝ} (H : TimeWeightRegularity w g β) (τ η : ℝ) {t : ℝ} (ht : t ∈ Icc 0 g.period) :
    HasDerivWithinAt (G.hilbertTest ρ w τ η) (G.hilbertTestDerivative ρ H τ η t)
      (Icc 0 g.period) t :=
  G.hilbertConjugate.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (G.testOperator_hasDeriv ρ H τ η ht)

theorem hilbertTest_pairing_hasDeriv (ρ : SpatialCoordinates d → ℝ) {w : TimeWeight} {g : TimeGrid}
    {β : ℝ} (H : TimeWeightRegularity w g β) (τ η : ℝ) {t : ℝ} (ht : t ∈ Icc 0 g.period)
    (z : G.HilbertState) :
    HasDerivWithinAt (fun s => inner ℝ z (G.hilbertTest ρ w τ η s z))
      (inner ℝ z (G.hilbertTestDerivative ρ H τ η t z)) (Icc 0 g.period) t := by
  have hz := hasDerivWithinAt_const t (Icc 0 g.period) z
  have hp := (G.hilbertTest_hasDeriv ρ H τ η ht).clm_apply hz
  simpa only [map_zero, zero_add, inner_zero_left, add_zero] using hz.inner ℝ hp

theorem hilbertTest_endpoints (ρ : SpatialCoordinates d → ℝ) {w : TimeWeight} {g : TimeGrid}
    {β : ℝ} (H : TimeWeightRegularity w g β) (τ η : ℝ) :
    G.hilbertTest ρ w τ η 0 = G.hilbertTest ρ w τ η g.period :=
  congrArg G.hilbertConjugate (G.testOperator_endpoints ρ H τ η)

theorem hilbertTest_symmetric (ρ : SpatialProfile (volume.restrict G.domain)) (w : TimeWeight)
    (τ η t : ℝ) (v z : G.HilbertState) :
    inner ℝ v (G.hilbertTest ρ.value w τ η t z) = inner ℝ z (G.hilbertTest ρ.value w τ η t v) := by
  obtain ⟨f, rfl⟩ := G.massCoordinates.surjective v
  obtain ⟨k, rfl⟩ := G.massCoordinates.surjective z
  unfold hilbertTest
  rw [G.hilbertConjugate_pairing, G.hilbertConjugate_pairing, G.testOperator_diagonal,
    G.testOperator_diagonal, G.diagonalTest_symmetric]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hilbertTest_nonneg (ρ : SpatialProfile (volume.restrict G.domain)) (w : TimeWeight)
    (τ η t : ℝ) (z : G.HilbertState) : 0 ≤ inner ℝ z (G.hilbertTest ρ.value w τ η t z) := by
  obtain ⟨f, rfl⟩ := G.massCoordinates.surjective z
  unfold hilbertTest
  rw [G.hilbertConjugate_pairing, G.testOperator_diagonal, G.diagonalTest_pair]
  exact sq_nonneg _

end TensorGrid

namespace ChartFamily

/-- In mass coordinates a single constant controls the squared test and its time derivative,
uniformly over the chart grids and the time and signed weight parameters. -/
theorem hilbert_test_time (F : ChartFamily d) {L R β τStar : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hβ : 0 < β) (hτ : 0 ≤ τStar) :
    ∃ C > (0 : ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 < h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ ρ : SpatialProfile (volume.restrict G.domain),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y) →
      (∀ i, |ρ.value (G.node (cartesianInteriorLatticeIndex N i))| ≤ R) →
      ∀ (w : TimeWeight) (g : TimeGrid) (H : TimeWeightRegularity w g β) (τ η t : ℝ),
      |τ| ≤ τStar → |η| = 1 → t ∈ Icc 0 g.period → h * w.q t ≤ 1 →
      let σ := (ρ.scaled η).multiplier w τ t
      ∀ z : G.HilbertState,
        let P := inner ℝ z (G.hilbertTest ρ.value w τ η t z)
        let Q := (σ.seminorm (G.hilbertReconstruction.RH z)) ^ 2
        Q ≤ C * P ∧ P ≤ C * Q ∧ |inner ℝ z (G.hilbertTestDerivative ρ.value H τ η t z)| ≤
          C * (w.q t * σ.seminorm (G.hilbertReconstruction.RH z)) ^ 2 := by
  obtain ⟨C, hC, HC⟩ := F.physical_test_time hL hR hβ hτ
  refine ⟨C, hC, ?_⟩
  intro N h hh hu G ρ hρ hn w g H τ η t ht he hi hm σ z
  obtain ⟨f, rfl⟩ := G.massCoordinates.surjective z
  dsimp only
  unfold TensorGrid.hilbertTest TensorGrid.hilbertTestDerivative
  rw [G.hilbertReconstruction_RH, G.hilbertConjugate_pairing, G.hilbertConjugate_pairing]
  exact HC N h hh hu ρ hρ hn w g H τ η t ht he hi hm f

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
