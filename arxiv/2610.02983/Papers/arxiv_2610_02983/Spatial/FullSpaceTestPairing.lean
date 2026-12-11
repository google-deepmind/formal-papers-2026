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

public import Papers.arxiv_2610_02983.Spatial.ReflectionTest
public import Papers.arxiv_2610_02983.Spatial.SmoothBoundaryDirichlet

/-! Exact full-space and restricted pairings of the same weak jets and tests. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem zeroExtendLp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hS : MeasurableSet S)
    (u : Lp E 2 (volume.restrict S)) (v : Lp E 2 (volume : Measure (SpatialCoordinates d))) :
    inner ℝ (zeroExtendLp hS u) v=inner ℝ u (Physical.restrictRegionLp S v) := by
  rw [← Physical.restrictRegion_adjoint S hS,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem WeakSobolevJet.zeroExtendDirichlet_pairing (hS : IsOpen S)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (hu : u ∈ dirichletJetSpace S)
    (v : WeakSobolevJet d 1 volume univ) :
    weakGradientPairing (zeroExtendDirichlet hS u hu) v=
      weakGradientPairing u (restrictDomain S v) :=
  zeroExtendLp_inner hS.measurableSet _ _

theorem SpatialTest.fullJet_eq_zeroExtend (hS : IsOpen S) (φ : SpatialTest S) :
    φ.fullJet=WeakSobolevJet.zeroExtendDirichlet hS φ.sobolevJet (test_mem_dirichletJetSpace S φ)
      := by
  apply WeakSobolevJet.value_injective isOpen_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
  exact Lp.ext (φ.fullJet_value_ae.trans (φ.zeroExtendDirichlet_value_ae hS).symm)

private theorem gradient_pairing_symm {S : Set (SpatialCoordinates d)}
    {μ : Measure (SpatialCoordinates d)} [IsFiniteMeasureOnCompacts μ]
    (u v : WeakSobolevJet d 1 μ S) :
    weakGradientPairing u v = weakGradientPairing v u := by
  exact real_inner_comm (WeakSobolevJet.field 1 v) (WeakSobolevJet.field 1 u)

theorem SpatialTest.fullJet_pairing (hS : IsOpen S) (φ : SpatialTest S)
    (u : WeakSobolevJet d 1 volume univ) :
    weakGradientPairing u φ.fullJet=weakGradientPairing
        (WeakSobolevJet.restrictDomain S u) φ.sobolevJet := by
  calc
    _ = weakGradientPairing φ.fullJet u := gradient_pairing_symm _ _
    _ = _ := congrArg (fun v => weakGradientPairing v u) (φ.fullJet_eq_zeroExtend hS)
    _ = _ := WeakSobolevJet.zeroExtendDirichlet_pairing hS _ _ u
    _ = _ := gradient_pairing_symm _ _

theorem SpatialTest.fullJet_inner (hS : IsOpen S) (φ : SpatialTest S)
    (f : Lp ℝ 2 (volume : Measure (SpatialCoordinates d))) :
    inner ℝ f (WeakSobolevJet.value φ.fullJet)=
      inner ℝ (Physical.restrictRegionLp S f) (φ.toLp (volume.restrict S)) := by
  rw [φ.fullJet_eq_zeroExtend hS,WeakSobolevJet.zeroExtendDirichlet_value,φ.sobolevJet_value,
    real_inner_comm,zeroExtendLp_inner,real_inner_comm]

theorem SpatialTest.fullJet_boundary_mem (hS : IsOpen S) (hconv : Convex ℝ S)
    (hb : Bornology.IsBounded S) (hne : S.Nonempty)
    (φ : SpatialTest (univ : Set (SpatialCoordinates d)))
    (hzero : ∀ x ∈ frontier S, φ.value x = 0) :
    WeakSobolevJet.restrictDomain S φ.fullJet ∈ dirichletJetSpace S := by
  apply smooth_boundary_zero_mem_dirichletJetSpace hS hconv hb hne φ hzero
  rw [WeakSobolevJet.restrictDomain_value]
  exact (Physical.restrictRegionLp_ae S _).trans (φ.fullJet_value_ae.filter_mono ae_restrict_le)

end Papers.arxiv_2610_02983
