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

public import Papers.arxiv_2610_02983.Spatial.FullSpaceTestPairing

/-! Odd reflection of the original weak Dirichlet solution satisfies the
reflected equation wherever the actual odd tests vanish on the old boundary. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S T : Set (SpatialCoordinates d)}

/-- Subtracts the reflected zero extension of a Dirichlet jet from its zero extension. -/
@[expose] def WeakSobolevJet.oddExtend (hS : IsOpen S)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (hu : u ∈ dirichletJetSpace S)
    (r : Fin d) (c : ℝ) : WeakSobolevJet d 1 volume univ :=
  zeroExtendDirichlet hS u hu-reflectCoordinate r c (zeroExtendDirichlet hS u hu)

/-- Subtracts the reflected zero extension of an L² function from its zero extension. -/
@[expose] def oddExtendLp (hS : MeasurableSet S) (f : Lp ℝ 2 (volume.restrict S))
    (r : Fin d) (c : ℝ) : Lp ℝ 2 (volume : Measure (SpatialCoordinates d)) :=
  zeroExtendLp hS f-coordinateReflectionLp r c (zeroExtendLp hS f)

private theorem reflected_difference_pairing (r : Fin d) (c : ℝ)
    (u v : WeakSobolevJet d 1 volume univ) :
    weakGradientPairing (u - WeakSobolevJet.reflectCoordinate r c u) v =
      weakGradientPairing u (v - WeakSobolevJet.reflectCoordinate r c v) := by
  rw [map_sub, sub_apply, map_sub, WeakSobolevJet.reflectCoordinate_gradient_adjoint]

theorem oddExtend_poisson_full_test (hS : IsOpen S) (hconv : Convex ℝ S)
    (hb : Bornology.IsBounded S) (hne : S.Nonempty)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (hu : u ∈ dirichletJetSpace S)
    (f : Lp ℝ 2 (volume.restrict S)) (hf : IsWeakNegativeLaplacian u f)
    (r : Fin d) (c : ℝ) (φ : SpatialTest T)
    (hzero : ∀ x ∈ frontier S, (φ.oddReflectionTest r c).value x = 0) :
    weakGradientPairing (WeakSobolevJet.oddExtend hS u hu r c) φ.fullJet=
      inner ℝ (oddExtendLp hS.measurableSet f r c) (WeakSobolevJet.value φ.fullJet) := by
  have htest := (φ.oddReflectionTest r c).fullJet_boundary_mem hS hconv hb hne hzero
  have hp := (isWeakNegativeLaplacian_iff_dirichlet hS u f).mp hf _ htest
  have he : weakGradientPairing (WeakSobolevJet.oddExtend hS u hu r c) φ.fullJet=
      weakGradientPairing u (WeakSobolevJet.restrictDomain S (φ.oddReflectionTest r c).fullJet)
        := by
    let u₀ := WeakSobolevJet.zeroExtendDirichlet hS u hu
    exact (reflected_difference_pairing r c u₀ φ.fullJet).trans
      ((congrArg (fun v => weakGradientPairing u₀ v) (φ.oddReflectionTest_fullJet r c).symm).trans
        (WeakSobolevJet.zeroExtendDirichlet_pairing hS u hu (φ.oddReflectionTest r c).fullJet))
  rw [he,hp,WeakSobolevJet.restrictDomain_value,← zeroExtendLp_inner hS.measurableSet,
    φ.oddReflectionTest_fullJet,map_sub,WeakSobolevJet.reflectCoordinate_value,
    inner_sub_right,oddExtendLp,inner_sub_left,coordinateReflectionLp_inner]

theorem oddExtend_isWeakNegativeLaplacian (hS : IsOpen S) (hT : IsOpen T)
    (hconv : Convex ℝ S) (hb : Bornology.IsBounded S) (hne : S.Nonempty)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (hu : u ∈ dirichletJetSpace S)
    (f : Lp ℝ 2 (volume.restrict S)) (hf : IsWeakNegativeLaplacian u f)
    (r : Fin d) (c : ℝ)
    (htest : ∀ φ : SpatialTest T, ∀ x ∈ frontier S, (φ.oddReflectionTest r c).value x = 0) :
    IsWeakNegativeLaplacian (WeakSobolevJet.restrictDomain T (WeakSobolevJet.oddExtend hS u hu r c))
      (Physical.restrictRegionLp T (oddExtendLp hS.measurableSet f r c)) := by
  intro φ
  rw [← φ.fullJet_pairing hT,← φ.fullJet_inner hT]
  exact oddExtend_poisson_full_test hS hconv hb hne u hu f hf r c φ (htest φ)

end Papers.arxiv_2610_02983
