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

public import Papers.arxiv_2610_02983.Spatial.DirichletExtensionPairing
public import Papers.arxiv_2610_02983.Spatial.WeakLaplacianLimit

/-! Restricting an actual weak Poisson solution preserves the same load.
Only tests compactly supported in the smaller open set are transferred. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S T : Set (SpatialCoordinates d)}

theorem IsWeakNegativeLaplacian.restrictSubdomain (hS : IsOpen S) (hT : IsOpen T)
    (hTS : T ⊆ S) {u : WeakSobolevJet d 1 (volume.restrict S) S}
    {f : Lp ℝ 2 (volume.restrict S)} (h : IsWeakNegativeLaplacian u f) :
    IsWeakNegativeLaplacian (WeakSobolevJet.restrictSubdomain hTS u) (subdomainLp hTS f) := by
  intro φ
  have he := congrArg WeakSobolevJet.value (WeakSobolevJet.extendDirichlet_test hS hT hTS φ)
  rw [WeakSobolevJet.extendDirichlet_value,SpatialTest.sobolevJet_value,
      SpatialTest.sobolevJet_value] at he
  change subdomainZeroExtend S hT.measurableSet (φ.toLp (volume.restrict T)) =
    (φ.monoDomain hTS).toLp (volume.restrict S) at he
  calc
    _ = weakGradientPairing φ.sobolevJet (WeakSobolevJet.restrictSubdomain hTS u) := by
      simp only [weakGradientPairing_apply]
      exact real_inner_comm _ _
    _ = weakGradientPairing (WeakSobolevJet.extendDirichlet S hT φ.sobolevJet
        (test_mem_dirichletJetSpace T φ)) u :=
      (WeakSobolevJet.extendDirichlet_pairing hT hTS _ _ u).symm
    _ = weakGradientPairing (φ.monoDomain hTS).sobolevJet u := by
      rw [WeakSobolevJet.extendDirichlet_test hS hT hTS]
      rfl
    _ = weakGradientPairing u (φ.monoDomain hTS).sobolevJet := by
      simp only [weakGradientPairing_apply]
      exact real_inner_comm _ _
    _ = inner ℝ f ((φ.monoDomain hTS).toLp (volume.restrict S)) := h _
    _ = inner ℝ (subdomainLp hTS f) (φ.toLp (volume.restrict T)) := by
      rw [← he]
      calc
        _ = inner ℝ (subdomainZeroExtend S hT.measurableSet (φ.toLp (volume.restrict T))) f :=
          real_inner_comm _ _
        _ = inner ℝ (φ.toLp (volume.restrict T)) (subdomainLp hTS f) :=
          subdomainZeroExtend_inner hT.measurableSet hTS _ _
        _ = _ := real_inner_comm _ _

end Papers.arxiv_2610_02983
