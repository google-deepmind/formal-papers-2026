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

public import Papers.arxiv_2610_02983.Spatial.DirichletDistribution

/-! The actual distributional Laplacian survives weak gradient limits.
Its L² right side is uniquely determined by all original smooth tests. -/
public noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace Papers.arxiv_2610_02983.IsWeakNegativeLaplacian
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem unique_rhs (hS : IsOpen S) {u : WeakSobolevJet d 1 (volume.restrict S) S}
    {f g : Lp ℝ 2 (volume.restrict S)} (hf : IsWeakNegativeLaplacian u f)
    (hg : IsWeakNegativeLaplacian u g) : f=g := by
  apply sub_eq_zero.mp
  apply spatial_eq_zero_of_tests hS (ae_restrict_mem hS.measurableSet)
  intro φ
  rw [inner_sub_left]
  rw [← hf φ,← hg φ,sub_self]

theorem of_weak_gradient_limit
    (u : WeakSobolevJet d 1 (volume.restrict S) S)
    (U : ℕ → WeakSobolevJet d 1 (volume.restrict S) S) (f : Lp ℝ 2 (volume.restrict S))
    (hlim : ∀ z : Lp (DerivativeFiber d 1) 2 (volume.restrict S),
      Tendsto (fun n => inner ℝ (WeakSobolevJet.field 1 (U n)) z) atTop
        (𝓝 (inner ℝ (WeakSobolevJet.field 1 u) z)))
    (hid : ∀ φ : SpatialTest S, ∀ᶠ n in atTop,
      weakGradientPairing (U n) φ.sobolevJet = inner ℝ f (φ.toLp (volume.restrict S))) :
    IsWeakNegativeLaplacian u f := by
  intro φ
  have ht : Tendsto (fun n => weakGradientPairing (U n) φ.sobolevJet) atTop
      (𝓝 (weakGradientPairing u φ.sobolevJet)) := hlim (WeakSobolevJet.field 1 φ.sobolevJet)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (hid φ)))

end Papers.arxiv_2610_02983.IsWeakNegativeLaplacian
