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

public import Papers.arxiv_2610_02983.Spatial.WeakDerivativeBoundedTest

/-! Uniform L² derivative bounds survive distributional limits. The
integration-by-parts identities need only hold eventually for each test,
so that inner domain exhaustions are covered without extending H² jets. -/
public noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem exists_weakSpatialDerivative_of_test_limits (hS : IsOpen S)
    (u : Lp ℝ 2 (volume.restrict S)) (U V : ℕ → Lp ℝ 2 (volume.restrict S))
    (i : Fin d) {C : ℝ} (hC : 0 ≤ C)
    (hlim : ∀ φ : SpatialTest S, Tendsto
      (fun n => inner ℝ (U n)
        (φ.derivativeLp (volume.restrict S) (EuclideanSpace.basisFun (Fin d) ℝ i)))
      atTop (𝓝 (inner ℝ u (φ.derivativeLp (volume.restrict S) (EuclideanSpace.basisFun
          (Fin d) ℝ i)))))
    (hweak : ∀ φ : SpatialTest S, ∀ᶠ n in atTop,
      inner ℝ (U n) (φ.derivativeLp (volume.restrict S) (EuclideanSpace.basisFun (Fin d) ℝ i)) =
        -inner ℝ (V n) (φ.toLp (volume.restrict S)))
    (hbound : ∀ᶠ n in atTop, ‖V n‖ ≤ C) :
    ∃ v : Lp ℝ 2 (volume.restrict S), ‖v‖ ≤ C ∧
      IsWeakSpatialDerivative (volume.restrict S) S (EuclideanSpace.basisFun (Fin d) ℝ i) u v := by
  apply exists_weakSpatialDerivative_of_test_bound hS u i hC
  intro φ
  apply le_of_tendsto (hlim φ).abs
  filter_upwards [hweak φ,hbound] with n hn hb
  rw [hn,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem exists_weakSpatialDerivative_of_strong_limit_bounded (hS : IsOpen S)
    (u : Lp ℝ 2 (volume.restrict S)) (U V : ℕ → Lp ℝ 2 (volume.restrict S))
    (i : Fin d) {C : ℝ} (hC : 0 ≤ C)
    (hlim : Tendsto U atTop (𝓝 u))
    (hweak : ∀ n, IsWeakSpatialDerivative (volume.restrict S) S
      (EuclideanSpace.basisFun (Fin d) ℝ i) (U n) (V n))
    (hbound : ∀ᶠ n in atTop, ‖V n‖ ≤ C) :
    ∃ v : Lp ℝ 2 (volume.restrict S), ‖v‖ ≤ C ∧
      IsWeakSpatialDerivative (volume.restrict S) S (EuclideanSpace.basisFun (Fin d) ℝ i) u v :=
  exists_weakSpatialDerivative_of_test_limits hS u U V i hC
    (fun _ => hlim.inner tendsto_const_nhds)
    (fun φ => Eventually.of_forall fun n => hweak n φ) hbound

end Papers.arxiv_2610_02983
