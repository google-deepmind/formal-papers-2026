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

public import Papers.arxiv_2610_02983.Spatial.OddReflectionDirichlet

/-! Actual odd extension has quantitative L2 and weak gradient bounds,
uniform in the coordinate face and in the state. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem oddExtendLp_norm_le (hS : MeasurableSet S) (f : Lp ℝ 2 (volume.restrict S))
    (r : Fin d) (c : ℝ) : ‖oddExtendLp hS f r c‖ ≤ 2*‖f‖ := by
  unfold oddExtendLp
  calc
    _ ≤ ‖zeroExtendLp hS f‖+‖coordinateReflectionLp r c (zeroExtendLp hS f)‖ := norm_sub_le _ _
    _ = _ := by rw [coordinateReflectionLp_norm,zeroExtendLp_norm]; ring

theorem WeakSobolevJet.oddExtend_value_norm_le (hS : IsOpen S)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (hu : u ∈ dirichletJetSpace S)
    (r : Fin d) (c : ℝ) : ‖value (oddExtend hS u hu r c)‖ ≤ 2*‖value u‖ := by
  rw [oddExtend,map_sub,reflectCoordinate_value,zeroExtendDirichlet_value]
  exact oddExtendLp_norm_le hS.measurableSet (value u) r c

theorem WeakSobolevJet.oddExtend_gradient_norm_le (hS : IsOpen S)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (hu : u ∈ dirichletJetSpace S)
    (r : Fin d) (c : ℝ) : ‖field 1 (oddExtend hS u hu r c)‖ ≤ 2*‖field 1 u‖ := by
  rw [oddExtend,map_sub]
  calc
    _ ≤ ‖field 1 (zeroExtendDirichlet hS u hu)‖+
      ‖field 1 (reflectCoordinate r c (zeroExtendDirichlet hS u hu))‖ := norm_sub_le _ _
    _ = _ := by rw [reflectCoordinate_gradient_norm,zeroExtendDirichlet_field_norm]; ring

end Papers.arxiv_2610_02983
