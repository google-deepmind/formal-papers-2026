/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   A sharp free-time criterion for Euler ejections (v1, December 2026).
   Ryan Duff, research direction. AI-assisted research, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/euler-ejections-v1
   Source text licensed where applicable under CC BY 4.0, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: AI-generated Lean formalization and package adaptation.
   Adapted from flyryan/three-body-lean, aec71ef. See README.md for provenance.
   No endorsement implied.
-/

public import Papers.EulerEjections.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Exact planar examples at and below the threshold -/
public section
noncomputable section
namespace Papers.EulerEjections

open scoped RealInnerProductSpace

/-- Positive masses and gravity, a pair of perpendicular directions, and a genuine
expanding ray from collision with an arbitrary positive duration. -/
theorem planar_test {m h T : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (ht : 0 < T) :
    let F := Outer.gaps hm one_pos
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    F.Least h T (F.line (Clock.r F.frame.U_pos hh) (Clock.v F.frame.U_pos hh) e) ↔
      55 / 4 ≤ m := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖n‖ = 1 := by simp [n]
  have hen : ⟪e, n⟫ = 0 := by simp [e, n, EuclideanSpace.inner_single_left]
  exact Outer.sharp hm one_pos hh ht he hn hen

/-- Equality at positive energy, with unit gravity and unit duration. -/
theorem critical :
    let F := Outer.gaps (show (0 : ℝ) < 55 / 4 by norm_num) one_pos
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    F.Least 1 1 (F.line (Clock.r F.frame.U_pos zero_le_one)
      (Clock.v F.frame.U_pos zero_le_one) e) :=
  (planar_test (show (0 : ℝ) < 55 / 4 by norm_num) zero_le_one one_pos).mpr le_rfl

/-- A subcritical middle mass with the same energy, gravity and duration. -/
theorem subcritical :
    let F := Outer.gaps (show (0 : ℝ) < 13 by norm_num) one_pos
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ¬ F.Least 1 1 (F.line (Clock.r F.frame.U_pos zero_le_one)
      (Clock.v F.frame.U_pos zero_le_one) e) :=
  mt (planar_test (show (0 : ℝ) < 13 by norm_num) zero_le_one one_pos).mp (by norm_num)

end Papers.EulerEjections
