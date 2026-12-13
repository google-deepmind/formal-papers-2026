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

public import Papers.EulerEjections.Examples

/-! # Theorem 1 in the original relative coordinates -/
public section
namespace Papers.EulerEjections
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e n : E} {h T : ℝ}

/-- One balanced frame per mass triple suffices simultaneously for all nonnegative
energies and all positive durations. -/
theorem all_masses (M : Masses) (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) :
    ∃ F : Gaps, M.Represents F ∧ ∀ {h T : ℝ} (hh : 0 ≤ h), 0 < T →
      (F.Least h T (F.line (Clock.r F.frame.U_pos hh) (Clock.v F.frame.U_pos hh) e) ↔
        8 * F.frame.L ≤ 9 * F.frame.U) := by
  obtain ⟨F, hF⟩ := M.exists_euler
  exact ⟨F, hF, fun hh ht => F.all_energies hh ht he hn hen⟩

/-- Strict failure gives a cheaper physical competitor at exactly the same time,
with both physical endpoint gaps preserved. -/
theorem same_duration (F : Gaps) (hh : 0 ≤ h) (ht : 0 < T)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0)
    (bad : 9 * F.frame.U < 8 * F.frame.L) :
    let R := F.line (Clock.r F.frame.U_pos hh) (Clock.v F.frame.U_pos hh) e
    ∃ Q : Euler.Path E, F.Admissible h T Q ∧
      Q.x 0 = R.x 0 ∧ Q.y 0 = R.y 0 ∧ Q.x T = R.x T ∧ Q.y T = R.y T ∧
      F.integral h T Q < F.integral h T R := by
  obtain ⟨P, hp, hx, hy, hxT, hyT, hlt⟩ :=
    F.frame.destabilize (not_le.mpr bad) he hn hen
      (Clock.ray F.frame.U_pos hh ht) (Clock.collision _ _)
  dsimp only
  rw [← F.write_axis]
  refine ⟨F.write P, F.forward hp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Gaps.write, Euler.axis, hx, hy]
  · simp only [Gaps.write, Euler.axis, hx, hy]
  · simp only [Gaps.write, Euler.axis, hxT, hyT]
  · simp only [Gaps.write, Euler.axis, hxT, hyT]
  · rwa [F.integral_eq, F.integral_eq]

end Papers.EulerEjections
