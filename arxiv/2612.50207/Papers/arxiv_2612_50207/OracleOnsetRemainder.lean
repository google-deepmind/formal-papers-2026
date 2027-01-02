/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleOnset
import Mathlib.Tactic

/-! # Remainders in the overlap and signal expansions in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

private theorem scaleRoot_expansion {g : ℝ} (hg : 0 < g) :
    ∃ B : ℝ → ℝ, Continuous B ∧ ∀ z, oracleScaleRoot g z = Real.sqrt g + z/2 + z^2 * B z := by
  let B := fun z : ℝ ↦ 1/(2*(Real.sqrt (z^2+4*g)+2*Real.sqrt g))
  have hs := Real.sqrt_pos.2 hg
  refine ⟨B, ?_, ?_⟩
  · dsimp [B]
    fun_prop (disch := intro z; positivity)
  · intro z
    have hw := Real.sq_sqrt (by positivity : 0 ≤ z^2+4*g)
    have hg' := Real.sq_sqrt hg.le
    have hn : Real.sqrt (z^2+4*g)+2*Real.sqrt g ≠ 0 := by positivity
    unfold oracleScaleRoot B
    field_simp
    nlinarith only [hw, hg']

/-- In the coordinate `z=√k`, the overlap equals the first two terms in Appendix A.1
plus a cubic remainder with continuous coefficient. -/
theorem oracleOverlap_expansion {g : ℝ} (hg : 0 < g) :
    ∃ B : ℝ → ℝ, Continuous B ∧ ∀ z ≥ 0, z / oracleScaleRoot g z =
      z / Real.sqrt g - z^2/(2*g) + z^3*B z := by
  obtain ⟨A,hA,hP⟩ := scaleRoot_expansion hg
  refine ⟨fun z ↦ A z / g, hA.div_const g, ?_⟩
  intro z hz
  have hp : 0 < oracleScaleRoot g z := by unfold oracleScaleRoot; positivity
  have hroot : oracleScaleRoot g z * (oracleScaleRoot g z - z) = g := by
    unfold oracleScaleRoot
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ z^2+4*g)]
  have hs : Real.sqrt g/g = 1 / Real.sqrt g := by
    apply (div_eq_div_iff hg.ne' (Real.sqrt_pos.2 hg).ne').mpr
    nlinarith only [Real.sq_sqrt hg.le]
  calc
    z / oracleScaleRoot g z = z * (oracleScaleRoot g z - z) / g := by
      apply (div_eq_div_iff hp.ne' hg.ne').mpr
      rw [mul_assoc, mul_comm (oracleScaleRoot g z - z), hroot]
    _ = z*(Real.sqrt g/g) - z^2/(2*g) + z^3*(A z/g) := by rw [hP]; ring
    _ = _ := by rw [hs]; ring

/-- In the same coordinate, the scalar signal has a quadratic remainder with continuous
coefficient. This yields the `O(k)` remainder in Appendix A.1. -/
theorem oracleScalarSignal_expansion {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    ∃ B : ℝ → ℝ, Continuous B ∧ ∀ z, oracleScalarSignal g k z =
      Real.sqrt (g*k) + ((Real.sqrt g + Real.sqrt k)/2)*z + z^2*B z := by
  obtain ⟨A,hA,hg'⟩ := scaleRoot_expansion hg
  obtain ⟨C,hC,hk'⟩ := scaleRoot_expansion hk
  let d := Real.sqrt g * Real.sqrt k
  let D := (Real.sqrt g + Real.sqrt k)/2
  let B := fun z : ℝ ↦ (Real.sqrt g*C z + Real.sqrt k*A z +
    (1/2 + z*A z)*(1/2 + z*C z) - d - D*z)/(1+z^2)
  refine ⟨B, ?_, ?_⟩
  · dsimp [B]
    fun_prop (disch := intro z; positivity)
  · intro z
    rw [oracleScalarSignal, hg', hk', Real.sqrt_mul hg.le]
    dsimp [B, d, D]
    field_simp
    ring

end Papers.arxiv_2612_50207
