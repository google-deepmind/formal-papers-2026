/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs
import all Papers.arxiv_2611_30220.AncillaLogRemainder

/-! The finite remainder for the binary maximally mixed example in Section 6.3. -/
public section
noncomputable section
open Asymptotics Filter

namespace Papers.arxiv_2611_30220.AncillaExamples

private def corrected (n : ℕ) : ℝ :=
  Real.log n - (harmonic n : ℝ) + 1 / (2 * (n : ℝ))

private theorem corrected_step (n : ℕ) (hn : 0 < n) :
    |corrected (n + 1) - corrected n| ≤ 1 / (2 * (n : ℝ) ^ 3) := by
  let u := 1 / (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hlog : Real.log ((n : ℝ) + 1) = Real.log (n : ℝ) + Real.log (1 + u) := by
    rw [← Real.log_mul hn'.ne' (by positivity : 1 + u ≠ 0)]
    congr 1
    dsimp [u]
    field_simp
  let err := Real.log (1 + u) - u + u^2/2
  have herr := AncillaLimit.log_quadratic_error hu
  have hid : corrected (n + 1) - corrected n = err - u^3/(2*(1+u)) := by
    simp only [corrected, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_one, hlog, err]
    dsimp [u]
    field_simp [hn'.ne', show (n : ℝ)+1 ≠ 0 by positivity]
    ring
  have hterm : u^3/(2*(1+u)) ≤ u^3/2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith
  have hbound : |err - u^3/(2*(1+u))| ≤ u^3/2 := by
    apply abs_le.mpr
    constructor
    · linarith [show 0 ≤ err from herr.1]
    · linarith [show err ≤ u^3/3 from herr.2, show 0 ≤ u^3/(2*(1+u)) by positivity,
        show 0 ≤ u^3 by positivity]
  rw [hid]
  convert hbound using 1
  dsimp [u]
  ring

/-- In every dimension d≥1 the remainder after the term 1/(4d) is at most 1/(2d²). -/
theorem harmonic_ancilla_remainder (d : ℕ) (hd : 0 < d) :
    |Real.log 2 - (harmonic (2 * d) : ℝ) + (harmonic d : ℝ) - 1 / (4 * (d : ℝ))| ≤
      1 / (2 * (d : ℝ) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hseg (r : ℕ) : |corrected (d+r) - corrected d| ≤ (r : ℝ) / (2*(d:ℝ)^3) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep := corrected_step (d+r) (by omega)
      have hsmall : 1 / (2*((d+r : ℕ) : ℝ)^3) ≤ 1 / (2*(d:ℝ)^3) := by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
        exact_mod_cast Nat.le_add_right d r
      calc
        |corrected (d+(r+1)) - corrected d| ≤
            |corrected ((d+r)+1) - corrected (d+r)| + |corrected (d+r) - corrected d| := by
          simpa only [Nat.add_assoc] using abs_sub_le (corrected ((d+r)+1))
            (corrected (d+r)) (corrected d)
        _ ≤ 1 / (2*(d:ℝ)^3) + (r : ℝ) / (2*(d:ℝ)^3) := add_le_add (hstep.trans hsmall) ih
        _ = _ := by push_cast; ring
  have hlog := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hd'.ne'
  have he : corrected (d+d) - corrected d =
      Real.log 2 - (harmonic (2*d) : ℝ) + (harmonic d : ℝ) - 1 / (4*(d:ℝ)) := by
    rw [← two_mul, corrected, corrected, Nat.cast_mul, Nat.cast_ofNat, hlog]
    field_simp
    ring
  rw [← he]
  convert hseg d using 1
  field_simp

/-- The asymptotic expansion in Section 6.3, with dimension tending to infinity. -/
theorem harmonic_ancilla_asymptotic :
    (fun d : ℕ ↦ Real.log 2 - (harmonic (2 * d) : ℝ) + (harmonic d : ℝ) - 1 / (4 * (d : ℝ)))
      =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
  refine isBigO_iff.mpr ⟨1/2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (d : ℝ)^2)]
  calc
    _ ≤ 1/(2*(d:ℝ)^2) := harmonic_ancilla_remainder d hd
    _ = _ := by ring

end Papers.arxiv_2611_30220.AncillaExamples
