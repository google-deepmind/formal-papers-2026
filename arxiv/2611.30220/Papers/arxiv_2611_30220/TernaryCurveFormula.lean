/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.ClassicalErrorCurve
import Papers.arxiv_2611_30220.CounterexampleIntegral

/-! The repeated-coordinate logarithm formula for the ternary curve used in Table A1. -/
public section
noncomputable section
open MeasureTheory Set
namespace Papers.arxiv_2611_30220.TernaryIntervals
open Papers.arxiv_2611_30220.ClassicalCurve Papers.arxiv_2611_30220.QuantumCounterexample
open Representations

private theorem repeat_kernel {b s : ℝ} (hb : 0 < b) (hb' : b < 1 / 3) (hs : 0 < s) :
    let a := 1-2*b
    let A := a^3/(a-b)^2
    s/(1+s) - s/(s+a)*(s/(s+b)*(s/(s+b))) =
    A*diff a 1 s + (1-A)*diff b 1 s + b^3/(a-b)*sqInv b s := by
  dsimp only
  have ha : 0 < s+(1-2*b) := by linarith
  have hd : 0 < 1-2*b-b := by linarith
  have hs' : 0 < s+b := by linarith
  unfold diff sqInv
  field_simp
  ring

/-- For a repeated eigenvalue b, the last rational term is the confluent contribution. -/
theorem ternary_curve_log {b : ℝ} (hb : 0 < b) (hb' : b < 1 / 3) :
    let a := 1-2*b
    let A := a^3/(a-b)^2
    phi 1 (2*b) = -A*Real.log a + (A-1)*Real.log b + b^2/(a-b) := by
  let a := 1-2*b
  let A := a^3/(a-b)^2
  have ha : 0 < a := by dsimp [a]; linarith
  have hA := eval_scale A (eval_diff a 1 ha (by dsimp [a]; linarith))
  have hB := eval_scale (1-A) (eval_diff b 1 hb (by linarith))
  have hC := eval_scale (b^3/(a-b)) (eval_sq b hb)
  have h := eval_add (eval_add hA hB) hC
  let f := fun s : ℝ ↦ A*diff a 1 s + (1-A)*diff b 1 s + b^3/(a-b)*sqInv b s
  have he : phi 1 (2*b) = ∫ s in Ioi (0:ℝ), f s := by
    unfold phi classicalSubentropy matrixSubentropy
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    rw [kernel_diagonal _ _ hs.ne']
    rw [← show s/(1+s) - s/(s+a)*(s/(s+b)*(s/(s+b))) = f s from repeat_kernel hb hb' hs]
    have hsa : 0 < s + (1 - 2 * b) := by linarith [show 0 < s from hs]
    have hsb : 0 < s + b := add_pos hs hb
    simp only [Nat.reduceAdd, extremalVector, Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_div_cancel_left₀, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_option, Fintype.card_fin, Fintype.prod_option, pow_two,
      sub_right_inj, a]; field_simp [hsa.ne', hsb.ne']
  rw [he,show (∫ s in Ioi (0:ℝ), f s) = _ from h.2,Real.log_one]
  dsimp only
  change _ = -A*Real.log a + (A-1)*Real.log b + b^2/(a-b)
  have hd : a-b ≠ 0 := by dsimp [a]; linarith
  field_simp
  ring

end Papers.arxiv_2611_30220.TernaryIntervals
