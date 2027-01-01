/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The scalar envelope for an allowed word

The two choices of the alignment parameter depend only on the word's
aggregate defect d. Homogeneous coordinates cover both closed intervals,
including their endpoints. Subtraction of the stated coefficient floors
before expansion makes the two positivity checks purely rational.
-/

noncomputable section
namespace QuantumLearning.WordContour

/-- Phase cost after diluting all the overlaps by the same fraction. -/
def phi (v : ℝ) : ℝ :=
  max 1 (2*v) / (1 - min (1/2) v / 3)^3

/-- Right hand side of the bound on the sum of the joint costs. -/
def cost (l c q d : ℝ) : ℝ :=
  1/(4*(499/500)) + 1/l * phi (c*d^2) + q^2 / Real.sqrt (499/500) * d - d^2

/-- Homogenization of the degree-eight polynomial with d = p/t. -/
def cert (l c a p t : ℝ) : ℝ :=
  (1299/1000*t^2 + p^2 - a*p*t) * (t^2 - c*p^2/3)^3 - 1/l*t^8

private def monomials (u v : ℝ) : ℝ :=
  u^8 + u^7*v + u^6*v^2 + u^5*v^3 + u^4*v^4 + u^3*v^5 + u^2*v^6 + u*v^7 + v^8

theorem left_certificate {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ cert (4/5) (2/5) (251/1000) (9/8*v) (u+v) := by
  have hf : 0 ≤ 541/160000 * monomials u v := by unfold monomials; positivity
  refine hf.trans (sub_nonneg.mp ?_)
  unfold cert monomials
  ring_nf
  positivity

theorem right_certificate {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ cert (8/17) (2/17) (63/1000) (9/8*u + 21/10*v) (u+v) := by
  have hf : 0 ≤ 400854227/25758269440 * monomials u v := by unfold monomials; positivity
  refine hf.trans (sub_nonneg.mp ?_)
  unfold cert monomials
  ring_nf
  positivity

private theorem cost_bound {l c q a d : ℝ} (hd : 0 ≤ d)
    (ha : q ^ 2 / Real.sqrt (499 / 500) ≤ a) :
    cost l c q d ≤ 251/1000 + 1/l * phi (c*d^2) + a*d - d^2 := by
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right ha hd]

private theorem small_loss {l c q a d : ℝ} (hd : 0 ≤ d)
    (ha : q ^ 2 / Real.sqrt (499 / 500) ≤ a) (hc : c * d ^ 2 ≤ 1 / 2)
    (hp : 0 ≤ cert l c a d 1) : cost l c q d ≤ 31/20 := by
  refine (cost_bound hd ha).trans ?_
  rw [phi, max_eq_left (by linarith only [hc] : 2*(c*d^2) ≤ 1), min_eq_right hc,
    ← mul_div_assoc, mul_one]
  have hz : 0 < (1 - c*d^2/3)^3 := pow_pos (by linarith only [hc]) _
  have hh : 1/l / (1 - c*d^2/3)^3 ≤ 1299/1000 + d^2 - a*d := by
    rw [div_le_iff₀ hz]
    unfold cert at hp
    simpa only [one_pow, mul_one] using sub_nonneg.mp hp
  linarith only [hh]

theorem left_cost {d : ℝ} (hd : 0 ≤ d) (hx : d ≤ 9 / 8) :
    cost (4/5) (2/5) (1/2) d ≤ 31/20 := by
  have ha : (1/2)^2 / Real.sqrt (499/500) ≤ 251/1000 := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rcases le_total (2/5*d^2) (1/2) with hc | hc
  · refine small_loss hd ha hc ?_
    have h := left_certificate (u := 1 - 8/9*d) (v := 8/9*d) (by linarith) (by positivity)
    rwa [sub_add_cancel, show 9/8*(8/9*d) = d by ring] at h
  · refine (cost_bound hd ha).trans ?_
    rw [phi, min_eq_left hc, max_eq_right (by linarith only [hc] : 1 ≤ 2*(2/5*d^2))]
    ring_nf
    linarith only [hx, pow_le_pow_left₀ hd hx 2]

theorem right_cost {d : ℝ} (hx : 9 / 8 ≤ d) :
    cost (8/17) (2/17) (1/4) d ≤ 31/20 := by
  have hd : 0 ≤ d := by linarith
  have ha : (1/4)^2 / Real.sqrt (499/500) ≤ 63/1000 := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rcases le_total (2/17*d^2) (1/2) with hc | hc
  · refine small_loss hd ha hc ?_
    let u := (21/10-d)/(21/10-9/8)
    let v := (d-9/8)/(21/10-9/8)
    have hu : 0 ≤ u := by
      have hd' : d ≤ 21/10 := le_of_sq_le_sq (by linarith only [hc]) (by norm_num)
      exact div_nonneg (sub_nonneg.mpr hd') (by norm_num)
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx) (by norm_num)
    have h := right_certificate hu hv
    rwa [show u+v = 1 by unfold u v; ring, show 9/8*u + 21/10*v = d by unfold u v; ring] at h
  · refine (cost_bound hd ha).trans ?_
    rw [phi, min_eq_left hc, max_eq_right (by linarith only [hc] : 1 ≤ 2*(2/17*d^2))]
    ring_nf
    linarith only [hd, sq_nonneg (d-1/4)]

/-- The two candidate bounds must hold at the same d. -/
theorem word_cost {K d : ℝ} (hd : 0 ≤ d)
    (hl : K ≤ cost (4 / 5) (2 / 5) (1 / 2) d)
    (hr : K ≤ cost (8 / 17) (2 / 17) (1 / 4) d) : K ≤ 31 / 20 := by
  rcases le_total d (9/8) with hx | hx
  · exact hl.trans (left_cost hd hx)
  · exact hr.trans (right_cost hx)

/-- Four Taylor degrees followed by a rational bound for the remainder. -/
theorem exp_bound : Real.exp ((31/20)*(444/1075)) < 19/10 := by
  refine lt_of_le_of_lt (Real.exp_bound' (n := 5) (by norm_num) (by norm_num) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem factor_ten {M J : ℝ} (hM : 0 < M)
    (hj : 1 + J / 4 * (3 / (5 * M)) ^ 2 ≤ Real.exp ((31 / 20) * (444 / 1075))) :
    J < 10*M^2 := by
  have h := hj.trans_lt exp_bound
  field_simp at h
  linarith only [h]

end QuantumLearning.WordContour

end

end Papers.quantum_learning_and_measurement
