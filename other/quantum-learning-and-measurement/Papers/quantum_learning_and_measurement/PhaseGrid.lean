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

public import Papers.quantum_learning_and_measurement.Decision

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
Scalar certificates for controlled phase readout and the message lower
bound. Sites are represented by the factors of Decision.lean. No
assumption on the maximum length or the Hilbert dimensions is used here.
-/

namespace QuantumLearning.PhaseGrid
open QuantumLearning.Decision

/-- The phase obtained by taking the nonnegative square root on the
unit circle has no larger real deficit than the polynomial statistic. -/
theorem unit_phase (g a : ℝ) (h : g ^ 2 ≤ 1)
    (ha : 0 ≤ a) (hc : a ^ 2 + ((24 / 25) * g) ^ 2 = 1) :
    1 - (18/25)*g^2 ≤ a := by
  have h2 : (1-(18/25)*g^2)^2 ≤ a^2 := by
    linarith only [valid_statistic g h, hc]
  by_contra! hf
  have hp : 0 < (1-(18/25)*g^2-a)*(1-(18/25)*g^2+a) :=
    mul_pos (sub_pos.mpr hf) (by linarith)
  linarith only [hp, h2]

/-- Taking the real part as large as the polygon permits costs at most
5/6 in total real deficit for the two lists combined. This lemma checks
the remaining calculation, including the comparison to the optimum. -/
theorem grid_lower (p q : List Factor) (k r T : ℝ)
    (hn : 0 ≤ k) (hu : k ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hp : total p = r * k / 16) (hq : total q = r * k / 16)
    (hd : deficit p + deficit q ≤ 5 / 6) (ht : T ≤ 3 * k / 2) :
    r*T/48 ≤ ((product p).2 + (product q).2) / 2 := by
  have h1 := imag_ge p
  have h2 := imag_ge q
  rw [hp] at h1
  rw [hq] at h2
  have h0 : 0 ≤ r*k := mul_nonneg hr hn
  have hb : r*k ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hr' hn, hu]
  have h3 : (r*k)^3 ≤ r*k := by
    linarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hb))
      (add_nonneg zero_le_one h0)]
  linarith only [h1,h2,h3,h0,mul_le_mul_of_nonneg_left hd h0,
    mul_le_mul_of_nonneg_left ht hr]

/-- Multiplicative visibility is uniform in the horizon. -/
theorem visibility (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    1 - (m : ℝ)*(1-c) ≤ c^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have hm : 0 ≤ (m : ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right ih hc,
      mul_nonneg hm (sq_nonneg (1-c))]

/-- The dyadic tail, scaled at its first term, is at most two. -/
theorem geometric_tail (n : ℕ) :
    ((List.range n).map (fun j => (1/2 : ℝ)^j)).sum = 2 - 2*(1/2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,pow_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring

/-- Bound the squared signal after splitting at lambda, multiplied
through by lambda to avoid dividing by zero on null outputs. -/
theorem bin_bound (v s c t : ℝ) (hv : 0 ≤ v) (ht : 0 < t)
    (balance : t ^ 2 * s = c)
    (split : t * v ≤ t ^ 2 * s + 2 * c) : v^2 ≤ 9*s*c := by
  have h : v ≤ 3*t*s := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [split,balance]
  have h' := mul_le_mul h h hv (le_trans hv h)
  linarith only [h', congrArg (fun a : ℝ => a*s) balance]

end QuantumLearning.PhaseGrid


end Papers.quantum_learning_and_measurement
