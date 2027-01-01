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
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Linear response with bounded coherent storage

The algebra here covers the stopping recurrence, the last finite product
in the sign sampler, a triangular quadratic form and two projected steps.
The probability model, quantum measurements and interpolation bounds are
stated and justified separately in the paper.
-/

namespace QuantumLearning.Response
open Finset

/-- Squared derivative estimate from the local-clock stopping argument. -/
theorem stopping (c : ℝ) (S : ℕ → ℝ) (zero : S 0 = 0)
    (step : ∀ n : ℕ, (S (n+1))^2 ≤ ((n:ℝ)+1) + 4*((n:ℝ)+1)*c*S n)
    (k : ℕ) :
    (S k)^2 ≤ 2*(k:ℝ) + 32*((k:ℝ)*c)^2 := by
  induction k with
  | zero => simp [zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    have h : (0:ℝ) ≤ (n:ℝ)*c^2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    linarith only [step n, ih, sq_nonneg (S n - 8*((n:ℝ)+1)*c),
                    h, sq_nonneg c, sq_nonneg ((n:ℝ)*c), Nat.cast_nonneg (α:=ℝ) n]

/-- After averaging the random boxes every subset has coefficient c^|t|. -/
theorem factor_law {ι : Type} (s : Finset ι) (c : ℝ) (a : ι → ℝ) :
    (∑ t ∈ s.powerset, c^t.card * ∏ i ∈ t, a i) =
    ∏ i ∈ s, (1+c*a i) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- `pairSum` in linear response with bounded coherent storage. -/
def pairSum : List ℝ → ℝ
  | [] => 0
  | a::q => a*q.sum + pairSum q

/-- `diagonal` in linear response with bounded coherent storage. -/
def diagonal : List ℝ → ℝ
  | [] => 0
  | a::q => a^2 + diagonal q

/-- Each distinct pair is counted once, even though the operator
    computing the predictions is not symmetric. -/
theorem triangular (q : List ℝ) :
    2 * pairSum q = q.sum ^ 2 - diagonal q := by
  induction q with
  | nil => simp [pairSum,diagonal]
  | cons x q ih =>
    simp only [pairSum,diagonal,List.sum_cons]
    linarith only [ih]

/-- Scalar completion of a square for the batch predictor. -/
theorem diagonal_bound (a b r : ℝ) (q : List ℝ)
    (ha : a ^ 2 ≤ 1) (hb : r ^ 2 * diagonal q ≤ b) :
    2*r*(a*q.sum-r*pairSum q) ≤ 1+b := by
  have he := congrArg (fun t : ℝ => r^2*t) (triangular q)
  linarith only [he, ha, hb, sq_nonneg (a-r*q.sum)]

/-- `clip` is given by `max (-1) (min 1 x)`. -/
def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clip_in (x : ℝ) : -1 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Optimality inequality for projection onto an interval. -/
theorem project (x z : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) :
    (x-clip x)*(z-clip x) ≤ 0 := by
  by_cases hu : 1 ≤ x
  · rw [clip, min_eq_left hu, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr hz.2)
  rw [clip, min_eq_right (le_of_not_ge hu)]
  by_cases hl : x ≤ -1
  · rw [max_eq_left hl]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sub_nonneg.mpr hz.1)
  rw [max_eq_right (le_of_not_ge hl), sub_self, zero_mul]

/-- Coordinatewise inequality for the two queries of an extragradient
    iteration. Summation also holds in normalized Euclidean geometry. -/
theorem projected_step (x a b s z : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) :
    let y := clip (x - s*a)
    let u := clip (x - s*b)
    s*b*(y-z) ≤ ((x-z)^2 - (u-z)^2 - (y-x)^2 - (y-u)^2)/2 +
        s*(b-a)*(y-u) := by
  dsimp only
  linarith only [project (x-s*a) (clip (x-s*b)) (clip_in _),
                 project (x-s*b) z hz]

/-- Absorb the negative squares after Lipschitz and error bounds. -/
theorem step_error (u v a b s : ℝ) :
    -(u^2+v^2)/2 + (u*v)/4 + s*(a+b)*v ≤ 2*s^2*(a^2+b^2) := by
  linarith only [sq_nonneg (u-v), sq_nonneg u, sq_nonneg v,
                 sq_nonneg (v-4*s*a), sq_nonneg (v-4*s*b)]
end QuantumLearning.Response


end Papers.quantum_learning_and_measurement
