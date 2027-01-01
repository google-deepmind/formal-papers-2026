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

public import Papers.quantum_learning_and_measurement.OrderShape

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Upper certificates with rational feasibility conditions
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `average` is given by `(tr8 lone G + tr8 rest G)/3`. -/
def average (G : QMatrix) := (tr8 lone G + tr8 rest G)/3

variable {a b c : ℝ} {t : ℂ}

theorem linear_cube (a b : ℝ) (t : ℂ) (G : QMatrix) :
    rp (shape true a b b t) (toC G) =
      a * tr8 ends G + 3*b * average G + t.re * gain true G := by
  rw [objective,average]
  push_cast
  ring

theorem check_parallel (q : Cube a b 0) (G : QMatrix) (U : ℚ)
    (h : tr8 ends G ≤ 2 * U ∧ average G ≤ 2 * U) :
    rp (shape true a b b 0) (toC G) ≤ (U : ℝ) := by
  rw [linear_cube,Complex.zero_re, zero_mul,add_zero]
  apply diagonal_bound q
  · simpa only [Rat.cast_mul, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h.1
  · simpa only [Rat.cast_mul, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h.2

theorem check_joint (q : Cube a b ‖t‖) (G : QMatrix) (U d e : ℚ)
    (h : |gain true G| ≤ 6 * d ∧ e = average G - tr8 ends G + 2 * d ∧
      0 < e ∧ d ^ 2 ≤ (2 * U - average G) * e) :
    rp (shape true a b b t) (toC G) ≤ (U : ℝ) := by
  rw [linear_cube]
  apply cube_bound q (Complex.abs_re_le_norm t) _ _ _ _ (d : ℝ) (e : ℝ)
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.1
    push_cast at m
    exact m
  · rw [h.2.1]
    push_cast
    rfl
  · exact_mod_cast h.2.2.1
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.2.2.2
    push_cast at m
    exact m

theorem check_fixed (q : Slice a b c ‖t‖) (G : QMatrix) (U x y : ℚ)
    (h : 0 ≤ 2 * U - tr8 rest G / 2 ∧
      (2 * U - tr8 rest G / 2) * x ^ 2 ≤ 2 * U - tr8 ends G ∧
      (2 * U - tr8 rest G / 2) * y ^ 2 ≤ 2 * U - tr8 lone G ∧
      |gain false G| ≤ 4 * (2 * U - tr8 rest G / 2) * (x + y)) :
    rp (shape false a b c t) (toC G) ≤ (U : ℝ) := by
  rw [objective, show c * (tr8 rest G : ℝ) = 2*c*((tr8 rest G : ℝ)/2) by ring]
  apply slice_bound q (Complex.abs_re_le_norm t) _ _ _ _ _ (x : ℝ) (y : ℝ)
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.1
    push_cast at m
    exact m
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.2.1
    push_cast at m
    exact m
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.2.2.1
    push_cast at m
    exact m
  · have m := (Rat.cast_le (K:=ℝ)).mpr h.2.2.2
    push_cast at m
    exact m

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
