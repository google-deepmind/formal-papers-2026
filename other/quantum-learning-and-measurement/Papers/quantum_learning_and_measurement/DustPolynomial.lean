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

public import Papers.quantum_learning_and_measurement.DustTally

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact integration of the square of a cubic impulse on a panel
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


theorem unit_monomial (n x : ℝ) (k : ℕ) :
    (∫ s : ℝ in 0..1, (n-s)*x*s^k) = x*(n/((k:ℝ)+1)-1/(k+2:ℝ)) := by
  have he : (fun s : ℝ => (n-s)*x*s^k) = fun s => n*x*s^k - x*s^(k+1) := by
    funext s
    rw [pow_succ]
    ring
  have ht (y : ℝ) (j : ℕ) : IntervalIntegrable (fun s => y*s^j) volume (0:ℝ) 1 :=
    (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_sub (ht _ _) (ht _ _)]
  simp only [intervalIntegral.integral_const_mul,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_one]
  rw [show (k:ℝ)+1+1=k+2 by ring]
  ring

theorem cubic_squared (n p a b c : ℝ) :
    (∫ s : ℝ in 0..1, (n-s)*(p+a*s+b*s^2+c*s^3)^2) =
      (p^2)*(n/1-1/2) +
      (2*p*a)*(n/2-1/3) +
      (a^2+2*p*b)*(n/3-1/4) +
      (2*a*b+2*p*c)*(n/4-1/5) +
      (b^2+2*a*c)*(n/5-1/6) +
      (2*b*c)*(n/6-1/7) +
      (c^2)*(n/7-1/8) := by
  have h (x : ℝ) (k : ℕ) : IntervalIntegrable (fun s => (n-s)*x*s^k) volume (0:ℝ) 1 :=
    (show Continuous (fun s : ℝ => (n-s)*x*s^k) by fun_prop).intervalIntegrable _ _
  have he : (fun s : ℝ => (n-s)*(p+a*s+b*s^2+c*s^3)^2) = fun s =>
      (n-s)*(p^2)*s^0 +
      (n-s)*(2*p*a)*s^1 +
      (n-s)*(a^2+2*p*b)*s^2 +
      (n-s)*(2*a*b+2*p*c)*s^3 +
      (n-s)*(b^2+2*a*c)*s^4 +
      (n-s)*(2*b*c)*s^5 +
      (n-s)*(c^2)*s^6 := by funext s; ring
  rw [he,
      intervalIntegral.integral_add ((((((h (p^2) 0).add (h (2*p*a) 1)).add (h (a^2+2*p*b) 2)).add
          (h (2*a*b+2*p*c) 3)).add (h (b^2+2*a*c) 4)).add (h (2*b*c) 5)) (h (c^2) 6),
      intervalIntegral.integral_add (((((h (p^2) 0).add (h (2*p*a) 1)).add (h (a^2+2*p*b) 2)).add
          (h (2*a*b+2*p*c) 3)).add (h (b^2+2*a*c) 4)) (h (2*b*c) 5),
      intervalIntegral.integral_add ((((h (p^2) 0).add (h (2*p*a) 1)).add (h (a^2+2*p*b) 2)).add (h
          (2*a*b+2*p*c) 3)) (h (b^2+2*a*c) 4),
      intervalIntegral.integral_add (((h (p^2) 0).add (h (2*p*a) 1)).add (h (a^2+2*p*b) 2)) (h
          (2*a*b+2*p*c) 3),
      intervalIntegral.integral_add ((h (p^2) 0).add (h (2*p*a) 1)) (h (a^2+2*p*b) 2),
      intervalIntegral.integral_add (h (p^2) 0) (h (2*p*a) 1)]
  simp only [unit_monomial]
  norm_num

theorem cost_formula (n p a b c : ℤ) :
    (∫ s : ℝ in 0..1, ((n:ℝ)-s)*((p:ℝ)+a*s+b*s^2+c*s^3)^2) =
      (cost n p a b c:ℝ)/840 := by
  rw [cubic_squared,cost]
  push_cast
  ring

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
