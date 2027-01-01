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

public import Papers.quantum_learning_and_measurement.CertFiniteTimeCap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The attainable level-time product and the number of disjoint repetitions
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open Integrated.Cuts
open Integrated.Cuts.Resources (cost score)
open Real
variable {d S ε η : ℝ} {k n L t : ℕ}

theorem duration_scale (hd : 0 < d) (hk : 0 < k) (he : 0 < ε)
    (hd' : (k : ℝ) ≤ d) (he' : ε ≤ 1) :
    (duration d S ε n k:ℝ)*k*ε/d ≤ 2 := by
  have hb : (k:ℝ)*ε ≤ d :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) he').trans hd'
  have hm : duration d S ε n k ≤ ⌈d/((k:ℝ)*ε)⌉₊ := min_le_right _ _
  have hl := (Nat.cast_le.mpr hm).trans (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ d/((k:ℝ)*ε))).le
  rw [div_le_iff₀ hd,mul_assoc,← le_div_iff₀ (by positivity : 0 < (k:ℝ)*ε)]
  refine hl.trans ?_
  have hh : 1 ≤ d/((k:ℝ)*ε) := (one_le_div (by positivity)).mpr hb
  rw [mul_div_assoc,two_mul]
  exact add_le_add le_rfl hh

theorem duration_covers (hk : 0 < k) :
    min (Risk.trimmed S n k) (d/ε) ≤ (duration d S ε n k:ℝ)*k := by
  have hp : 0 < (k:ℝ) := by positivity
  rw [duration,Nat.cast_min,min_mul_of_nonneg _ _ hp.le,Nat.cast_add,Nat.cast_one]
  apply min_le_min
  · rw [← div_le_iff₀ hp,add_comm]
    exact (Nat.lt_floor_add_one _).le
  · rw [← div_le_iff₀ hp,← div_mul_eq_div_div,mul_comm ε]
    exact Nat.le_ceil _

theorem rounds_size (ht : 0 < t) (hn : t ≤ n) :
    (n:ℝ) ≤ 2 * ((n/t:ℕ):ℝ)*t := by
  have h₁ := Nat.lt_div_mul_add (a:=n) ht
  have h₂ := Nat.mul_le_mul_right t (Nat.div_pos hn ht)
  have hh : n ≤ 2*(n/t)*t := by rw [two_mul,add_mul]; omega
  exact_mod_cast hh

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
