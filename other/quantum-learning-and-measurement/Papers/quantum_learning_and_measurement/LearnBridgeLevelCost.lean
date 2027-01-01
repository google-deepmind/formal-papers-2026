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

public import Papers.quantum_learning_and_measurement.LearnBridgeResidual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact per-level count and unresolved volume estimates
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {n m k : ℕ} {T h : ℝ}

variable {C U : ℝ} {F : (Fin n → ℝ) → ℝ}

theorem count_scale (hn : 1 ≤ n) (hm : 0 < m) (hT : 0 < T) (hC : 0 ≤ C) :
    (#(repeated n m) : ℝ) * 2^n * (C * step T (2*m)^(n-1)) ≤
      2 * (n.choose 2 : ℝ) * C * T^(n-1) := by
  have hu : (#(repeated n m) : ℝ) ≤ (n.choose 2 : ℝ) * m^(n-1) :=
    by exact_mod_cast repeated_count n m
  have hh := step_pos hT (by positivity : 0 < 2*m)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ 2^n))
    (by positivity : 0 ≤ C * step T (2*m)^(n-1))).trans_eq ?_
  have he : (2 : ℝ)^n = 2 * 2^(n-1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [he, step, Nat.cast_mul, Nat.cast_ofNat, div_pow, mul_pow]
  field_simp

theorem volume_scale (hn : 1 ≤ n) (hm : 0 < m) (T U : ℝ) :
    (n.choose 2 : ℝ) * m^(n-1) * (U * step T m ^ n) =
      (n.choose 2 : ℝ) * U * T^n / m := by
  have he : (m : ℝ)^n = (m : ℝ) * m^(n-1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [step, div_pow, he]
  field_simp

theorem level_step (hn : 1 ≤ n) (hT : 0 < T) (hC : 0 ≤ C)
    (hf : Measurable F) (hF : ∀ x, 0 ≤ F x) (hU : ∀ x, F x ≤ U) (hm : 0 < m)
    (h : ∀ r, Function.Injective r →
      mass T F (2 * m) r ≤ C * step T (2 * m) ^ (n - 1)) :
    residual (mass T F m) ≤ 2 * (n.choose 2 : ℝ) * C * T^(n-1) +
      residual (mass T F (2*m)) := by
  have hh := step_pos hT (by positivity : 0 < 2*m)
  exact (refine_residual (mass_nonneg hF _ _) (by positivity) h
    (split_mass T hf hF hU _)).trans
    (add_le_add_left (count_scale hn hm hT hC) _)

theorem level_tail (hn : 1 ≤ n) (hT : 0 < T) (hF : ∀ x, 0 ≤ F x) (hU : ∀ x, F x ≤ U)
    (hm : 0 < m) :
    residual (mass T F m) ≤ (n.choose 2 : ℝ) * U * T^n / m := by
  have hu := (hF 0).trans (hU 0)
  have hs := step_pos hT hm
  exact (residual_bound (mass_upper hT hm hF hU) (by positivity)).trans_eq
    (volume_scale hn hm T U)


end QuantumLearning.Control.Mesh
end

end Papers.quantum_learning_and_measurement
