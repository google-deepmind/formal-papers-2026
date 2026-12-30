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

public import Papers.quantum_learning_and_measurement.LearnBridgeShiftWitness
public import Papers.quantum_learning_and_measurement.LearnBridgeOperatorProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharpness of the product-test exponent at every fixed order
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace QuantumLearning.ProductTest.Sharp
open Filter
open scoped Topology

theorem level_limit :
    Tendsto (fun k : ℕ => level (Fin (k+1))) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id)
  simpa only [Pi.inv_apply, Real.sqrt_zero, level, Fintype.card_fin]
    using ht.inv_tendsto_atTop.sqrt

theorem stronger_exponent {n : ℕ} {α C : ℝ} (hn : 2 ≤ n) (ha : 1 / (n : ℝ) < α)
    :
    ∃ k : ℕ, C * (level (Fin (k+1)) ^ n)^α < level (Fin (k+1)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : 0 < (n : ℝ) * α - 1 := by
    rw [sub_pos, mul_comm]
    exact (div_lt_iff₀ hn').mp ha
  have ht := (tendsto_const_nhds (x := C)).mul
    (level_limit.rpow_const (Or.inr h.le))
  rw [Real.zero_rpow h.ne', mul_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const zero_lt_one).exists
  refine ⟨k, ?_⟩
  have hp : 0 < level (Fin (k+1)) := level_pos
  rw [Real.rpow_sub_one hp.ne', ← mul_div_assoc, div_lt_iff₀ hp, one_mul,
    Real.rpow_natCast_mul hp.le] at hk
  exact hk

theorem sharp {n : ℕ} {α C : ℝ} (hn : 2 ≤ n) (ha : 1 / (n : ℝ) < α)
    (hc : 0 ≤ C) :
    ∃ k : ℕ, let I := Fin (k+1)
      Contracts (chain I n) ∧ pointwise (chain I n) ∧
      ‖finalVec I‖ = 1 ∧ ‖initial I‖ = 1 ∧
      C * (iota (law I n) (table I n))^α < oneNorm (law I n) (table I n) := by
  obtain ⟨k, hk⟩ := stronger_exponent (C := C) hn ha
  let I := Fin (k+1)
  have hm : pointwise (chain I n) :=
    fun _ _ => (measurable_of_countable _).stronglyMeasurable
  refine ⟨k, (fun i x => shift_bound x), hm, final_one, initial_one, ?_⟩
  rw [table_one]
  have hi : Integrable (table I n) (Measure.pi (law I n)) := by
    unfold law
    exact Integrable.of_finite
  have hα : 0 ≤ α := le_trans (by positivity) ha.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (iota_nonneg hi) (table_iota I n) hα) hc) hk


end QuantumLearning.ProductTest.Sharp
end

end Papers.quantum_learning_and_measurement
