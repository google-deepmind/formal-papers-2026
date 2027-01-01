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

public import Papers.quantum_learning_and_measurement.LearnBridgeWindowOrdered

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Passing from a real exponent to its ceiling
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dual
namespace Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℕ} {a b M d u : ℝ} {F U : ℝ → ℂ} {f g : ℝ → E}
    {q r : ℤ → ℂ} {s : Finset ℤ}
variable {h c : ℝ}

/-- `power` is given by `‖q n‖^h`. -/
def power (q : ℤ → ℂ) (h : ℝ) (n : ℤ) := ‖q n‖^h

/-- `total` is given by `∑' n, power q h n`. -/
def total (q : ℤ → ℂ) (h : ℝ) := ∑' n, power q h n

/-- `seqNorm` is given by `(total q h)^h⁻¹`. -/
def seqNorm (q : ℤ → ℂ) (h : ℝ) := (total q h)^h⁻¹

theorem power_nonneg (q : ℤ → ℂ) (h : ℝ) (n : ℤ) : 0 ≤ power q h n :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem total_nonneg (q : ℤ → ℂ) (h : ℝ) : 0 ≤ total q h :=
  tsum_nonneg (power_nonneg q h)

theorem seqNorm_nonneg (q : ℤ → ℂ) (h : ℝ) : 0 ≤ seqNorm q h :=
  Real.rpow_nonneg (total_nonneg q h) _

theorem raise_summable (hh : 0 < h) (hc : h ≤ c) (hq : Summable (power q h)) :
    Summable (power q c) := by
  let D := seqNorm q h
  have hd := seqNorm_nonneg q h
  have he : D^h = total q h := Real.rpow_inv_rpow (total_nonneg _ _) hh.ne'
  refine Summable.of_nonneg_of_le (power_nonneg _ _) (fun i => ?_) (hq.mul_right (D^(c-h)))
  have hx : ‖q i‖ ≤ D := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) hd hh).mp
    rw [he]
    exact hq.le_tsum i (fun j _ => power_nonneg _ _ j)
  have ht : c = h + (c-h) := by ring
  change ‖q i‖^c ≤ ‖q i‖^h * D^(c-h)
  conv_lhs => rw [ht,Real.rpow_add_of_nonneg (norm_nonneg _) hh.le (sub_nonneg.mpr hc)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hc))
    (by positivity)

theorem ceil_price (hh : 0 < h) (hd : 0 ≤ d) (hq : Summable (power q h))
    (hb : total q h ≤ d ^ h) : Price ⌈h⌉₊ d q := by
  have he := sub_nonneg.mpr (Nat.le_ceil h)
  intro s
  have hp : (⌈h⌉₊:ℝ) = h + (⌈h⌉₊-h) := by ring
  calc
    _ ≤ ∑ i ∈ s, power q h i * d^((⌈h⌉₊:ℝ)-h) := by
      refine sum_le_sum fun i _ => ?_
      have hx : ‖q i‖ ≤ d :=
        (Real.rpow_le_rpow_iff (norm_nonneg _) hd hh).mp ((hq.le_tsum i (fun j _ =>
            power_nonneg _ _ j)).trans hb)
      conv_lhs => rw [← Real.rpow_natCast,hp,Real.rpow_add_of_nonneg (norm_nonneg _) hh.le he]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx he) (power_nonneg _ _ _)
    _ ≤ d^h * d^((⌈h⌉₊:ℝ)-h) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((hq.sum_le_tsum s (fun i _ => power_nonneg _ _ i)).trans hb)
        (by positivity)
    _ = _ := by rw [← Real.rpow_add_of_nonneg hd hh.le he,← hp,Real.rpow_natCast]


end Window
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
