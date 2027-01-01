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

public import Papers.quantum_learning_and_measurement.LearnBridgeBillTariff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Combined uniform expected cost of every prescribed preparation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Billing
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}

open scoped Classical in
/-- `constant` is given by `Gate.sweepCost T ι s j + multiplier T ι * frameCost M s`. -/
def constant (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  Gate.sweepCost T ι s j + multiplier T ι * frameCost M s

variable [Nonempty ι]

open scoped Classical in
theorem constant_nn (T : Tuning M G) (hm : 0 ≤ M) (hs : 0 < s) (j : ℕ) :
    0 ≤ constant T ι s j :=
  add_nonneg (Gate.sweepCost_nn T hm hs j)
    (mul_nonneg (multiplier_nn _ _) (frameCost_nn hm hs))

open scoped Classical in
/-- `mean` is given by `Gate.sweep B T P s δ N J + ∑ ℓ ∈ range (J+1), ∑ a, charges B T P s δ N J ℓ
a`. -/
def mean (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s δ : ℝ) (N J : ℕ) :=
  Gate.sweep B T P s δ N J + ∑ ℓ ∈ range (J+1), ∑ a, charges B T P s δ N J ℓ a

open scoped Classical in
theorem all_charges (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (hj : Project.Strong s (2 * j)) (N : ℕ) :
    mean B T P s δ N J ≤ constant T ι s j * gross B s δ J N := by
  rw [mean,constant,add_mul,mul_assoc (multiplier _ _)]
  refine add_le_add (Gate.expense B T hp hd hj N) ?_
  refine (sum_le_sum fun ℓ hℓ => sum_le_sum fun a _ =>
    per_mode B T P hd N (Nat.le_of_lt_succ (mem_range.mp hℓ)) a).trans ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (total B hp hd N) (multiplier_nn _ _)


end Billing
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
