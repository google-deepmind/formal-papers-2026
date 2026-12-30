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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjBias

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The centered part of the projected estimate at every even moment
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

variable {m : ℝ}

open scoped Classical in
/-- `envelope` is given by `2 * (Original.dimension ι ^ (2*j) * rawFactor T ι (2*j))`. -/
def envelope (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  2 * (Original.dimension ι ^ (2*j) * rawFactor T ι (2*j))

variable [Nonempty ι]

open scoped Classical in
theorem envelope_nn (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) :
    0 ≤ envelope T ι j := by
  have := rawFactor_pos T ι (2*j)
  unfold envelope Original.dimension
  positivity

open scoped Classical in
theorem sample_bound (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (hm : 0 < m) (i : Index ℓ) (j : ℕ) :
    (sample B T P m i).avg (fun x => Original.size (Original.read B T x - field P ℓ i)^(2*j)) ≤
      envelope T ι j * variance B P m i.val ^ j := by
  have hv := intensity_nn B P i.val
  have he := rawFactor_pos T ι (2*j)
  refine (Original.original_moment B T P i.val j hm).trans ?_
  rw [envelope,mul_comm (2:ℝ),mul_assoc _ 2]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold Original.dimension; positivity)
  rw [pow_mul (1/m),two_mul]
  exact add_le_add (pow_le_pow_left₀ (div_nonneg hv hm.le)
    (le_add_of_nonneg_right (sq_nonneg _)) j) (pow_le_pow_left₀
      (sq_nonneg _) (le_add_of_nonneg_left (div_nonneg hv hm.le)) j)

open scoped Classical in
/-- `variableCost` is given by `noiseCost ι (envelope T ι) j * varianceCost M s ^ j`. -/
def variableCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  noiseCost ι (envelope T ι) j * varianceCost M s ^ j

open scoped Classical in
theorem variableCost_nn (T : Tuning M G) (hm : 0 ≤ M) (s : ℝ) (j : ℕ) :
    0 ≤ variableCost T ι s j :=
  mul_nonneg (noiseCost_nn ι (envelope_nn T ι) j) (pow_nonneg (varianceCost_nn hm s) _)

open scoped Classical in
theorem centered_noise (hp : Moment P s) (hs : 1 < s) (ht : 0 < t)
    (h : Enough B s t m ℓ) (T : Tuning M G) (a : Index ℓ) (j : ℕ) :
    (independent (sample B T P m (ℓ := ℓ))).avg (fun w =>
      Original.size (random (sample B T P m) (Original.read B T) s a w) ^ (2*j)) ≤
      variableCost T ι s j * (t^(2*j)/size ℓ^j) := by
  have he := envelope_nn T ι
  have hv (i : Index ℓ) := variance_nn B P h.pos i.val
  refine (variable_bound (sample B T P m) (Original.read B T) (field P ℓ) (envelope T ι)
    (fun i => variance B P m i.val) he hv (sample_bound B T P h.pos) s a j).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hv i))
    (projected_variance hp hs ht h a) j) (noiseCost_nn ι he j)).trans_eq ?_
  rw [mul_pow,div_pow,pow_mul,variableCost,mul_assoc]


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
