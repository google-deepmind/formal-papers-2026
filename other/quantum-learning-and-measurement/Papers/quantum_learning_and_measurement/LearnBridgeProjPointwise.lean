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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjEstimator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pointwise projected error for every positive even exponent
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

open scoped Classical in
/-- `projectionCost` is given by `combineCost ι (2*j) * (variableCost T ι s j + biasConstant T ι s
^ j)`. -/
def projectionCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  combineCost ι (2*j) * (variableCost T ι s j + biasConstant T ι s ^ j)

variable [Nonempty ι]

open scoped Classical in
theorem projectionCost_nn (T : Tuning M G) (hm : 0 ≤ M) (s : ℝ) (j : ℕ) :
    0 ≤ projectionCost T ι s j :=
  mul_nonneg (combineCost_nn _ _) (add_nonneg (variableCost_nn T hm s j)
    (pow_nonneg (biasConstant_nn T ι hm s) _))

open scoped Classical in
/-- `risk` is given by `(observeBatch B T P s t ℓ).avg fun w => Original.size (error B T P s t a
w) ^ (2*j)`. -/
def risk (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (s t : ℝ)
    (j : ℕ) (a : Index ℓ) :=
  (observeBatch B T P s t ℓ).avg fun w => Original.size (error B T P s t a w) ^ (2*j)

open scoped Classical in
theorem pointwise (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (ht : 0 < t) (ht' : t ≤ 1) (hj : 1 ≤ j) (a : Index ℓ) :
    risk B T P s t j a ≤ projectionCost T ι s j * (t^(2*j)/size ℓ^j + t^(3*j)) := by
  have hz := size_pos ℓ
  have hm := P.nonneg
  have hc := projectionCost_nn (ι := ι) T hm s j
  by_cases h : Active s ℓ
  · have hu := sufficient B ht h.1 ℓ
    have hh := centered_noise hp h.1 ht hu T a j
    have hb := bias_power hp h.1 ht ht' hu T a j
    unfold risk
    simp_rw [expansion]
    refine ((observeBatch B T P s t ℓ).mono fun w => euclidean_pair _ _ (2*j)).trans ?_
    rw [Law.left,Law.add,Law.const,projectionCost,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((add_le_add hh hb).trans ?_) (combineCost_nn _ _)
    have hv := variableCost_nn (ι := ι) T hm s j
    have hf := biasConstant_nn T ι hm s
    rw [add_mul,mul_add,mul_add]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by
        positivity))
  simp only [risk,error_zero _ _ _ h]
  have he : Original.size (0 : Feature ι) = 0 := by simp [Original.size]
  rw [he,zero_pow (by omega),Law.const]
  positivity


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
