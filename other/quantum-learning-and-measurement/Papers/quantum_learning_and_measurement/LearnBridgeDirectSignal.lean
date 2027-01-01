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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectPhysical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive constant-field testing with an ideal receiver or a noisy detector
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct

open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

open Lines QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {G : ℝ}
  [Fintype X] (D : Setting H G) (A : Readout H F X)

variable {v w : ℝ≥0} {d : Option BinaryDevice}

open scoped Classical in
theorem signal_kl [MeasurableSpace X] [MeasurableSingletonClass X]
    (hv : v ≠ 0) (hw : w ≠ 0) :
    klDiv (record (records D A (0,v))) (record (records D A (0,w))) ≤
      ENNReal.ofReal (charge v w) := by
  rw [factor,factor]
  exact process_price hv hw _

open scoped Classical in
theorem signal_rate (G : ℝ) (d : Option BinaryDevice) (hv : v ≠ 0) (hw : w ≠ 0) :
    Rate (Physical G d) (0,v) (0,w) (access d * charge v w) := by
  have hc : 0 ≤ charge v w := by unfold charge;positivity
  intro Y _ P hP
  cases hP with
  | @ideal H' F' Y _ _ _ _ _ _ _ _ D' A' =>
    let : MeasurableSpace Y := ⊤
    let : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
    rw [access,one_mul]
    exact Paid.of_kl hc (signal_kl D' A' hv hw)
  | read D' A' B =>
    rw [access]
    apply Paid.of_kl (mul_nonneg B.contrast.le hc)
    rw [ENNReal.ofReal_mul B.contrast.le]
    exact (B.hidden_kl _ _).trans (mul_le_mul' le_rfl (signal_kl D' A' hv hw))

variable {I O : Type} {f : I → O → ℝ} {K : Line → I → ℝ} {r N : ℕ}

open scoped Classical in
theorem signal_test (hv : v ≠ 0) (hw : w ≠ 0)
    (P : Policy (Physical G d) f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    2*(K (0,v) i - K (0,w) i)^2 ≤ N*access d * charge v w := by
  rw [mul_assoc]
  exact (signal_rate G d hv hw).adaptive
    (mul_nonneg (access_pos d).le (by unfold charge;positivity)) P hf i


end Direct
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
