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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectChain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp testing bound under arbitrary feedback with a fixed cap
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct

open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

variable {Z I O : Type} {S : Menu Z} {x y : Z} {r N : ℕ}
    {f : I → O → ℝ} {K : Z → I → ℝ} {c : ℝ}

open scoped Classical in
theorem Rate.policy (h : Rate S x y c) (hc : 0 ≤ c)
    (P : Policy S f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    Bound (K x i) (K y i) (N*c) := by
  induction P with
  | finish o =>
    rw [Nat.cast_zero,zero_mul]
    exact Bound.same (hf i o)
  | lottery μ K hK _ ih =>
    exact Bound.mix (hK x i) (hK y i) ih
  | @step r N k D K tails ih =>
    rw [Nat.cast_add,add_mul]
    exact Bound.chain (h.batch D) (fun w => (tails w).unit hf y i) ih
  | cap _ hn _ ih =>
    exact ih.grow (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hc)

open scoped Classical in
theorem Rate.adaptive (h : Rate S x y c) (hc : 0 ≤ c)
    (P : Policy S f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    2*(K x i - K y i)^2 ≤ N*c :=
  (h.policy hc P hf i).pinsker (P.unit hf y i)


end Direct
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
