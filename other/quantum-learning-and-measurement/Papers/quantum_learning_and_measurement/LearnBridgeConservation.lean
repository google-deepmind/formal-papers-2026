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

public import Papers.quantum_learning_and_measurement.LearnBridgeFlux

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The Volterra propagator preserves the norm for every real pulse strength
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {l r t a x : ℝ} {m n : ℕ}

theorem convolution_identity (h : Generator F a) (hs : Skew F) (l r : ℝ) :
    convolve (adj (terms F l r)) (terms F l r) = constant 1 := by
  funext n
  cases n with
  | zero =>
    rw [convolve_zero]
    change ContinuousLinearMap.adjoint (1 : Op E) * 1 = 1
    rw [ContinuousLinearMap.adjoint_one, one_mul]
  | succ n => exact flux_cancel h hs l r n

theorem norm_preserving (h : Generator F a) (hs : Skew F) (hlr : l ≤ r) :
    IsometrySeries (terms F l r) := by
  have hu := h.controlled ContinuousLinearMap.norm_id_le hlr
  intro x hx
  rw [← value_adj hu hx, ← value_convolve (adj_controlled hu) hu hx,
    convolution_identity h hs, value_constant]


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
