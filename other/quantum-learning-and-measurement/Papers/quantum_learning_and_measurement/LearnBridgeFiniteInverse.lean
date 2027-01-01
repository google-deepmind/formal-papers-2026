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

public import Papers.quantum_learning_and_measurement.LearnBridgeFiniteBits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inverse estimates from finite one-spin laboratory settings
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
open Mesh
variable {T δ : ℝ} {n m : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : Bath F a} {q p : ℕ}

theorem finite_moment_rate (ha : 0 < a) (hT : 0 < T) (M : Bath E a) (N : Bath F a)
    (hn : 1 ≤ q + p) (K : Letters q) (J : Letters p) :
    gap T M N K J ≤ price a T (2*a*T) ^ (q+p) * L (oneBit T M N) ^ 2 *
      (oneBit T M N) ^ (1/((q+p : ℕ) : ℝ)) :=
  moment_rate ha hT hn (oneBit_nonneg _ _ _) (oneBit_le_one _ _ _)
    (finite_tests ha.le hT le_rfl q p hn K J)

theorem finite_moment_zero (ha : 0 < a) (hT : 0 < T) (hd : oneBit T M N = 0)
    (K : Letters q) (J : Letters p) : gap T M N K J = 0 := by
  by_cases hn : 1 ≤ q+p
  · exact moment_zero ha hT hn (finite_tests ha.le hT hd.le q p hn K J)
  obtain rfl : q = 0 := by omega
  obtain rfl : p = 0 := by omega
  simp [gap, moment_empty]

open Filter
open scoped Topology

theorem finite_inverse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ M : Bath E a, ∀ N : Bath F a,
      oneBit T M N ≤ δ → dyson T M N ≤ modulus δ := by
  filter_upwards [dyson_inverse (E := E) (F := F) ha hT] with δ hd
  exact fun M N h => hd M N (finite_tests ha.le hT h)

theorem finite_zero (ha : 0 < a) (hT : 0 < T) (hd : oneBit T M N = 0) :
    dyson T M N = 0 := dyson_zero ha hT (finite_tests ha.le hT hd.le)


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
