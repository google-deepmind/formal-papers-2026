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

public import Papers.quantum_learning_and_measurement.LearnBridgeDressed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Conjugating an interval is applying a gate and undoing it after free evolution
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

theorem effect_product {U : Op E} (hu : U * star U = 1) (X Y : Op E) :
    toEffect U (X*Y) = toEffect U X * toEffect U Y := by
  simp only [toEffect_apply, mul_assoc]
  rw [← mul_assoc U (star U), hu, one_mul]

theorem dressed_iter (M : Bath E a) (j : Fin 3) (g : Choice) (l r : ℝ) (n : ℕ) :
    iter (dressed M j g) l n r = toEffect (gate j g) (iter (raw M) l n r) := by
  induction n generalizing r with
  | zero => rw [iter_zero, iter_zero, toEffect_apply, mul_one, gate_inverse]
  | succ n ih =>
    rw [iter_succ, iter_succ,
      ← (toEffect (gate j g)).integral_comp_comm ((raw_generator M).integrable l r n)]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ => ?_
    rw [ih, effect_product (inverse_gate j g), dressed, ← toEffect_apply]

theorem dressed_evolve (M : Bath E a) (j : Fin 3) (g : Choice) (hl : l ≤ r) :
    evolve (dressed M j g) l r = star (gate j g) * evolve (raw M) l r * gate j g := by
  have hu := (raw_generator M).controlled ContinuousLinearMap.norm_id_le hl
  rw [← toEffect_apply, evolve, evolve, ← value_linear hu (toEffect (gate j g)) (by simp)]
  exact congrArg (fun u => value u 1) (funext fun n => dressed_iter _ _ _ _ _ n)

theorem dressed_channel (M : Bath E a) (j : Fin 3) (g : Choice) (hl : l ≤ r) :
    channel (dressed M j g) l r =
      toEffect (gate j g) * (channel (raw M) l r * toEffect (star (gate j g))) := by
  rw [channel, dressed_evolve M j g hl, toEffect_mul, toEffect_mul]
  rfl


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
