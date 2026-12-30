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

public import Papers.quantum_learning_and_measurement.LearnBridgeFairSpin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Born-rule evaluation of an entire finite spin setting
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
variable {imag : Bool} {z : ℂ} {D D' : Op E} {H : Op (Q E)}
  {h k : E → ℝ} {g' : Q E → ℝ}

/-- Unnormalised acceptance weight. The squared norm of the vector includes
all earlier Born probabilities. Only the terminal coin is returned. -/
def Lab.mass (M : Bath E a) (imag : Bool) :
    {l r : ℝ} → Lab l r → ℂ → E → ℝ
  | _, _, .finish _, z, v => coin imag z * ‖v‖^2
  | _, _, .skip p tail, z, v => zRun p M (tail.mass M imag) z v
  | _, _, .mark s p q tail, z, v =>
      (joint p M s (tail.mass M imag) z v + joint q M s (tail.mass M imag) (-z) v)/2

theorem Lab.tree (L : Lab l r) (M : Bath E a) (imag : Bool) :
    ∀ z, Encodes imag z (L.score M) (L.mass M imag z) := by
  induction L with
  | finish _ => exact coin_encoded imag
  | skip p _ ih => exact z_encoded p M ih
  | mark s p q tail ih =>
    intro z
    rw [Lab.score, signed, sub_eq_add_neg]
    exact (joint_encoded p M s ih z).fair (joint_encoded q M s ih (-z)).neg

theorem Lab.born (L : Lab l r) (M : Bath E a) (imag : Bool) :
    L.bit imag M = L.mass M imag 1 M.e := by
  have h := L.tree M imag 1 M.e
  rw [M.unit, one_pow, one_mul] at h
  rw [Lab.bit, coin, ← h]
  ring

theorem Bit.born {T : ℝ} (S : Bit T) (M : Bath E a) :
    S.read M = S.setting.mass M S.quadrature 1 M.e := Lab.born _ _ _


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
