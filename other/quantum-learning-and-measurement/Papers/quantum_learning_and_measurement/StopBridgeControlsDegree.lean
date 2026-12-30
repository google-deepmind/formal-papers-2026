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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsChoi

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Schedules

theorem degree_zero : polynomial W 0 = 1 := by
  rw [polynomial,constants,Submodule.one_eq_span]

theorem degree_add (a b : ℕ) :
    polynomial W a * polynomial W b ≤ polynomial W (a+b) := by
  induction b with
  | zero => rw [degree_zero,mul_one,add_zero]
  | succ b ih =>
    rw [Nat.add_succ,polynomial,Submodule.mul_sup,
      mul_left_comm (polynomial W a) W]
    exact sup_le_sup ih (mul_le_mul_right ih _)

/-- `responses` is given by `W * polynomial components B.sum`. -/
def responses (B : Multiset ℕ) (W : Submodule ℝ (ℝ → ℝ)) :=
  W * polynomial components B.sum

theorem rank (B : Multiset ℕ) (hw : W.FG) : (responses B W).FG :=
  hw.mul (polynomial_fg components_fg _)

theorem add (h : n ∈ B) :
    responses (B.erase n) (W * polynomial components n) ≤ responses B W := by
  have hs : n + (B.erase n).sum = B.sum :=
    (Multiset.sum_cons _ _).symm.trans (congrArg Multiset.sum (Multiset.cons_erase h))
  unfold responses
  rw [mul_assoc,← hs]
  exact mul_le_mul_right (degree_add _ _) _

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
