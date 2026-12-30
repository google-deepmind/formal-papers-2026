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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsDegree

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
/-- `slots` is given by `Stream.tensor (onWord (Tester.calls G i) (fun _ => Unitary.matrix
(Repeat.gate.U (x-a))))`. -/
def slots (G : Grid n) (a : ℝ) (i : Fin n) (x : ℝ) : Mat (Circle.entry G i) :=
  Stream.tensor (onWord (Tester.calls G i) (fun _ => Unitary.matrix (Repeat.gate.U (x-a))))

theorem slots_pos (a : ℝ) (i : Fin n) (x : ℝ) : (slots G a i x).PosSemidef :=
  Stream.tensor_psd (fun _ => (Unitary.physical (Repeat.gate.unitary _)).1)

theorem tensor (G : Grid n) (a : ℝ) (i : Fin n) :
    Contains (polynomial components (duration G i)) (slots G a i) := by
  apply matrix
  intro u v L
  have hh (j : Tester.calls G i) : Contains components
      (fun x => Unitary.matrix (Repeat.gate.U (x-a)) (u j) (v j)) :=
    Schedules.Settings.entry (coefficients a) _ _
  have he : (univ : Finset (Tester.calls G i)).card = duration G i := by
    rw [card_univ,Fintype.card_coe,Tester.calls,card_range]
    rfl
  rw [← he]
  exact Schedules.Settings.product univ (fun j _ => hh j) L

omit [∀ i, DecidableEq (β i)] in
theorem packet (p : Packet G β) (i : Fin n) :
    Contains (polynomial components (duration G i)) (p.out i) :=
  (tensor G p.offset i).push (p.C i)

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
