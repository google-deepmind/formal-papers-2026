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

public import Papers.quantum_learning_and_measurement.StopBridgeGlobalStock
public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredMenu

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
/-- `amplitudes` is given by `coordinates Repeat.gate.U`. -/
def amplitudes := coordinates Repeat.gate.U
/-- `components` is given by `amplitudes * amplitudes`. -/
def components := amplitudes * amplitudes

theorem components_fg : components.FG :=
  (coordinates_fg _).mul (coordinates_fg _)

theorem corrected (a : ℝ) :
    Contains amplitudes (fun x => Repeat.gate.U (x-a)) := by
  intro L
  simp only [correction]
  exact contains Repeat.gate.U
    (L.comp (LinearMap.mul ℝ (Mat Repeat.gate.space) (Repeat.gate.U (-a))))

theorem coefficients (a : ℝ) :
    Contains components (fun x => Unitary.matrix (Repeat.gate.U (x-a))) := by
  apply matrix
  intro i j L
  have hi := Schedules.Settings.entry (corrected a) i.1 i.2
  have hj : Contains amplitudes (fun x => conj (Repeat.gate.U (x-a) j.1 j.2)) :=
    fun K => Schedules.Settings.entry (corrected a) j.1 j.2
      (K.comp Complex.conjAe.toLinearMap)
  exact hi.bilinear hj (LinearMap.mul ℝ ℂ)
    (L.comp (LinearMap.mul ℝ ℂ (Fintype.card Repeat.gate.space : ℂ)))

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
