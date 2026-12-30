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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockRead

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An isometric dilation of a single, possibly unbounded-weight, operation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

open Wick During
open Wick.Readout (Budget)
open QuantumLearning.Control.Readout (Detector effect state)
open QuantumLearning.Control.Feedback (Instrument action_slide send_comp exitAt enter Stack
    small_comp)
variable {ι : Type} [Fintype ι] {M G s d : ℝ}
    (A : Budget ι G) (P : Spectrum ι M) (S : Program ι H)
namespace Dilation
variable (W : H →L[ℂ] F)

/-- `Cell` in an isometric dilation of a single, possibly unbounded-weight, operation. -/
def Cell (H F : Type) : Bool → Type
  | false => H
  | true => F

instance cellNormed (i : Bool) : NormedAddCommGroup (Cell H F i) := by
  cases i <;> simp only [Cell] <;> infer_instance

instance cellInner (i : Bool) : InnerProductSpace ℂ (Cell H F i) := by
  cases i
  · exact (inferInstance : InnerProductSpace ℂ H)
  exact (inferInstance : InnerProductSpace ℂ F)

instance cellComplete (i : Bool) : CompleteSpace (Cell H F i) := by
  cases i
  · exact (inferInstance : CompleteSpace H)
  exact (inferInstance : CompleteSpace F)

instance cellFinite [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] (i : Bool) :
    FiniteDimensional ℂ (Cell H F i) := by
  cases i
  · exact (inferInstance : FiniteDimensional ℂ H)
  exact (inferInstance : FiniteDimensional ℂ F)

/-- Abbreviation for `Stack (Cell H F)`. -/
abbrev Register (H F : Type) := Stack (Cell H F)

/-- `columns` in an isometric dilation of a single, possibly unbounded-weight, operation. -/
def columns : (i : Bool) → H →L[ℂ] Cell H F i
  | false => rejected W
  | true => shrink W

/-- `store` in an isometric dilation of a single, possibly unbounded-weight, operation. -/
def store : H →ₗᵢ[ℂ] Register H F where
  toLinearMap := (enter (columns W)).toLinearMap
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖enter (columns W) v‖^2 = _
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_bool]
    exact complementary_norm W v

/-- `extract` in an isometric dilation of a single, possibly unbounded-weight, operation. -/
def extract : Register H F →L[ℂ] F :=
  (divisor W : ℂ) • (exitAt (R := Cell H F) true : Register H F →L[ℂ] F)

theorem recover (v : H) :
    extract W ((store W).toContinuousLinearMap v) = W v := shrink_cancel W v

theorem recover_joint (v : Joint E H) :
    send (extract W) (send (store W).toContinuousLinearMap v) = send W v := by
  rw [send_comp,show (extract W).comp (store W).toContinuousLinearMap = W from
    ContinuousLinearMap.ext (recover W)]


end Dilation
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
