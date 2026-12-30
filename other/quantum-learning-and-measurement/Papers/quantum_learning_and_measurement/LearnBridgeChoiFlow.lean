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

public import Papers.quantum_learning_and_measurement.LearnBridgeChoiRecovery

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choi flow on entangled inputs and arbitrary output observables
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe (Op)
open Setting Joint
open Readout Volterra
namespace Feedback

open Filter TopologicalSpace
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s : Set Y}
  {ι : Type} [Fintype ι] [CompleteSpace H]

namespace Choi
variable [FiniteDimensional ℂ H] [Nontrivial H]

namespace Process
variable (P : Process Y ι H)

omit [Nontrivial H] [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem commute_remote (B : Op E) (L : H →L[ℂ] G) (v : Joint E H) :
    action B (1:Op G) (send L v) = send L (action B (1:Op H) v) :=
  (action_slide B 1 1 L (by intro x; rfl) v).symm

theorem off_diagonal (i j : ι) (hs : MeasurableSet s) (v w : Joint E H) :
    (∫ y in s, inner ℂ (send (P.component i y) v) (send (P.component j y) w) ∂P.reference) =
      inner ℂ v (send (block (H := H) i j (P.op s)) w) := by
  let L : Op H →L[ℂ] ℂ :=
    (innerSL ℂ v).comp ((ContinuousLinearMap.apply ℂ (Joint E H) w).comp sendL)
  have he (y) : inner ℂ (send (P.component i y) v) (send (P.component j y) w) =
      L (block (H := H) i j (P.density y)) := by
    rw [← ContinuousLinearMap.adjoint_inner_right,send_adjoint,send_comp,P.row_product]
    rfl
  simp_rw [he]
  rw [L.integral_comp_comm ((block (H := H) i j).integrable_comp P.integrable).integrableOn,
    (block (H := H) i j).integral_comp_comm P.integrable.integrableOn,P.density_integral hs]
  rfl

theorem entangled (i j : ι) (hs : MeasurableSet s)
    (B : Op E) (v w : Joint E H) :
    (∫ y in s, inner ℂ (send (P.component i y) v)
      (action B (1:Op (Register ι H)) (send (P.component j y) w)) ∂P.reference) =
        inner ℂ v (send (block (H := H) i j (P.op s)) (action B (1:Op H) w)) := by
  simp_rw [commute_remote]
  exact P.off_diagonal i j hs v _


end Process
end Choi
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
