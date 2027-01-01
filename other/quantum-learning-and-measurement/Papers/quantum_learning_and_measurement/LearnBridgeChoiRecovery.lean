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

public import Papers.quantum_learning_and_measurement.LearnBridgeChoiKraus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovering the original instrument on every output matrix element

The stack retains the Kraus label. Tracing this label recovers the given
Choi instrument on all events and input states.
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

/-- `component` is given by `(row i).comp (P.stack y)`. -/
def component (i : ι) (y : Y) := (row i).comp (P.stack y)

theorem row_product (i j : ι) (y : Y) :
    (P.component i y).adjoint.comp (P.component j y) =
      block (H := H) i j (P.density y) := by
  change (amplitude (CFC.sqrt (P.density y)) i).adjoint.comp
    (amplitude (CFC.sqrt (P.density y)) j) = _
  rw [block_effect,sqrt_effect (P.density_pos y)]

theorem recover (i j : ι) (hs : MeasurableSet s) :
    (∫ y in s, (P.component i y).adjoint.comp (P.component j y) ∂P.reference) =
      block (H := H) i j (P.op s) := by
  simp_rw [P.row_product]
  rw [(block (H := H) i j).integral_comp_comm P.integrable.integrableOn,P.density_integral hs]

/-- `channel` in recovering the original instrument on every output matrix element. -/
def channel (s : Set Y) (B : Matrix ι ι ℂ) :=
  ∑ i, ∑ j, B i j • block (H := H) i j (P.op s)

/-- `response` is given by `∑ i, ∑ j, B i j • (P.component i y).adjoint.comp (P.component j y)`.
-/
def response (B : Matrix ι ι ℂ) (y : Y) :=
  ∑ i, ∑ j, B i j • (P.component i y).adjoint.comp (P.component j y)

theorem response_integral (B : Matrix ι ι ℂ) (hs : MeasurableSet s) :
    (∫ y in s, P.response B y ∂P.reference) = P.channel s B := by
  let L := ∑ i, ∑ j, B i j • block (H := H) i j
  have he (y : Y) : P.response B y = L (P.density y) := by
    simp only [response,P.row_product,L,sum_apply,smul_apply]
  simp_rw [he]
  rw [L.integral_comp_comm P.integrable.integrableOn,P.density_integral hs]
  simp only [channel,L,sum_apply,smul_apply]

theorem joint_effect (hs : MeasurableSet s) (v : Joint E H) :
    (∫ y in s, ‖send (P.stack y) v‖^2 ∂P.reference) =
      reduced v (sumBlocks (H := H) ι (P.op s)) := by
  simp_rw [← reduced_effect]
  rw [(reduced v).integral_comp_comm P.stack_integrable.integrableOn,P.stack_integral hs]


end Process
end Choi
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
