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

public import Papers.quantum_learning_and_measurement.StopBridgeGradientTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
omit [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem push (hx : DifferentiableAt ℝ X 0) (C : Operation α β) :
    DifferentiableAt ℝ (C.push ∘ X) 0 :=
  C.map.toContinuousLinearMap.differentiableAt.comp 0 hx

theorem output (b : Block E) {A : Fin b.count → Type}
    (C : ∀ i, Operation (b.rows i) (A i)) (i : Fin b.count) :
    DifferentiableAt ℝ (b.output C i) 0 := by
  let f := fun x => WordFamily.onWord (Tester.calls b.grid i)
      (fun j => Unitary.matrix ((b.gates j).U x))
  exact push (tensor (f:=f) (fun j => gate (b.gates j))) (C i)

theorem archive (h : Archive Ω T X P) (hx : DifferentiableAt ℝ X 0) (y : Ω) :
    DifferentiableAt ℝ (P y) 0 := by
  induction h with
  | @measure α _ _ X H _ =>
    exact (pairMap (H y)).toContinuousLinearMap.differentiableAt.comp 0 hx
  | @process α ι _ _ _ A _ _ C T X G _ _ ih =>
    exact DifferentiableAt.fun_sum (A:=fun i => G i y) (u:=univ) fun i _ =>
      ih i (push hx (C i))
  | @step α _ _ b A _ _ C child X G _ _ ih =>
    exact DifferentiableAt.fun_sum (A:=fun i => G i y) (u:=univ) fun i _ =>
      ih i (joint hx (output b C i))

theorem physical (h : Physical T P) (y : Ω) : DifferentiableAt ℝ (P y) 0 := by
  obtain ⟨α,_,_,Z,_,_,h⟩ := h
  exact archive h (differentiableAt_const _) y

end Gradient
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
