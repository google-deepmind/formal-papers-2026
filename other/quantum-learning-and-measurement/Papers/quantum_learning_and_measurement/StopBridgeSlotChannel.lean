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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotReference

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U : Mat D} {F : Operation (Slots m D) (B × A)}

omit [DecidableEq B] in
theorem Experiment.single_effective_call (hf : Experiment F) (hm : 0 < m)
    (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D A B, Fintype.card S.R ≤ Fintype.card D * Fintype.card A ∧
      (∀ C : Mat (D × D), S.transform C =
        (m:ℂ)⁻¹ • ∑ i : Fin m, F (tensor (Function.update (fun _ => choiOp U) i C))) ∧
      (∀ C, Channel C → Valid (S.transform C)) ∧
      (S.install m U U = F (copies m (choiOp U))) ∧
      fderiv ℝ (S.install m U) U = fderiv ℝ (fun V => F (copies m (choiOp V))) U ∧
      Matches U (S.install m U) (original F) ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Mat (A × R)),
        Matches U (fun V => applyWith (S.install m U V) X)
          (fun V => applyWith (F (copies m (choiOp V))) X) := by
  classical
  obtain ⟨S,hr,_,hs⟩ := hf.simulator hm hu
  refine ⟨S,hr,fun C => by rw [hs,average_apply],fun _ => S.physical,
    (simultaneous hs hm hu).1.1,?_,simultaneous hs hm hu⟩
  rw [installed hs]
  exact derivative_eq hm hu F

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
