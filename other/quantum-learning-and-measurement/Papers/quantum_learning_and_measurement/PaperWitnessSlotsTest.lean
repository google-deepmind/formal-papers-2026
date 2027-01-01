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

public import Papers.quantum_learning_and_measurement.PaperWitnessRegister
public import Papers.quantum_learning_and_measurement.StopBridgeSlotClassical
public import Papers.quantum_learning_and_measurement.StopBridgeSlotRadius

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Use the two-call, rank-two star record in the effective-call construction.
The channel output includes the whole record. -/

open Matrix Phase Phase.UnitaryMemory Phase.VectorMemory Phase.MemorySchedule
open Phase.Radius Phase.Radius.Slot
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.SlotsTest

open CombFactor hiding traceNorm
open StopBridge Register Block.Lower


/-- Abbreviation for `Star.U 2 0`. -/
abbrev U := Star.U 2 0
theorem unitary : Uᴴ * U = 1 := (Star.sensor 2).unitary 0

theorem active_classical :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (J : Register.Experiment H),
      JointTester J ∧ (infoMatrix (outputs J)).rank = 2 ∧
      ∃ S : Simulator Model Unit H, Fintype.card S.R ≤ Fintype.card Model ∧
        probabilities S 2 U U = outputLaw J (Star.U 2) 0 ∧
        ∀ (i : Fin 2) (b : H), ∃ d : ℝ,
          HasDerivAt (fun t : ℝ => probabilities S 2 U (Star.U 2 (Pi.single i t)) b) d 0 ∧
          HasDerivAt (fun t : ℝ => outputLaw J (Star.U 2) (Pi.single i t) b) d 0 := by
  classical
  obtain ⟨H,_,J,hj,hi⟩ := active
  obtain ⟨S,hs,hp⟩ := classical_slot hj (by decide) unitary
  exact ⟨H,_,inferInstance,J,hj,hi,S,hs,hp 2 (Star.U 2) (Star.A 2) (Star.sensor 2) rfl⟩

/-- `experiment` is given by `(asChannel H).comp (Slot.record J)`. -/
def experiment {H : Type} [DecidableEq H] (J : Register.Experiment H) :=
  (asChannel H).comp (Slot.record J)

theorem effective_record :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (J : Register.Experiment H),
      JointTester J ∧ (infoMatrix (outputs J)).rank = 2 ∧
      ∃ S : Simulator Model Unit H,
        S.transform = average U (experiment J) ∧
        Radius.Matches U (S.install 2 U) (original (experiment J)) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Mat (Unit × R)),
          Radius.Matches U (fun V => applyWith (S.install 2 U V) X)
            (fun V => applyWith (original (experiment J) V) X) := by
  classical
  obtain ⟨H,_,J,hj,hi⟩ := active
  have hf : Slot.Experiment (experiment J) := (tester_experiment hj).experiment
  obtain ⟨S,_,_,hS⟩ := hf.simulator (by decide) unitary
  exact ⟨H,_,_,J,hj,hi,S,hS,simultaneous hS (by decide) unitary⟩

theorem equivalent_test :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (J : Register.Experiment H),
      JointTester J ∧ (infoMatrix (outputs J)).rank = 2 ∧
      ∃ (ι : Type) (_ : Fintype ι) (K : Matrix (H × ι) (Slots 2 Model × Unit) ℂ),
        ChannelTest K ∧ Radius.output K = original (experiment J) := by
  classical
  obtain ⟨H,_,J,hj,hi⟩ := active
  exact ⟨H,_,_,J,hj,hi,(tester_experiment hj).experiment.as_test⟩


end QuantumLearning.PaperWitness.SlotsTest
end

end Papers.quantum_learning_and_measurement
