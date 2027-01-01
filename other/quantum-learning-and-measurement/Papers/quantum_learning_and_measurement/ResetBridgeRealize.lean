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

public import Papers.quantum_learning_and_measurement.ResetBridgePhaseGate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realizing angle trees by actual diagonal qubit gates
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


/-- `Menu.laboratory` in realizing angle trees by actual diagonal qubit gates. -/
def Menu.laboratory (m : Menu) : Bench where
  L := m.L
  n := fun _ => Bool
  fin := fun _ => inferInstance
  dec := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  gates := fun i => Gate.qubitPhase (m.γ i)
  permitted := m.permitted
  available := m.available

/-- `Tree.laboratory` in realizing angle trees by actual diagonal qubit gates. -/
def Tree.laboratory : Tree → Setup
  | .done => .done
  | .node m next => .node m.laboratory (fun i => (next i).laboratory)

theorem Tree.laboratory_tree (t : Tree) : t.laboratory.tree = t := by
  induction t with
  | done => rfl
  | node m next ih =>
    have hg : (fun i => (Gate.qubitPhase (m.γ i)).angle) = m.γ :=
      funext fun i => Gate.phase_angle _
    change Tree.node ⟨m.L,fun i => (Gate.qubitPhase (m.γ i)).angle,m.permitted,m.available⟩
      (fun i => (next i).laboratory.tree) = _
    rw [hg,funext ih]

/-- Setup Repeated in realizing angle trees by actual diagonal qubit gates. -/
inductive Setup.Repeated (γ : Angle) : Setup → Prop where
  | done : Repeated γ .done
  | node {m : Menu} {next : Fin m.L → Setup}
      (h : ∀ i, m.laboratory.gates i = Gate.qubitPhase γ)
      (children : ∀ i, Repeated γ (next i)) :
      Repeated γ (.node m.laboratory next)

theorem Tree.Stack.repeated {γ : Angle} {t : Tree} {l : List ℕ} (h : t.Stack γ l) :
    Setup.Repeated γ t.laboratory := by
  classical
  induction h with
  | done => exact .done
  | @node m next l hg _ _ _ he ih =>
    refine Setup.Repeated.node (m := m) (next := fun i => (next i).laboratory) ?_ ?_
    · intro i
      change Gate.qubitPhase (m.γ i) = Gate.qubitPhase γ
      rw [hg i]
    · intro i
      by_cases hi : m.allowed i
      · exact ih i hi
      · rw [he i hi]
        exact .done

theorem Tree.laboratory_optimal (t : Tree) (a d : Bool) (G : Gram) :
    IsGreatest {v | Setup.general a d t.laboratory G v} (t.value a d G) ∧
      IsGreatest {v | Setup.qubits a d t.laboratory G v} (t.value a d G) := by
  simpa only [t.laboratory_tree] using t.laboratory.optimal a d G

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
