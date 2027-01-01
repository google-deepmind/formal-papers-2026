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

public import Papers.quantum_learning_and_measurement.ParityGateBasis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two output trace identities for a chronological pair of ports
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- Abbreviation for `Fin n → Space`. -/
abbrev ListSpace (n : ℕ) := Fin n → Space
/-- Abbreviation for `Fin n → Label`. -/
abbrev Assignment (n : ℕ) := Fin n → Label
/-- Abbreviation for `Fin n → Bool`. -/
abbrev Order (n : ℕ) := Fin n → Bool
/-- Abbreviation for `(Order n × Bool) → Mat (ListSpace n)`. -/
abbrev Panel (n : ℕ) := (Order n × Bool) → Mat (ListSpace n)

/-- The two partial traces of a (possibly scaled) two-call process. -/
def preceding (c : ℂ) (Z : Mat Space) (X : Mat Port) : Prop :=
  (∀ a b : D, (∑ r : D, X (r,a) (r,b)) = (1:Mat D) a b * c) ∧
  ∀ u v : Port, ∀ a b : D, (∑ r : D, Z (u,(r,a)) (v,(r,b))) = (1:Mat D) a b * X u v

/-- Depth in two output trace identities for a chronological pair of ports. -/
inductive Depth where | fresh | first | both

/-- `historyEntry` in two output trace identities for a chronological pair of ports. -/
def historyEntry (c : ℂ) (Z : Mat Space) (X : Mat Port) : Depth → Space → Space → ℂ
  | .fresh, _, _ => c
  | .first, u, v => X u.1 v.1
  | .both, u, v => Z u v

/-- `takePort` in two output trace identities for a chronological pair of ports. -/
def takePort : Bool → Port → Space → Space
  | false, t, u => (t,u.2)
  | true, t, u => (u.1,t)

/-- `beforeCall` is given by `if k then .first else .fresh`. -/
def beforeCall (k : Bool) : Depth := if k then .first else .fresh
/-- `afterCall` is given by `if k then .both else .first`. -/
def afterCall (k : Bool) : Depth := if k then .both else .first

lemma read_history {c : ℂ} {Z : Mat Space} {X : Mat Port} (h : preceding c Z X) (k : Bool)
    (u v : Space) (a b : D) :
    (∑ r : D, historyEntry c Z X (afterCall k)
      (takePort k (r,a) u) (takePort k (r,b) v)) =
    (1:Mat D) a b * historyEntry c Z X (beforeCall k) u v := by
  cases k
  · exact h.1 a b
  · exact h.2 u.1 v.1 a b

end QuantumLearning.SwitchParity


end

end Papers.quantum_learning_and_measurement
