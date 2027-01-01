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

public import Papers.quantum_learning_and_measurement.ResetBridgeRealize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The envelope in the operational model

The supremum in each contrast is over actual tests. A flag allows the
qubit restriction and a separate flag controls the isolated archive.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Filter Topology ResetInventory Endpoint
namespace Setup

variable {m : ℕ} {z : ℝ}


/-- `performance` is given by `sSup {v | if small then qubits archive declared S Tree.prior v else
general archive declared S Tree.prior v}`. -/
def performance (S : Setup) (small archive declared : Bool) :=
  sSup {v | if small then qubits archive declared S Tree.prior v
    else general archive declared S Tree.prior v}

theorem performance_eq (S : Setup) (r a d : Bool) :
    S.performance r a d = S.tree.value a d Tree.prior := by
  cases r
  · exact (S.optimal a d Tree.prior).1.csSup_eq
  · exact (S.optimal a d Tree.prior).2.csSup_eq

theorem profile (S : ℕ → Setup) (r q a b : Bool) (hz : 0 ≤ z)
    (hb : ∀ᶠ m in atTop, Tree.exactCalls m (S m).tree)
    (hle : ∀ y : ℝ, 2*z < y → ∀ᶠ m : ℕ in atTop,
      Real.sqrt (Real.log m)*(S m).performance q b true < y) :
    ∀ v, Tree.curve z < v → ∀ᶠ m in atTop, (S m).performance r a false < v := by
  simp only [performance_eq] at hle ⊢
  exact Tree.profile (T := fun m => (S m).tree) a b false hz
    (hb.mono fun _ h => h.budget_eq.le) hle

/-- `repeated` is given by `(experiment canonical z m).laboratory`. -/
def repeated (z : ℝ) (m : ℕ) : Setup := (experiment canonical z m).laboratory

theorem repeated_gates (z : ℝ) (m : ℕ) :
    Repeated (Endpoint.angle z m (canonical.schedule m)) (repeated z m) :=
  (Endpoint.stack canonical z m).repeated

theorem repeated_tree (z : ℝ) (m : ℕ) :
    (repeated z m).tree = experiment canonical z m := Tree.laboratory_tree _

theorem repeated_permutations (z : ℝ) (m : ℕ) (l : List ℕ) :
    l ∈ (repeated z m).tree.durations ↔ l.Perm (inventory m (canonical.schedule m)) := by
  rw [repeated_tree]
  exact (Endpoint.stack canonical z m).durations l

theorem repeated_exact (z : ℝ) :
    ∀ᶠ m in atTop, Tree.exactCalls m (repeated z m).tree := by
  simp only [repeated_tree]
  exact Tree.experiment_exact z

theorem simultaneous (hz : 0 ≤ z) (r q a b : Bool) :
    Tendsto (fun m : ℕ => Real.sqrt (Real.log m)*(repeated z m).performance q b true)
      atTop (𝓝 (2*z)) ∧
    Tendsto (fun m => (repeated z m).performance r a false) atTop (𝓝 (Tree.curve z)) := by
  simp only [performance_eq,repeated_tree]
  exact ⟨declared_limit _ hz _,stop_limit _ hz _⟩

end Setup
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
