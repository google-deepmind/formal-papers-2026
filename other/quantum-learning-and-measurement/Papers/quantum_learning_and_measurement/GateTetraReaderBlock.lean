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

public import Papers.quantum_learning_and_measurement.GateTetraReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two queries and a measurement induce a laboratory operation
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
open QuantumLearning.Reset.Ports

variable {n : ℕ}

/-- An isometry has just one recorded Kraus branch. -/
lemma lab_isometry {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {s : Stage (n := n)} {ρ : RegisterLaw n A} {p : Report n}
    (K : Matrix B A ℂ) (hk : Kᴴ * K = 1)
    (h : Lab n s (active K ρ) p) : Lab n s ρ p := by
  have h' := Lab.operate (ρ:=ρ) (s:=s) (fun _ : Unit => K)
    (by simpa using hk) (fun _ => p) (fun _ => h)
  have hp : collectPaths (fun _ : Unit => p) = p := by
    funext b g
    simp [collectPaths]
  rwa [hp] at h'

/-- `spentHere` is given by `Function.update (Function.update s i (afterCall false)) i (afterCall
true)`. -/
def spentHere (s : Stage (n := n)) (i : Fin n) : Stage (n:=n) :=
  Function.update (Function.update s i (afterCall false)) i (afterCall true)

lemma still_fresh {s : Stage (n := n)} {i j : Fin n} (hne : j ≠ i)
    (h : s j = .fresh) : spentHere s i j = .fresh := by
  simp [spentHere, Function.update_of_ne hne, h]

/-- On every readout, the laboratory has used both calls to i and
returns to a one-dimensional register before the next device. -/
theorem read_one {s : Stage (n := n)} (i : Fin n) (h : s i = .fresh)
    (ρ : RegisterLaw n Unit) (p : Label × Port → Report n)
    (k : ∀ g, Lab n (spentHere s i) (resetAt i ρ g) (p g)) :
    Lab n s ρ (collectPaths p) := by
  apply lab_isometry bellColumn bell_column_unit
  refine Lab.query i false h ?_
  apply lab_isometry step step_unitary
  refine Lab.query i true (by simp [beforeCall,afterCall]) ?_
  exact Lab.operate readers all_readers p k

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
