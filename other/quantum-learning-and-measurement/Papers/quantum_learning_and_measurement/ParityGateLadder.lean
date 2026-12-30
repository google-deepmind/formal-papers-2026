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

public import Papers.quantum_learning_and_measurement.ParityGateTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Partial traces across an arbitrary interleaving of pairs
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ} {c : ℂ}

/-- Abbreviation for `Fin n → Depth`. -/
abbrev Stage := Fin n → Depth

/-- `logbook` is given by `Matrix.of fun u v => ∏ j, historyEntry c (Z j) (X j) (s j) (u j) (v
j)`. -/
def logbook (c : ℂ) (Z : Fin n → Mat Space) (X : Fin n → Mat Port) (s : Stage (n := n)) :
    Mat (ListSpace n) :=
  Matrix.of fun u v => ∏ j, historyEntry c (Z j) (X j) (s j) (u j) (v j)

/-- `attach` is given by `Function.update u i (takePort k (r,a) (u i))`. -/
def attach (i : Fin n) (k : Bool) (r a : D) (u : ListSpace n) :=
  Function.update u i (takePort k (r,a) (u i))

lemma logbook_empty (Z : Fin n → Mat Space) (X : Fin n → Mat Port) (u v : ListSpace n) :
    logbook c Z X (fun _ => .fresh) u v = c^n := by simp [logbook,historyEntry]

lemma logbook_full (Z : Fin n → Mat Space) (X : Fin n → Mat Port) :
    logbook c Z X (fun _ => .both) = Stream.tensor Z := by
  ext u v
  simp [logbook,historyEntry,Stream.tensor_apply]

lemma next_call {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding c (Z j) (X j)) (s : Stage (n := n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (u v : ListSpace n) (a b : D) :
    (∑ r : D, logbook c Z X (Function.update s i (afterCall k))
        (attach i k r a u) (attach i k r b v)) =
      (1:Mat D) a b * logbook c Z X s u v := by
  classical
  let w := ∏ j ∈ Finset.univ.erase i, historyEntry c (Z j) (X j) (s j) (u j) (v j)
  have step (r : D) : logbook c Z X (Function.update s i (afterCall k))
      (attach i k r a u) (attach i k r b v) =
      historyEntry c (Z i) (X i) (afterCall k)
        (takePort k (r,a) (u i)) (takePort k (r,b) (v i)) * w := by
    unfold logbook
    rw [Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [attach,Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have prev : logbook c Z X s u v =
      historyEntry c (Z i) (X i) (beforeCall k) (u i) (v i) * w := by
    rw [logbook,Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hi]
  simp only [step,← Finset.sum_mul,read_history (h i),prev,mul_assoc]

end QuantumLearning.SwitchParity


end

end Papers.quantum_learning_and_measurement
