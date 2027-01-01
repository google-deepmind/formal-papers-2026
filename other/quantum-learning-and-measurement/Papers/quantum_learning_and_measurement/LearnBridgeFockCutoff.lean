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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockSteps

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite particle cutoffs of the creation and annihilation operators
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}

/-- `raiseOp` is given by `∑ n ∈ range k, entry n`. -/
def raiseOp (k : ℕ) : E →L[ℂ] Op (Space E) := ∑ n ∈ range k, entry n

/-- `lowerOp` is given by `(raiseOp k f).adjoint`. -/
def lowerOp (k : ℕ) (f : E) : Op (Space E) := (raiseOp k f).adjoint

theorem raise_apply (f : E) (k : ℕ) (u : Space E) :
    raiseOp k f u = ∑ n ∈ range k, put (n+1) (up n f (u n)) := by
  rw [raiseOp,sum_apply,sum_apply]
  exact sum_congr rfl fun n _ => entry_apply f n u

theorem lower_apply (f : E) (k : ℕ) (u : Space E) :
    lowerOp k f u = ∑ n ∈ range k, put n (down n f (u (n+1))) := by
  rw [lowerOp,raiseOp,sum_apply,map_sum,sum_apply]
  exact sum_congr rfl fun n _ => adjoint_entry f n u

theorem raise_put (f : E) (v : Grade E n) (k : ℕ) :
    raiseOp k f (put n v) = if n < k then put (n+1) (up n f v) else 0 := by
  rw [raise_apply]
  by_cases hn : n < k
  · rw [ite_eq_left hn,sum_eq_single_of_mem n (mem_range.mpr hn)]
    · rw [get_put]
    intro i _ hi
    rw [get_other v hi,map_zero,map_zero]
  rw [ite_eq_right hn]
  refine sum_eq_zero fun i hh => ?_
  have hi : i ≠ n := ne_of_lt ((mem_range.mp hh).trans_le (le_of_not_gt hn))
  rw [get_other v hi,map_zero,map_zero]

theorem lower_succ (f : E) (v : Grade E (n + 1)) (k : ℕ) :
    lowerOp k f (put (n+1) v) = if n < k then put n (down n f v) else 0 := by
  rw [lower_apply]
  by_cases hn : n < k
  · rw [ite_eq_left hn,sum_eq_single_of_mem n (mem_range.mpr hn)]
    · rw [get_put]
    intro i _ hi
    rw [get_other v (Nat.succ_ne_succ_iff.mpr hi),map_zero,map_zero]
  rw [ite_eq_right hn]
  refine sum_eq_zero fun i hh => ?_
  have hi : i ≠ n := ne_of_lt ((mem_range.mp hh).trans_le (le_of_not_gt hn))
  rw [get_other v (Nat.succ_ne_succ_iff.mpr hi),map_zero,map_zero]

theorem lower_ground (f : E) (v : Grade E 0) (k : ℕ) :
    lowerOp k f (put 0 v) = 0 := by
  rw [lower_apply]
  exact sum_eq_zero fun n _ => by rw [get_other v n.succ_ne_zero,map_zero,map_zero]


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
