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

public import Papers.quantum_learning_and_measurement.StopBridgeRunError

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

namespace Timing

variable {α u v a b : ℝ} {k g s j : ℕ} {ls : List ℕ}

/-- `squares` is given by `(ls.map fun j : ℕ => ((j:ℝ)+1)^2).sum`. -/
def squares (ls : List ℕ) : ℝ :=
  (ls.map fun j : ℕ => ((j:ℝ)+1)^2).sum

theorem walk_independent (hu : 0 ≤ u) (ls : List ℕ) :
    walk 0 u ls ^ 2 = u^2 + squares ls := by
  induction ls using List.reverseRecOn with
  | nil => simp [squares]
  | append_singleton ls j ih =>
    rw [walk_last,stretch_sq le_rfl (walk_nonneg _ hu _) (by positivity),ih]
    simp [squares,add_assoc]

theorem independent (hp : 0 < p) (hl : ls ≠ []) :
    precision p (cuts p 0 ls) = p * squares ls := by
  rw [mapped hp (Nat.zero_le _) hl,show ratio p 0 = 0 by simp [ratio],
    walk_independent le_rfl]
  simp

theorem packed_independent (hp : 0 < p) (g s : ℕ) :
    precision p (List.replicate g p ++ List.replicate s 0) =
      p * (((g:ℝ)+1)^2 + s) := by
  rw [← packed_cuts,independent hp (by simp)]
  simp [squares,List.map_replicate,List.sum_replicate]

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
