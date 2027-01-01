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

public import Papers.quantum_learning_and_measurement.ResetBridgeOrdering

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The complete set of orders in the 234-call experiment
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


/-- `schedule` is given by `[[23,1,4,5,1,2,65,9,38,86], [23,1,4,5,1,2,86,9,38,65],
[23,1,4,5,2,1,9,38,65,86], [23,1,4,5,2,1,86,9,38,65], [23,5,1,4,1,2,38,9,65,86],
[23,5,1,4,1,2,65,9,38,86]]`. -/
def schedule : List (List ℕ) :=
  [[23,1,4,5,1,2,65,9,38,86],
   [23,1,4,5,1,2,86,9,38,65],
   [23,1,4,5,2,1,9,38,65,86],
   [23,1,4,5,2,1,86,9,38,65],
   [23,5,1,4,1,2,38,9,65,86],
   [23,5,1,4,1,2,65,9,38,86]]

/-- `stock` is given by `[1,1,2,4,5,9,23,38,65,86]`. -/
def stock : List ℕ := [1,1,2,4,5,9,23,38,65,86]

theorem Row.ordering (r : Row) (hl : ∀ n ∈ r.l, 0 < n) (hr : ∀ n ∈ r.r, 0 < n) :
    r.tree.Orders [r.w.J::r.l,r.w.L::r.r] :=
  Tree.Orders.choice r.w (.fixed pulse hl) (.fixed pulse hr)

theorem order_spec : sixOrders.tree.Orders schedule := by
  rw [sixOrders_tree]
  have hL := rowL.ordering (by simp [rowL]) (by simp [rowL])
  have hH := rowH.ordering (by simp [rowH]) (by simp [rowH])
  have hC := rowC.ordering (by simp [rowC]) (by simp [rowC])
  have hM := Tree.Orders.choice (Three.window pulse)
    (hL.delay pulse (by decide : 0 < 2)) (hH.delay pulse (by decide : 0 < 1))
  have hP := Tree.Orders.choice parent
    (hM.series pulse (l := [4,5]) (by simp)) (hC.series pulse (l := [1,4,1,2]) (by simp))
  exact hP.delay pulse (by decide : 0 < 23)

theorem order_count : schedule.length = 6 ∧ schedule.Nodup := by decide

theorem inventory (l : List ℕ) (hl : l ∈ sixOrders.tree.durations) : l.Perm stock := by
  have h : ∀ x ∈ schedule, x.Perm stock := by decide
  exact h l ((order_spec l).mp hl)

theorem exact_calls : Tree.exactCalls 234 sixOrders.tree := by
  intro l hl
  exact (inventory l hl).sum_eq.trans (by decide)

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
