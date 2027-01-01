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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelineSchedule

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
variable {l r : List ℕ}
open MeasurablePolicy.Secant.Menu (Available CompactMenus)
open MeasurablePolicy.Secant.Menu.Ordered.Feed (Realizable laboratory)
variable [FiniteDimensional ℝ E] {b : ℕ → Menu E} {g : E →L[ℝ] ℝ}
/-- `point` is given by `if j = i then 1 else 0`. -/
def point (i j : ℕ) : ℝ := if j = i then 1 else 0

theorem point_weight (hi : i ∈ D) : Weights D (point i) := by
  constructor
  · intro j _
    unfold point
    split <;> norm_num
  simp [point,hi]

theorem point_reach (hi : i ∈ D) (j : ℕ) :
    reach D (point i) j = if j < i then 1 else 0 := by
  unfold reach
  rw [sum_eq_single_of_mem i hi]
  · simp [point]
  intro t _ ht
  simp [point,ht]

omit [FiniteDimensional ℝ E] in
theorem point_signal (hi : i ∈ D) (hm : i ≤ m) :
    signal a k m v D (point i) = ∑ j ∈ range i, (a (k+j)).width v := by
  unfold signal
  rw [← sum_subset (range_mono hm)]
  · refine sum_congr rfl fun j hj => ?_
    rw [point_reach hi,ite_eq_left (mem_range.mp hj),Real.sqrt_one,mul_one]
  intro j _ hj
  rw [point_reach hi,ite_eq_right (mt mem_range.mpr hj),Real.sqrt_zero,mul_zero]

omit [FiniteDimensional ℝ E] in
theorem point_value (hi : i ∈ D) (hm : i ≤ m) (R : ℕ → ℝ) :
    payoff a k m v D R (point i) = (∑ j ∈ range i, (a (k+j)).width v)^2 + R i := by
  rw [payoff,point_signal hi hm]
  simp [point,ite_mul,hi]

/-- `fixed` is given by `Menu.single (a j)`. -/
def fixed (a : ℕ → Gate E) (j : ℕ) := Menu.single (a j)

theorem fixed_width (i : ℕ) : (fixed a i).width v = (a i).width v := Menu.single_width _ _

theorem fixed_available (a : ℕ → Gate E) (j : ℕ) : Available E (fixed a j) :=
  .fixed _ (Set.finite_singleton _)

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
