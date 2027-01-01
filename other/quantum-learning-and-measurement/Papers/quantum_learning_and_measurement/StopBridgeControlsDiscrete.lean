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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsExecution

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
variable {Q : Event → ℝ → ℝ}

variable {H : Ω → Mat α} {g : Ω → ℝ}
open scoped Classical in
/-- `record` is given by `∑ i, if g i ∈ s.val then P i x else 0`. -/
def record (P : Ω → ℝ → ℝ) (g : Ω → ℝ) (s : Event) (x : ℝ) :=
  ∑ i, if g i ∈ s.val then P i x else 0

open scoped Classical in
/-- `discrete` in the companion construction. -/
def discrete (hh : POVM H) (g : Ω → ℝ) : Meter α where
  outcome := ∑ i, VectorMeasure.dirac (g i) (H i)
  positive s hs := by
    rw [FunLike.coe_sum,Finset.sum_apply]
    apply Matrix.posSemidef_sum
    intro i _
    by_cases hi : g i ∈ s
    · rw [VectorMeasure.dirac_apply_of_mem hs hi]
      exact hh.positive _
    rw [VectorMeasure.dirac_apply_of_notMem hi]
    exact .zero
  total := by
    rw [FunLike.coe_sum,Finset.sum_apply]
    simp only [VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _),hh.total]

open scoped Classical in
theorem record_finish (X : ℝ → Mat α) (hh : POVM H) (g : Ω → ℝ) :
    record (fun y x => rp (H y) (X x)) g = (discrete hh g).read X := by
  funext s x
  unfold record Meter.read
  rw [rp_comm]
  change _ = pairMap (X x) ((∑ i, VectorMeasure.dirac (g i) (H i)) s.val)
  rw [FunLike.coe_sum,Finset.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : g i ∈ s.val
  · rw [ite_eq_left hi,VectorMeasure.dirac_apply_of_mem s.prop hi]
    exact rp_comm _ _
  rw [ite_eq_right hi,VectorMeasure.dirac_apply_of_notMem hi,map_zero]

open scoped Classical in
theorem record_merge [Fintype ι] (R : ι → Ω → ℝ → ℝ) (g : Ω → ℝ) :
    record (marginal R) g = marginal (fun i => record (R i) g) := by
  funext s x
  unfold record marginal
  rw [sum_comm (f:=fun i y => if g y ∈ s.val then R i y x else 0)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : g i ∈ s.val <;> simp [hi]

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
