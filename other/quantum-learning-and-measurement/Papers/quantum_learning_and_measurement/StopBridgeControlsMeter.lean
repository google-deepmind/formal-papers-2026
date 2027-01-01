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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsSandwich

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
/-- Abbreviation for `{s : Set ℝ // MeasurableSet s}`. -/
abbrev Event := {s : Set ℝ // MeasurableSet s}

/-- `cell` is given by `⟨{x | q.index x = i},q.measurable i⟩`. -/
def cell (q : Bins Ω) (i : Ω) : Event := ⟨{x | q.index x = i},q.measurable i⟩

/-- `event` in the companion construction. -/
def event (s : Event) : Bins Bool where
  index x := by classical exact decide (x ∈ s.val)
  measurable i := by
    classical
    cases i
    · simp only [decide_eq_false_iff_not]
      exact s.prop.compl
    simp only [decide_eq_true_eq]
    exact s.prop

theorem cell_true (s : Event) : cell (event s) true = s := by
  ext
  simp [cell,event]

/-- Fields of `Meter` for the companion construction: `outcome`, `positive`, `total`. -/
structure Meter (α : Type) [Fintype α] [DecidableEq α] where
  /-- `Meter.outcome` has type `VectorMeasure ℝ (Mat α)`. -/
  outcome : VectorMeasure ℝ (Mat α)
  /-- `Meter.positive` has type `∀ s, MeasurableSet s → (outcome s).PosSemidef`. -/
  positive : ∀ s, MeasurableSet s → (outcome s).PosSemidef
  /-- `Meter.total` has type `outcome Set.univ = 1`. -/
  total : outcome Set.univ = 1

/-- `Meter.read` is given by `rp (H.outcome s.val) (X x)`. -/
def Meter.read (H : Meter α) (X : ℝ → Mat α) (s : Event) (x : ℝ) :=
  rp (H.outcome s.val) (X x)

theorem Meter.bins (H : Meter α) (q : Bins Ω) :
    POVM (fun i => H.outcome (cell q i).val) := by
  refine ⟨fun i => H.positive _ (cell q i).prop,?_⟩
  have hd : Pairwise (Function.onFun Disjoint (fun i => (cell q i).val)) := by
    intro i j h
    exact Set.disjoint_left.mpr (fun _ hi hj =>
      h ((show _ = i from hi).symm.trans hj))
  have hu : (⋃ i, (cell q i).val) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨q.index x,rfl⟩
  have hh := VectorMeasure.of_disjoint_iUnion (v:=H.outcome) (fun i => (cell q i).prop) hd
  rw [hu,H.total,tsum_fintype] at hh
  exact hh.symm

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
