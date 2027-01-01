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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabel
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint pointwise approximation using actual representatives of each cell
-/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace QuantumLearning.ProductTest

variable {X I : Type*} [MeasurableSpace X]

theorem approximate [Countable I] {T : Type*} [MetricSpace T]
    {f : I → X → T} (hf : ∀ i, StronglyMeasurable (f i)) :
    ∃ L : ℕ → Label X, ∀ i x,
      Tendsto (fun k => f i ((L k).snap x)) atTop (𝓝 (f i x)) := by
  classical
  choose D hD hcl using fun i => (hf i).isSeparable_range
  have : ∀ i, Countable (D i) := fun i => (hD i).to_subtype
  let J := (Σ i, D i) × ℕ
  let U : J → Set X := fun j =>
    {x | dist (f j.1.1 x) j.1.2.val < 1 / ((j.2 : ℝ) + 1)}
  have hU (j : J) : MeasurableSet (U j) :=
    ((hf _).dist stronglyMeasurable_const).measurableSet_lt stronglyMeasurable_const
  obtain ⟨L, hL⟩ := resolve_countable U hU
  refine ⟨L, fun i x => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (hcl i (Set.mem_range_self x))
    (1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hL (⟨i, ⟨y, hy⟩⟩, m) x] with k hk
  have hd' : dist (f i ((L k).snap x)) y < 1 / ((m : ℝ) + 1) := hk.mpr hd
  have ht := dist_triangle_right (f i ((L k).snap x)) (f i x) y
  exact ht.trans_lt (by linarith only [hd', hd, hm])


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
