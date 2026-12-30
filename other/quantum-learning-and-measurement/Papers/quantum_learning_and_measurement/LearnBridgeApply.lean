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

public import Papers.quantum_learning_and_measurement.LearnBridgeResolve
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Passing from tests on a countable family to moving input vectors
-/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace QuantumLearning.ProductTest

variable {X I : Type*} [MeasurableSpace X]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem apply_dist {A : E →L[ℝ] F} (ha : ‖A‖ ≤ 1) (u v : E) :
    dist (A u) (A v) ≤ dist u v := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact (A.le_of_opNorm_le ha _).trans_eq (one_mul _)

theorem moving {A : E →L[ℝ] F} {B : ℕ → E →L[ℝ] F}
    (ha : ‖A‖ ≤ 1) (hb : ∀ k, ‖B k‖ ≤ 1)
    {u : E} {v : ℕ → E} (hv : Tendsto v atTop (𝓝 u))
    (h : ∀ j, Tendsto (fun k => B k (v j)) atTop (𝓝 (A (v j)))) :
    Tendsto (fun k => B k (v k)) atTop (𝓝 (A u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hv _ hε').exists
  filter_upwards [Metric.tendsto_nhds.mp hv _ hε', Metric.tendsto_nhds.mp (h j) _ hε']
    with k hk hk'
  have h₁ := (dist_triangle (B k (v k)) (B k (v j)) (A u)).trans
    (add_le_add (apply_dist (hb k) _ _) (dist_triangle _ (A (v j)) _))
  refine h₁.trans_lt ?_
  linarith only [hk, hk', hj, apply_dist ha (v j) u, dist_triangle_right (v k) (v j) u]


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
