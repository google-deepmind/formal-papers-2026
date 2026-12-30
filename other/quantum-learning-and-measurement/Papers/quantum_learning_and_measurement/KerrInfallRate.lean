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

public import Papers.quantum_learning_and_measurement.KerrInfallEnvelope
public import Papers.quantum_learning_and_measurement.KerrInfallPotential
public import Papers.quantum_learning_and_measurement.KerrInfallChart

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The proper-time rate between two integrable functions of radius
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

/-- `kernel` is given by `Real.sqrt r / Real.sqrt 2 * (approxRoot k (c*r) - a/r^2)`. -/
def kernel (c k a r : ℝ) := Real.sqrt r / Real.sqrt 2 * (approxRoot k (c*r) - a/r^2)

theorem root_identity {r y d : ℝ} (hr : 0 < r) (hy : y < 1) (hd : 0 ≤ d) :
    (r^2+d) * (1 / Real.sqrt (2*r^3*(1-y))) =
    Real.sqrt r / Real.sqrt 2 * ((1+d/r^2)*amp y) := by
  have hh := sub_pos.mpr hy
  have ha := amp_nonneg y
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,div_pow,Real.sq_sqrt hr.le,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    Real.sq_sqrt (show 0 ≤ 2*r^3*(1-y) by positivity),amp_sq hy]
  field_simp

theorem infall_identity {u : Momentum} (p : Example u) {x : ℝ} (hx : x ∈ Icc 0 atH) :
    properRate u x =
      Real.sqrt (radius x) / Real.sqrt 2 *
        ((1+corr u x/(radius x)^2)*amp (reduced u (radius x))) := by
  have hr := exterior_interval hx
  have hp : 0 < radius x := by linarith only [hr.1]
  have hy : reduced u (radius x) < 1 := by
    unfold reduced
    linarith only [(linear_bound p hr).2,(tail_ratio hr (tail_bound p hr)).1]
  unfold properRate sigma minoRate factor
  rw [potential_identity p.toDrop hp]
  exact root_identity hp hy (polar_limit p hx).1

theorem kernel_order {c C k a r : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hC : c ≤ C) (hk : 0 ≤ k) :
    kernel c k a r ≤ kernel C k a r := by
  have hp := hc.trans hC
  unfold kernel approxRoot
  gcongr

theorem infall_bounds {u : Momentum} (p : Example u) {x : ℝ} (hx : x ∈ Icc 0 atH) :
    kernel 0.00000124653 0.25 0.26 (radius x) ≤ properRate u x ∧
    properRate u x ≤ kernel 0.00000124654 0.4 0.18 (radius x) := by
  have hr := exterior_interval hx
  have hp : 0 ≤ radius x := by linarith only [hr.1]
  have hc : 0 ≤ binding u := by linarith only [p.bound.1]
  obtain ⟨ha,hb⟩ := amplified hr (linear_bound p hr) (tail_bound p hr) (polar_limit p hx)
  rw [infall_identity p hx]
  refine ⟨(kernel_order hp (by norm_num) p.bound.1 (by norm_num)).trans ?_,
    le_trans ?_ (kernel_order hp hc p.bound.2 (by norm_num))⟩
  · exact mul_le_mul_of_nonneg_left ha (by positivity)
  · exact mul_le_mul_of_nonneg_left hb (by positivity)

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
