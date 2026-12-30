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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleResidual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bound on the action of the two residual waveforms
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- `fitCost` is given by `minor * (leading + curvatureCost * (leading*swing^2/2))`. -/
def fitCost := minor * (leading + curvatureCost * (leading*swing^2/2))

theorem slot_bound (i : Tick) (b : Bool) :
    ‖circular 0 (i,b)-steady midValue (i,b)‖ ≤
    weight i * (minor*(turn i + curvatureCost*(turn i)^3)) := by
  change ‖weight i • orbitWave (pulseAngle 0 (i,b)) - weight i • midValue‖ ≤ _
  have he : |pulseAngle 0 (i,b)| = turn i := by
    cases b <;> simp [pulseAngle,abs_of_nonneg (turn_bounds i).1]
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
  exact (distance_residual _).trans_eq (by rw [he])

theorem fit_cost : ‖circular 0-steady midValue‖ ≤ fitCost := by
  rw [PiLp.norm_eq_of_L1,Fintype.sum_prod_type,fitCost,← moment_three,← moment_one,
    Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  simp only [PiLp.sub_apply]
  exact (add_le_add (slot_bound i true) (slot_bound i false)).trans_eq (by ring)

theorem fit_numeric : fitCost ≤ 10193/10^38 := by
  have hu := pow_le_pow_left₀ swing_range.1 swing_range.2 2
  have hl := leading_range.2
  have he := mul_le_mul hl hu (sq_nonneg swing) (by norm_num)
  have h1 : leading + curvatureCost * (leading*swing^2/2) ≤
      52121122/10^41 + 3336/1000 * ((52121122/10^41)*(199099/10^7:ℝ)^2/2) := by
    unfold curvatureCost
    linarith only [hl,he]
  unfold fitCost
  exact (mul_le_mul_of_nonneg_left h1 axis_positive.2.le).trans
    (by linarith only [axis_limits.2.2.2])

theorem opposition_bound :
    separation (circular 0) constantSky ≤ 10193/10^38 := by
  have hx : steady midValue ∈ constantSky := ⟨_,rfl⟩
  have hh := Metric.infDist_le_dist_of_mem (x:=circular 0) hx
  rw [dist_eq_norm] at hh
  exact (min_le_left _ _).trans (hh.trans (fit_cost.trans fit_numeric))

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
