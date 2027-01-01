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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionTable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact conversion from sampled norms to distances in the decision theorem
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


theorem weighted_distance (ps : List Panel) {k : ℝ} (hk : 0 ≤ k) (z : ℂ) :
    dist (input ps k) (background ps k z) = k*blockSpeed (z.re,z.im) ps := by
  rw [dist_eq_norm_sub,PiLp.norm_eq_of_L1,Fintype.sum_prod_type]
  simp only [PiLp.sub_apply]
  change (∑ j : Fin ps.length, ∑ i, ‖(k*coeff i) • value (ps.get j) i -
    (k*coeff i) • z‖) = _
  simp only [panel_norm _ _ hk,← Finset.mul_sum,sum_panels,blockSpeed]

theorem length_zero (p : Point) : p.length (0,0) = p.amplitude := by
  have h (n : ℤ) : (n.natAbs:ℝ)^2 = (n:ℝ)^2 := by
    rw [← Int.cast_natCast (R:=ℝ) n.natAbs,Int.natCast_natAbs,Int.cast_abs,sq_abs]
  simp only [Point.length,Point.dx,Point.dy,Point.amplitude,Point.power,
    Nat.cast_add,Nat.cast_pow,h,sub_zero]

theorem speed_zero (ps : List Panel) : blockSpeed (0,0) ps = idealSlope ps := by
  have h : panelSpeed (0,0) = Panel.magnitude := by
    funext p
    simp only [panelSpeed,length_zero,Panel.magnitude]
  rw [blockSpeed,h,idealSlope]

/-- `action` is given by `Metric.infDist (input template k) (constants template k : Set _)`. -/
def action (k : ℝ) := Metric.infDist (input template k) (constants template k : Set _)

theorem signal_norm {k : ℝ} (hk : 0 ≤ k) : ‖input template k‖ = k*reference := by
  have h := weighted_distance template hk 0
  rw [map_zero,dist_zero_right,Complex.zero_re,Complex.zero_im,speed_zero] at h
  exact h

theorem known {k : ℝ} (hk : 0 ≤ k) : separation (input template k) ⊥ = clip (k*reference) := by
  rw [separation,Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,signal_norm hk]

theorem unknown {k : ℝ} (hk : 0 ≤ k) :
    k * ((56794466232088:ℝ)*lowScale/units16) ≤ action k ∧ action k ≤ k*fitUpper := by
  constructor
  · apply (Metric.le_infDist (constants template k).nonempty).mpr
    rintro _ ⟨z,rfl⟩
    rw [weighted_distance _ hk]
    exact mul_le_mul_of_nonneg_left (offset_bound _) hk
  · let w := perfectTiming.fit.center
    let z : ℂ := ⟨w.1,w.2⟩
    have h : background template k z ∈ constants template k := ⟨_,rfl⟩
    refine (Metric.infDist_le_dist_of_mem h).trans ?_
    rw [weighted_distance _ hk]
    exact mul_le_mul_of_nonneg_left center_bound hk

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
