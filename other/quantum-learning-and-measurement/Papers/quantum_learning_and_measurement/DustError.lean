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

public import Papers.quantum_learning_and_measurement.DustUnique

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The error from evaluating the acceleration at the initial separation
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

variable {E x v : ℝ → ℂ} {T A : ℝ} {b : ℂ}

theorem Small.separation_bound (e : Small E T A) (hs : T ^ 2 * A ≤ 1 / 2)
    (h : Trajectory vacuum E T x v) (hx : x 0 = b) (hv : v 0 = 0) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ 2*‖b‖ := by
  have hq := mul_nonneg (sq_nonneg T) e.bound
  let X := restrictPath h
  have hX : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ ‖X‖ :=
    fun s ht => X.norm_coe_le_norm ⟨s,ht⟩
  have hm : ‖X‖ ≤ ‖b‖ + T^2*A*‖X‖ := by
    refine (X.norm_le (by positivity)).mpr fun t => ?_
    change ‖x t‖ ≤ _
    rw [motion_eq h e.field hx hv t.property]
    exact (norm_add_le _ _).trans (add_le_add_right
      (evolve_bound e.bound (norm_nonneg _) e.size hX t.property) _)
  have hu : ‖X‖ ≤ 2*‖b‖ := by
    linarith only [hm,mul_le_mul_of_nonneg_right hs (norm_nonneg X)]
  exact fun t ht => (hX t ht).trans hu

theorem Small.first_error (e : Small E T A) (hs : T ^ 2 * A ≤ 1 / 2)
    (h : Trajectory vacuum E T x v) (hx : x 0 = b) (hv : v 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(x t - b) - pull (shear E t) b‖ ≤ 2*(T^2*A)^2 * ‖b‖ := by
  have hq := mul_nonneg (sq_nonneg T) e.bound
  have hd : ∀ s ∈ Icc 0 T, ‖x s - b‖ ≤ (T^2*A)*(2*‖b‖) := by
    intro s hh
    rw [motion_eq h e.field hx hv hh,add_sub_cancel_left]
    exact evolve_bound e.bound (by positivity) e.size (e.separation_bound hs h hx hv) hh
  have hk : 0 ≤ T^2*A*(2*‖b‖) := by positivity
  rw [motion_eq h e.field hx hv ht,add_sub_cancel_left,← evolve_constant]
  exact (evolve_distance e.bound hk e.field e.size (path_continuous h)
    continuousOn_const hd ht).trans_eq (by ring)

theorem Small.displacement_error (e : Small E T A) (hs : T ^ 2 * A ≤ 1 / 2)
    (h : Trajectory vacuum E T x v) (hx : x 0 = b) (hv : v 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |‖x t - b‖ - ‖shear E t‖*‖b‖| ≤ 2*(T^2*A)^2 * ‖b‖ := by
  rw [← pull_norm]
  exact (abs_norm_sub_norm_le _ _).trans (e.first_error hs h hx hv ht)

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
