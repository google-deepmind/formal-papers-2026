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

public import Papers.quantum_learning_and_measurement.DustRanges

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Displacement throughout the exposure, for every epoch and phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
namespace Orbit
variable (o : Orbit)

variable {x v : ℝ → ℂ} {b : ℂ}

theorem phase_free (ho : o.Band) (h : Trajectory vacuum o.incident finish x v)
    (hx : x 0 = b) (hv : v 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 finish) :
    (2/10^45)*t^2*‖b‖ ≤ ‖x t-b‖ ∧ ‖x t-b‖ ≤ (152/10^46)*t^2*‖b‖ := by
  obtain ⟨hl,hu⟩ := o.motion_bounds h hx hv ht (o.duration ho ht)
  have he := o.bound_error ho ht
  have hs := o.minor ho
  have hc := o.ceiling ho
  have ha := o.arc_bound ho ht
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hl
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg t),
      mul_le_mul_of_nonneg_left ha (sq_nonneg t),he,sq_nonneg t]
  · refine hu.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg t),he,sq_nonneg t]

theorem all_times (ho : o.Band) (h : Trajectory vacuum o.incident finish x v)
    (hx : x 0 = b) (hv : v 0 = 0) (hb : b ≠ 0) :
    ∀ t ∈ Ioc 0 finish, x t ≠ b := by
  intro t ht
  have hl := (o.phase_free ho h hx hv (Ioc_subset_Icc_self ht)).1
  have hp := norm_pos_iff.mpr hb
  have ht0 := ht.1
  exact sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hl))

theorem final_size (ho : o.Band) (h : Trajectory vacuum o.incident finish x v)
    (hx : x 0 = b) (hv : v 0 = 0) (hb : ‖b‖ = diameter) :
    3/10^41 ≤ ‖x finish-b‖ ∧ ‖x finish-b‖ ≤ 228/10^42 := by
  obtain ⟨hl,hu⟩ := o.phase_free ho h hx hv (right_mem_Icc.mpr duration_pos.le)
  rw [hb] at hl hu
  have l : (2:ℝ)/10^45 * finish^2 * diameter = 3/10^41 := by norm_num [diameter,finish]
  have u : (152:ℝ)/10^46 * finish^2 * diameter = 228/10^42 := by norm_num [diameter,finish]
  exact ⟨l.symm.trans_le hl,hu.trans_eq u⟩

end Orbit

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
