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

public import Papers.quantum_learning_and_measurement.DustVariation
public import Papers.quantum_learning_and_measurement.DustKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Phase-uniform bounds on the full weighted shear
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
namespace Orbit
variable (o : Orbit)

theorem slow_shear {t : ℝ} (ht : 0 ≤ t) :
    t^2*(|o.strength| * |o.aspect| - o.limit*|o.omega| * t/3) ≤
      ‖shear o.incident t‖ ∧
      ‖shear o.incident t‖ ≤ t^2/2 * o.limit := by
  refine ⟨?_,shear_ceiling ht (fun s _ => o.uniform s)⟩
  have hd := shear_drift (L := 2*o.limit*|o.omega|) ht o.continuous (fun s hs => by
    simpa only [sub_zero,abs_of_nonneg hs.1] using o.uniform_rate s 0)
  have hn := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hd)).1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ t^2/2)] at hn
  have hm := o.minimum_amplitude 0
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hm
  linarith only [hn,mul_le_mul_of_nonneg_left hm (sq_nonneg t)]

theorem regular {t : ℝ} (ht : 0 ≤ t) (hm : t ^ 2 * o.limit ≤ 1 / 2) :
    Small o.incident t o.limit :=
  ⟨ht,o.limit_nonneg,o.continuous,fun s _ => o.uniform s,by linarith⟩

variable {x v : ℝ → ℂ} {t T : ℝ} {b : ℂ}

theorem motion_bounds (h : Trajectory vacuum o.incident T x v)
    (hx : x 0 = b) (hv : v 0 = 0) (ht : t ∈ Icc 0 T) (hm : t ^ 2 * o.limit ≤ 1 / 2) :
    (t^2*(|o.strength| * |o.aspect| - o.limit*|o.omega| * t/3) -
      2*(t^2*o.limit)^2) * ‖b‖ ≤ ‖x t - b‖ ∧
    ‖x t - b‖ ≤ (t^2/2 * o.limit + 2*(t^2*o.limit)^2)*‖b‖ := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hh : Trajectory vacuum o.incident t x v :=
    ⟨fun s hs => h.position s (sub hs),fun s hs => h.acceleration s (sub hs)⟩
  obtain ⟨lo,hi⟩ := abs_le.mp ((o.regular ht.1 hm).displacement_error hm hh hx hv
    (right_mem_Icc.mpr ht.1))
  obtain ⟨l,u⟩ := o.slow_shear ht.1
  constructor
  · linarith only [lo,mul_le_mul_of_nonneg_right l (norm_nonneg b)]
  · linarith only [hi,mul_le_mul_of_nonneg_right u (norm_nonneg b)]

end Orbit

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
