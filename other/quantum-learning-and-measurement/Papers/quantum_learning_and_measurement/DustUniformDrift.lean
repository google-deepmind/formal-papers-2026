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

public import Papers.quantum_learning_and_measurement.DustUniformCounts
public import Papers.quantum_learning_and_measurement.DustPast

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The impulse has a uniform lower bound for the circular model
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

open Set MeasureTheory
open scoped ComplexConjugate



theorem impulse_drift {E : ℝ → ℂ} {L t : ℝ} (ht : 0 ≤ t) (hE : Continuous E)
    (hd : ∀ s ∈ Icc 0 t, ‖E s - E 0‖ ≤ L * s) :
    ‖impulse E t - t • E 0‖ ≤ L*t^2/2 := by
  have he : (∫ s in (0:ℝ)..t, L*s) = L*t^2/2 := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  have hu : (∫ _ in (0:ℝ)..t, E 0) = t • E 0 := by simp
  rw [impulse,← hu,← intervalIntegral.integral_sub (hE.intervalIntegrable _ _)
    intervalIntegrable_const,← he]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _
    ((by fun_prop : Continuous (fun s : ℝ => L*s)).intervalIntegrable _ _)
  filter_upwards with s hs
  exact hd s (Ioc_subset_Icc_self hs)

variable (o : Orbit)

theorem slow_impulse {t : ℝ} (ht : 0 ≤ t) :
    t*(2*|o.strength| * |o.aspect| - o.limit*|o.omega| * t) ≤ ‖impulse o.incident t‖ := by
  have hd := impulse_drift (L := 2*o.limit*|o.omega|) ht o.continuous (fun s hs => by
    simpa only [sub_zero,abs_of_nonneg hs.1] using o.uniform_rate s 0)
  have hn := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hd)).1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hn
  have hm := o.minimum_amplitude 0
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hm
  linarith only [hn,mul_le_mul_of_nonneg_left hm ht]

theorem floor_impulse (ho : o.Band) {t : ℝ} (ht : t ∈ Icc 0 finish) :
    t*(386/10^47) ≤ ‖impulse o.incident t‖ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.1) (slow_impulse o ht.1)
  linarith only [o.minor ho,o.arc_bound ho ht]

theorem floor_shear (ho : o.Band) :
    203/10^37 ≤ ‖shear o.incident finish‖ := by
  refine le_trans ?_ (o.slow_shear duration_pos.le).1
  have h := o.arc_bound ho (right_mem_Icc.mpr duration_pos.le)
  unfold finish at *
  linarith only [o.minor ho,h]

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
