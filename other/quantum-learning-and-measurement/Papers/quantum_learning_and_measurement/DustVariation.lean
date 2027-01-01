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

public import Papers.quantum_learning_and_measurement.DustPolarizations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A Lipschitz bound independent of phase and propagation delay
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
namespace Orbit
variable (o : Orbit)

theorem upper_polar (c t : ℝ) : ‖harmonic c t‖ ≤ 1+c^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [polar_norm]
  have h := sq_nonneg ((1-c^2)*Real.sin (2*t))
  linear_combination (1-c^2)^2 * Real.sin_sq_add_cos_sq (2*t) + h

theorem chord (s t : ℝ) :
    (Real.cos (2*s) - Real.cos (2*t))^2 + (Real.sin (2*s) - Real.sin (2*t))^2 =
      4*Real.sin (s-t)^2 := by
  rw [Real.sin_sq_eq_half_sub (s-t),mul_sub 2 s t,Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq (2*s) + Real.sin_sq_add_cos_sq (2*t)

theorem variation (c s t : ℝ) :
    ‖harmonic c s - harmonic c t‖ ≤ 2*(1+c^2)*|s-t| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := s-t))
    (show 0 ≤ 2*(1+c^2) by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply, Complex.sub_re,Complex.sub_im,
    harmonic,harmonic,mul_pow,sq_abs]
  dsimp
  have h := sq_nonneg ((1-c^2)*(Real.sin (2*s)-Real.sin (2*t)))
  linear_combination (1+c^2)^2 * chord s t + h

/-- `limit` is given by `|o.strength| * (1+o.aspect^2)`. -/
def limit : ℝ := |o.strength| * (1+o.aspect^2)

theorem limit_nonneg : 0 ≤ o.limit := by unfold limit; positivity

theorem uniform (t : ℝ) : ‖o.incident t‖ ≤ o.limit := by
  rw [retarded,norm_mul,Complex.norm_real,Real.norm_eq_abs,limit]
  exact mul_le_mul_of_nonneg_left (upper_polar _ _) (abs_nonneg _)

theorem uniform_rate (s t : ℝ) :
    ‖o.incident s - o.incident t‖ ≤ 2*o.limit*|o.omega| * |s-t| := by
  rw [retarded,retarded,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (variation _ _ _) (abs_nonneg o.strength)).trans_eq
  have h : o.angle s - o.angle t = o.omega * (s-t) := by unfold angle; ring
  rw [h,abs_mul,limit]
  ring

theorem continuous : Continuous o.incident := by
  unfold incident binary sky speed angle
  fun_prop

end Orbit

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
