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

public import Papers.quantum_learning_and_measurement.KerrAutonomous

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Latitude speed as the norm of a point on an ellipse, including degenerate axes
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology


/-- `point` is given by `⟨a*Real.cos u,b*Real.sin u⟩`. -/
def point (a b u : ℝ) : ℂ := ⟨a*Real.cos u,b*Real.sin u⟩
/-- `pace` is given by `‖point a b u‖`. -/
def pace (a b u : ℝ) := ‖point a b u‖

theorem pace_bound (a b u : ℝ) : pace a b u ≤ |a| + |b| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [point,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one u))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one u))

theorem pace_lip (a b u v : ℝ) : |pace a b u - pace a b v| ≤ (|a| + |b|) * |u-v| := by
  apply (abs_norm_sub_norm_le _ _).trans
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [point, Complex.sub_re, Complex.sub_im,← mul_sub, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le u v) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u v) (abs_nonneg _))

theorem pace_square (a b u : ℝ) :
    pace a b u ^ 2 = a^2 * Real.cos u ^ 2 + b^2 * Real.sin u ^ 2 := by
  rw [pace,Complex.sq_norm,point,Complex.normSq_mk]
  ring

theorem phase_solution (a b u : ℝ) {T : ℝ} (ht : 0 < T) :
    ∃ f : ℝ → ℝ, f 0 = u ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt f (pace a b (f t)) t := by
  refine bounded_ode (by positivity : 0 ≤ |a| + |b|) (pace_lip a b) ?_ u ht
  intro v
  rw [abs_of_nonneg (show 0 ≤ pace a b v from norm_nonneg _)]
  exact pace_bound a b v

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
