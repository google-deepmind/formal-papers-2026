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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiInput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two bounds for a projection before division by the residual length
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi


variable {w : Fit} {t : Mark}

/-- `Mark.numer` is given by `t.err.x * t.x.dx w + (t.err.y:ℝ) * t.x.dy w`. -/
def Mark.numer (t : Mark) (w : Fit) :=
  t.err.x * t.x.dx w + (t.err.y:ℝ) * t.x.dy w

theorem center_dot (t : Mark) :
    t.numer storeFit.center = t.pos := by
  simp only [Mark.numer,Mark.pos,Point.dot,Point.dx,Point.dy,Point.center]
  push_cast
  ring

theorem numerator (hw : Window storeFit.center storedRadius w) :
    (t.pos : ℝ)-t.width ≤ t.numer w ∧ t.numer w ≤ t.pos+(t.width:ℝ) := by
  have hx : |(t.err.x:ℝ)*(w.1-storeFit.center.1)| ≤ |(t.err.x:ℝ)| * storedRadius := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw.1 (abs_nonneg _)
  have hy : |(t.err.y:ℝ)*(w.2-storeFit.center.2)| ≤ |(t.err.y:ℝ)| * storedRadius := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _)
  rw [← center_dot, Mark.width]
  push_cast
  unfold Mark.numer Point.dx Point.dy
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy]

theorem denominator_bounds (hw : Window storeFit.center storedRadius w)
    (ht : t.support = true) :
    0 < t.x.length w ∧
    (t.a:ℝ) ≤ t.x.length w * reference ∧ t.x.length w * reference ≤ t.b := by
  simp only [Mark.support,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨h,hp⟩,_⟩,_⟩,_⟩,_⟩ := ht
  obtain ⟨hl,hu,_⟩ := bounded_length hw h
  have ha : (pad:ℝ) < t.r := by exact_mod_cast hp
  have hb : (t.r:ℝ) - pad ≤ t.x.length w := by linarith only [hl]
  have hc : 0 < t.x.length w := (sub_pos.mpr ha).trans_le hb
  unfold Mark.a Mark.b
  push_cast
  exact ⟨hc,mul_le_mul hb scale_bounds.1 (Nat.cast_nonneg _) hc.le,
    mul_le_mul hu scale_bounds.2 reference_pos.le (by positivity)⟩

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
