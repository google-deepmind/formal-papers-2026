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

public import Papers.quantum_learning_and_measurement.ReceiverDirectional

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform control inside a two-dimensional fit window
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `Window` is given by `|w.1-c.1| ≤ r ∧ |w.2-c.2| ≤ r`. -/
def Window (c : Fit) (r : ℝ) (w : Fit) :=
  |w.1-c.1| ≤ r ∧ |w.2-c.2| ≤ r

/-- `Inside` is given by `|w.1-c.1| < r ∧ |w.2-c.2| < r`. -/
def Inside (c : Fit) (r : ℝ) (w : Fit) :=
  |w.1-c.1| < r ∧ |w.2-c.2| < r

theorem Inside.closed {c w : Fit} {r : ℝ} (h : Inside c r w) : Window c r w :=
  ⟨h.1.le,h.2.le⟩

theorem Window.nonneg {c w : Fit} {r : ℝ} (h : Window c r w) : 0 ≤ r :=
  (abs_nonneg _).trans h.1

theorem axis_coordinates (z : Axis) : |z.x| ≤ 1 ∧ |z.y| ≤ 1 := by
  constructor <;> apply le_of_sq_le_sq _ zero_le_one <;> rw [sq_abs] <;>
    nlinarith only [z.valid,sq_nonneg z.x,sq_nonneg z.y]

variable {c w : Fit} {r : ℝ}

theorem Axis.increment (z : Axis) (p : Point) (h : Window c r w) :
    |z.rate p (probe w) - z.rate p (probe c)| ≤ 2*r := by
  have ha : |z.x*(w.1-c.1)| ≤ r := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (axis_coordinates z).1).trans h.1
  have hb : |z.y*(w.2-c.2)| ≤ r := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (axis_coordinates z).2).trans h.2
  rw [Axis.rate_probe,Axis.rate_probe]
  unfold Point.dx Point.dy
  exact abs_le.mpr ⟨by linarith [abs_le.mp ha,abs_le.mp hb],
    by linarith [abs_le.mp ha,abs_le.mp hb]⟩

theorem Point.increment (p : Point) (h : Window c r w) :
    p.length w ≤ p.length c + 2*r := by
  have hx := abs_le.mp ((p.along w).increment p h)
  have hy := abs_le.mp ((p.along w).maximum p c)
  rw [p.aligned] at hx
  linarith

theorem panel_change (p : Panel) (h : Window c r w) :
    panelSpeed w p ≤ panelSpeed c p + 12*r := by
  unfold panelSpeed
  linarith only [p.a.increment h,p.b.increment h,p.c.increment h]

theorem speed_change (ps : List Panel) (h : Window c r w) :
    blockSpeed w ps ≤ blockSpeed c ps + ps.length * (12*r) := by
  induction ps with
  | nil => simp [blockSpeed]
  | cons p ps ih =>
    simp only [blockSpeed,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add_one] at ih ⊢
    linarith only [ih,panel_change p h]

theorem speed_nonneg (w : Fit) (ps : List Panel) : 0 ≤ blockSpeed w ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [blockSpeed,List.map_cons,List.sum_cons]
    exact add_nonneg ((abs_nonneg _).trans (panel_sup (directions w p) w p)) ih

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
