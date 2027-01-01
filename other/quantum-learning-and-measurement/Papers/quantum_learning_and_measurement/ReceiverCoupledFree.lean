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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledTest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Allow the single readout to optimize every orientation on the changed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

/-- `speed` is given by `magnitude w p.old.a p.a + 4*magnitude w p.old.b p.b + magnitude w p.old.c
p.c`. -/
def speed (w : Fit) (p : Sample) :=
  magnitude w p.old.a p.a + 4*magnitude w p.old.b p.b + magnitude w p.old.c p.c

/-- `free` is given by `(ps.map (speed w)).sum`. -/
def free (w : Fit) (ps : List Sample) := (ps.map (speed w)).sum

theorem free_nonneg (w : Fit) (ps : List Sample) : 0 ≤ free w ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact add_nonneg (show 0 ≤ speed w p by unfold speed magnitude; positivity) ih

theorem rate_ceiling (w q : Fit) (p : Sample) (z : Orientation) :
    |rate q z p (shifted w q)| ≤ speed w p := by
  obtain ⟨a,b⟩ := abs_le.mp (projection_bound z.a w q p.old.a p.a)
  obtain ⟨e,f⟩ := abs_le.mp (projection_bound z.b w q p.old.b p.b)
  obtain ⟨g,h⟩ := abs_le.mp (projection_bound z.c w q p.old.c p.c)
  rw [abs_le,rate,speed]
  constructor <;> linarith only [a,b,e,f,g,h]

theorem free_ceiling (w : Fit) {y : Direction → ℝ} (h : Program law q ps y) :
    |y (shifted w q)| ≤ free w ps := by
  induction h with
  | nil => simp [free]
  | @cons p ps y z _ _ ih =>
    exact (abs_add_le _ _).trans (add_le_add (rate_ceiling w q p z) ih)

theorem free_best (w q : Fit) (hp : permitted ε ps) :
    best (Survey arbitrary q [ps]) singleTiming.fit ≤ (transmission ps * free w ps)^2 := by
  apply Ceiling.best_le _ (sq_nonneg _)
  let B := fun ps => transmission ps * free w ps
  have he : charge B [ps] = (transmission ps * free w ps)^2 := by simp [B,charge]
  rw [← he]
  apply Survey.ceiling (shifted w q) rfl
  intro us hu y hy
  rw [List.mem_singleton] at hu
  subst us
  rw [abs_mul,abs_of_pos (transmission_pos hp)]
  exact mul_le_mul_of_nonneg_left (free_ceiling w hy) (transmission_pos hp).le

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
