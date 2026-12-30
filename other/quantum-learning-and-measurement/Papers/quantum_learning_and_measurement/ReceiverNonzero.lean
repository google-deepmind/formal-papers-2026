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

public import Papers.quantum_learning_and_measurement.ReceiverWalls

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separation of every sampled vector from the two fit windows
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `Separated` is given by `0 < p.a.length w ∧ 0 < p.b.length w ∧ 0 < p.c.length w`. -/
def Separated (w : Fit) (p : Panel) :=
  0 < p.a.length w ∧ 0 < p.b.length w ∧ 0 < p.c.length w

/-- `Panel.far` is given by `decide (2*(r:ℤ)^2 < p.a.sq c) && decide (2*(r:ℤ)^2 < p.b.sq c) &&
decide (2*(r:ℤ)^2 < p.c.sq c)`. -/
def Panel.far (c : Point) (r : ℕ) (p : Panel) : Bool :=
  decide (2*(r:ℤ)^2 < p.a.sq c) && decide (2*(r:ℤ)^2 < p.b.sq c) &&
    decide (2*(r:ℤ)^2 < p.c.sq c)

theorem positive_length {w : Fit} {c : Point} {r : ℕ} {p : Point}
    (h : Window c.center r w) (hp : 2 * (r : ℤ) ^ 2 < p.sq c) : 0 < p.length w := by
  apply Real.sqrt_pos.mpr
  by_contra! hz
  have hx : p.dx w = 0 := by nlinarith only [hz,sq_nonneg (p.dy w)]
  have hy : p.dy w = 0 := by nlinarith only [hz,sq_nonneg (p.dx w)]
  obtain ⟨hu,hv⟩ := h
  rw [← sub_eq_zero.mp hx] at hu
  rw [← sub_eq_zero.mp hy] at hv
  have ha := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at ha hb
  unfold Point.sq at hp
  have hlt : 2*(r:ℝ)^2 < ((p.x:ℝ)-c.x)^2 + ((p.y:ℝ)-c.y)^2 := by exact_mod_cast hp
  exact hlt.not_ge (by rw [two_mul]; exact add_le_add ha hb)

theorem separated_of_check {w : Fit} {c : Point} {r : ℕ}
    (h : Window c.center r w) (ht : template.all (Panel.far c r) = true) :
    ∀ p ∈ template, Separated w p := by
  intro p hp
  have hk := List.all_eq_true.mp ht p hp
  simp only [Panel.far,Bool.and_eq_true,decide_eq_true_eq] at hk
  exact ⟨positive_length h hk.1.1,positive_length h hk.1.2,positive_length h hk.2⟩


theorem stored_separation {w : Fit} (h : Window storeFit.center storedRadius w) :
    ∀ p ∈ template, Separated w p := separated_of_check h (by decide +kernel)

theorem guard_separation {w : Fit} (h : Window protectedFit.center protectedRadius w) :
    ∀ p ∈ template, Separated w p := separated_of_check h (by decide +kernel)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
