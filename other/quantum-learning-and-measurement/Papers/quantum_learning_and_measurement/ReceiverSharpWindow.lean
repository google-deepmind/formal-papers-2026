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

public import Papers.quantum_learning_and_measurement.ReceiverRefined

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rational displacement bounds at the reported precision
-/

noncomputable section
namespace QuantumLearning.Receiver

section

/-- `shift` is given by `17*r/2`. -/
def shift (r : ℝ) := 17*r/2

theorem shift_nonneg {r : ℝ} (h : 0 ≤ r) : 0 ≤ shift r := by unfold shift; positivity

variable {c w : Fit} {r : ℝ}

theorem Axis.sharp_increment (z : Axis) (p : Point) (h : Window c r w) :
    |z.rate p (probe w) - z.rate p (probe c)| ≤ 17*r/12 := by
  have he : z.rate p (probe w) - z.rate p (probe c) =
      z.x*(c.1-w.1) + z.y*(c.2-w.2) := by
    rw [Axis.rate_probe,Axis.rate_probe]
    unfold Point.dx Point.dy
    ring
  rw [he]
  apply (axis_support z _ _).trans
  have hr := h.nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  have hx := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at hx hy
  nlinarith only [hx,hy,sq_nonneg r]

theorem Point.sharp_increment (p : Point) (h : Window c r w) :
    p.length w ≤ p.length c + 17*r/12 := by
  have hx := abs_le.mp ((p.along w).sharp_increment p h)
  have hy := abs_le.mp ((p.along w).maximum p c)
  rw [p.aligned] at hx
  linarith

theorem sharp_panel_change (p : Panel) (h : Window c r w) :
    panelSpeed w p ≤ panelSpeed c p + shift r := by
  unfold panelSpeed shift
  linarith only [p.a.sharp_increment h,p.b.sharp_increment h,p.c.sharp_increment h]

theorem sharp_speed_change (ps : List Panel) (h : Window c r w) :
    blockSpeed w ps ≤ blockSpeed c ps + ps.length * shift r := by
  induction ps with
  | nil => simp [blockSpeed]
  | cons p ps ih =>
    simp only [blockSpeed,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add_one] at ih ⊢
    linarith only [ih,sharp_panel_change p h]
end

theorem sharp_block_drift {c w : Fit} {r k : ℝ} (h : Window c r w) (hk : 0 < k) (p : List Panel) :
    (visibility p.length * blockSpeed w p)^2 ≤
    inflate k ((visibility p.length * blockSpeed c p)^2) (p.length*(shift r)) := by
  obtain ⟨hv,hu⟩ := visibility_bounds p.length
  have hr := shift_nonneg h.nonneg
  refine square_shift hk (mul_nonneg hv (speed_nonneg _ _)) ?_
  apply le_trans (mul_le_mul_of_nonneg_left (sharp_speed_change p h) hv)
  rw [mul_add]
  exact add_le_add_right (mul_le_of_le_one_left (by positivity) hu) _

theorem sharp_plan_drift {c w : Fit} {r k : ℝ} (h : Window c r w) (hk : 0 < k)
    (g : List (List Panel)) :
    planValue w g ≤ inflate k (planValue c g) (g.flatten.length*(shift r)) := by
  have hr := shift_nonneg h.nonneg
  induction g with
  | nil => simp [planValue,inflate]
  | cons p g ih =>
    have hp := sharp_block_drift h hk p
    have hv := add_le_add hp ih
    have hn : 0 ≤ 2*(1+k)*(p.length:ℝ)*g.flatten.length*(shift r)^2 := by positivity
    simp only [planValue,List.map_cons,List.sum_cons,inflate,List.flatten_cons,List.length_append,
      Nat.cast_add] at hv ⊢
    linarith only [hv,hn]


theorem sharp_envelope_lt {k r U D L : ℕ} (hk : 0 < k) (hd : 0 < D)
    (h : (k + 1) * (U + k * (200 * r) ^ 2) * D ^ 2 < k * (L * lowScale) ^ 2) :
    inflate k U (200*(r:ℝ)) < precisionAt L D := by
  have he : ((k:ℝ)+1)*(U+k*(200*(r:ℝ))^2)*D^2 < (k:ℝ)*(L*(lowScale:ℝ))^2 := by
    exact_mod_cast h
  apply lt_of_lt_of_le (b := ((L:ℝ)*lowScale / D)^2)
  · rw [inflate]
    field_simp
    linarith only [he]
  · exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left scale_bounds.1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) 2


end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
