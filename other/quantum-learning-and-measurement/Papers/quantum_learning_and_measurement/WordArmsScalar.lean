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

public import Papers.quantum_learning_and_measurement.WordContourSum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalized two-arm phase estimate

The mass, velocity norm, signed mean and signed phase of each column
are the only numerical inputs. No positive lower bound on a column
mass or on the joint defect is required.
-/

noncomputable section
namespace QuantumLearning.WordArms
open WordContour

variable {x l : ℝ}

theorem plus_pos (hl : 0 < l) (hl' : l < 1) (hx : x ^ 2 ≤ 1) : 0 < 1+l*x := by
  have hx' : -1 ≤ x := by nlinarith
  linarith only [hl', mul_le_mul_of_nonneg_left hx' hl.le]

theorem overlap_pos (hl : 0 < l) (hl' : l < 1) (hx : x ^ 2 ≤ 1) : 0 < overlap l x := by
  rw [overlap, Real.sqrt_pos]
  have h : l^2 < 1 := by nlinarith
  linarith only [h, mul_le_mul_of_nonneg_left hx (sq_nonneg l)]

theorem overlap_sq (hl : 0 < l) (hl' : l < 1) (hx : x ^ 2 ≤ 1) :
    (overlap l x)^2 = 1-l^2*x^2 := by
  have h := overlap_pos hl hl' hx
  exact Real.sq_sqrt (Real.sqrt_pos.mp h).le

/-- The positive ratio, written in a form regular at a vanishing signed mean. -/
def gain (l x : ℝ) := overlap l x / (1+l*x)

theorem gain_pos (hl : 0 < l) (hl' : l < 1) (hx : x ^ 2 ≤ 1) : 0 < gain l x :=
  div_pos (overlap_pos hl hl' hx) (plus_pos hl hl' hx)

theorem gain_sq (hl : 0 < l) (hl' : l < 1) (hx : x ^ 2 ≤ 1) :
    gain l x ^ 2 * (1+l*x) = 1-l*x := by
  have h := plus_pos hl hl' hx
  rw [gain, div_pow, overlap_sq hl hl' hx]
  field_simp
  ring

theorem gain_formula (hl : 0 < l) (hl' : l < 1) (hx : x ^ 2 ≤ 1) :
    gain l x = Real.sqrt ((1-l*x)/(1+l*x)) := by
  refine (Real.sqrt_eq_iff_eq_sq ?_ (gain_pos hl hl' hx).le).mpr
    ((div_eq_iff (plus_pos hl hl' hx).ne').mpr (gain_sq hl hl' hx).symm) |>.symm
  have hm := plus_pos hl hl' (x := -x) (by simpa only [neg_sq] using hx)
  rw [mul_neg, ← sub_eq_add_neg] at hm
  exact div_nonneg hm.le (plus_pos hl hl' hx).le

theorem gain_sum (hl : 0 < l) (hl' : l < 1) (hx : x ^ 2 ≤ 1) :
    gain l x + (gain l x)⁻¹ = 2 / overlap l x := by
  have hu := overlap_pos hl hl' hx
  have hp := plus_pos hl hl' hx
  rw [gain, inv_div]
  field_simp
  linarith only [overlap_sq hl hl' hx]

variable {ι : Type*} [Fintype ι] {p X u b : ι → ℝ} {r s t d K L o n : ℝ}

/-- The normalized nominal overlap is o, the normalized measured phase is L.
The factor n accounts for both tester masses. -/
theorem aligned (hl : 0 < l) (hl' : l < 1) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hs : t ≤ s) (hd : 0 ≤ d) (hn : 0 < n) (hn' : n ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hx : ∀ i, (X i) ^ 2 ≤ 1) (hx' : ∑ i, p i * (X i) ^ 2 ≤ d ^ 2)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∑ i, (u i) ^ 2 ≤ t ^ 2)
    (hb : ∀ i, |b i| ≤ u i * Real.sqrt (p i * (1 - (X i) ^ 2)))
    (hc : K = r ^ 2 * t ^ 2 + 2 * r * (∑ i, b i) - d ^ 2)
    (ho : o ≤ 1) (ho' : n * o = ∑ i, p i * overlap l (X i))
    (hL : n * L = 2 * (∑ i, l / overlap l (X i) * b i)) :
    0 ≤ 1-o ∧ 1-o ≤ loss l * d^2 ∧
      K ≤ r^2*s^2 + r/l * |L| + 2*r*s*(ratio l)^2*d - d^2 := by
  refine ⟨sub_nonneg.mpr ho, ?_, ?_⟩
  · have h := total_chord hl hl' hx hp hm hx'
    rw [← ho'] at h
    have hn0 : 0 ≤ n*o := by
      rw [ho']
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (overlap_pos hl hl' (hx i)).le
    have ho0 := nonneg_of_mul_nonneg_right hn0 hn
    linarith only [h, mul_le_of_le_one_left ho0 hn']
  · have he := phase_error hl hl' hx hp hu hb ht hd hu' hx'
    have h := slot_cost hl hr ht hs hd hn hn' hc he
    rwa [← hL, mul_div_cancel_left₀ _ hn.ne'] at h

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
