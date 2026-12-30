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

public import Papers.quantum_learning_and_measurement.DustOrientation
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# What an angular measurement adds to an impact survey

The two smooth laws in the capture calculation have the same distribution
on every circle, even when the radius is supplied. At a single specified
point the two values differ. Here the measured quantity is the conditional
mean benefit of contact, not the outcome of an individual collision.
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open MeasureTheory Set
open scoped ComplexConjugate

/-- The mean benefit at radius R and direction u. -/
def angularReport (r ε R : ℝ) (w : ℂ) (u : Circle) : ℝ :=
  law r ε w ((u : ℂ) * R)

/-- Equip the directions with their Borel sets. -/
local instance circleMeasurableSpace : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

theorem equal_on_radius (μ : Measure Circle) [μ.IsMulLeftInvariant]
    (r ε R : ℝ) (w : ℂ) :
    μ.map (angularReport r ε R (Complex.I * w)) =
      μ.map (angularReport r ε R w) := by
  have h : Measurable (angularReport r ε R (Complex.I * w)) := by
    apply Continuous.measurable
    exact (law_smooth r ε _).continuous.comp
      (show Continuous (fun u : Circle => (u : ℂ) * R) by fun_prop)
  have ht : angularReport r ε R (Complex.I * w) ∘ (quarter * ·) =
      angularReport r ε R w := by
    funext u
    change law r ε (Complex.I*w) (Complex.I * (u : ℂ) * R) = _
    rw [mul_assoc, turn_law]
    rfl
  conv_lhs =>
    rw [← map_mul_left_eq_self μ quarter, Measure.map_map h (measurable_const_mul _), ht]

/-- One specified impact parameter has a different mean for the two orientations. -/
theorem east_sample {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    (r : ℂ) ∈ impact r ∧
    law r ε Complex.I (r : ℂ) = 1 - ε/4 ∧ law r ε 1 (r : ℂ) = 1 := by
  refine ⟨impact_member.mpr ?_, ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    linarith
  · simp [law, wedge, Complex.mul_im]
    field_simp
  · simp [law, wedge]

/-- A threshold on one conditional mean recovers the sign for either
orientation, as long as its error is strictly less than half the gap. -/
theorem sign_from_east {r b : ℝ} (hr : 0 < r) {d : ℂ → ℝ}
    (hd : d = law r variation Complex.I ∨ d = law r variation 1)
    (hb : |b - d (r : ℂ)| < variation / 8) :
    (change r (fun _ => 0) d < 0 ↔ b < 1 - variation/8) ∧
    (0 < change r (fun _ => 0) d ↔ 1 - variation/8 < b) := by
  have hc := const_integral r 0
  obtain ⟨_,he,hn⟩ := east_sample hr variation
  rcases hd with rfl | rfl
  · rw [he] at hb
    have hl : change r (fun _ => 0) (law r variation Complex.I) < 0 :=
      (negative_change hr hc).2.trans (by norm_num)
    have hx : b < 1 - variation/8 := by linarith only [(abs_lt.mp hb).2]
    exact ⟨iff_of_true hl hx, iff_of_false (not_lt.mpr hl.le) (not_lt.mpr hx.le)⟩
  · rw [hn] at hb
    have hl : 0 < change r (fun _ => 0) (law r variation 1) :=
      lt_trans (show (0:ℝ) < 72618306450/10^79 by norm_num) (positive_change hr hc).1
    have hx : 1 - variation/8 < b := by linarith only [(abs_lt.mp hb).1]
    exact ⟨iff_of_false (not_lt.mpr hl.le) (not_lt.mpr hx.le), iff_of_true hl hx⟩

end QuantumLearning.Receiver.Grain.Population
end

end Papers.quantum_learning_and_measurement
