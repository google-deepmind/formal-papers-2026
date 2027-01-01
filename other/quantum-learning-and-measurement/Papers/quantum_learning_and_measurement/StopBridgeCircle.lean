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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadGrid

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}


/-- `wrap` is given by `(t : Real.Angle).toReal`. -/
def wrap (t : ℝ) := (t : Real.Angle).toReal

/-- `angular` is given by `wrap t ^ 2`. -/
def angular (t : ℝ) := wrap t ^ 2

/-- `chord` is given by `2 * (1 - Real.cos t)`. -/
def chord (t : ℝ) := 2 * (1 - Real.cos t)

theorem wrap_abs (t : ℝ) : |wrap t| ≤ π := Real.Angle.abs_toReal_le_pi _

theorem wrap_short (t : ℝ) : |wrap t| ≤ |t| := by
  rcases le_or_gt π |t| with ht | ht
  · exact (wrap_abs t).trans ht
  obtain ⟨h,h'⟩ := abs_lt.mp ht
  rw [wrap,Real.Angle.toReal_coe_eq_self_iff.mpr ⟨h,h'.le⟩]

theorem wrap_minimal (he : (x : Real.Angle) = (y : Real.Angle)) : |wrap x| ≤ |y| := by
  unfold wrap
  rw [he]
  exact wrap_short _

@[simp] theorem wrap_sin (x : ℝ) : Real.sin (wrap x) = Real.sin x := by
  rw [wrap,Real.Angle.sin_toReal,Real.Angle.sin_coe]

@[simp] theorem wrap_cos (x : ℝ) : Real.cos (wrap x) = Real.cos x := by
  rw [wrap,Real.Angle.cos_toReal,Real.Angle.cos_coe]

@[simp] theorem wrap_coe (x : ℝ) : (wrap x : Real.Angle) = (x : Real.Angle) :=
  Real.Angle.coe_toReal _

theorem chord_formula (t : ℝ) : chord t = 4 * Real.sin (t/2)^2 := by
  have he := Real.cos_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num)] at he
  rw [chord,he]
  linarith only [Real.sin_sq_add_cos_sq (t/2)]

theorem chord_nonneg (t : ℝ) : 0 ≤ chord t := by rw [chord_formula]; positivity

theorem chord_small (t : ℝ) : chord t ≤ t^2 := by
  rw [chord_formula]
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t/2)) 2
  rw [sq_abs,sq_abs] at h
  linarith

theorem chord_lower (t : ℝ) : Real.sin t ^ 2 ≤ chord t := by
  rw [chord]
  linarith only [sq_nonneg (1 - Real.cos t),Real.sin_sq_add_cos_sq t]

theorem chord_angular (t : ℝ) : chord t ≤ angular t := by
  simpa only [chord,wrap_cos,angular] using chord_small (wrap t)

/-- Fields of `Loss` for the companion construction: `lower`, `upper`. -/
structure Loss (d : ℝ → ℝ) : Prop where
  /-- `Loss.lower` has type `∀ x, chord x ≤ d x`. -/
  lower : ∀ x, chord x ≤ d x
  /-- `Loss.upper` has type `∀ x, d x ≤ angular x`. -/
  upper : ∀ x, d x ≤ angular x

theorem angle_loss : Loss angular := ⟨chord_angular,fun _ => le_rfl⟩
theorem chord_loss : Loss chord := ⟨fun _ => le_rfl,chord_angular⟩

variable {d : ℝ → ℝ}

theorem Loss.nonneg (hd : Loss d) (x : ℝ) : 0 ≤ d x := (chord_nonneg x).trans (hd.lower x)

theorem Loss.bounded (hd : Loss d) (x : ℝ) : d x ≤ π^2 := by
  refine (hd.upper x).trans ?_
  simpa only [angular,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (wrap_abs x) 2

theorem Loss.correct (hd : Loss d) (x y a : ℝ) :
    d (wrap (a+x) - y) ≤ (x - wrap (y-a))^2 := by
  have hh : ((wrap (a+x) - y : ℝ) : Real.Angle) = ((x - wrap (y-a) : ℝ) : Real.Angle) := by
    simp only [Real.Angle.coe_sub,Real.Angle.coe_add,wrap_coe]
    abel
  refine (hd.upper _).trans ?_
  simpa only [angular,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (wrap_minimal hh) 2

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
