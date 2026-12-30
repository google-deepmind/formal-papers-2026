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

public import Papers.quantum_learning_and_measurement.EchoObstructDisk
public import Papers.quantum_learning_and_measurement.EchoObstructComm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separation of the even part of the target from the one-slot disk
-/

noncomputable section
namespace Phase.UnitaryMemory

/-- `echoRatio` is given by `((m / 4 : ℕ) : ℝ) / (m : ℝ)`. -/
def echoRatio (m : ℕ) : ℝ := ((m / 4 : ℕ) : ℝ) / (m : ℝ)

theorem echoRatio_bounds {m : ℕ} (hm : 4 ≤ m) :
    1/7 ≤ echoRatio m ∧ echoRatio m ≤ 1/4 := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold echoRatio
  constructor
  · rw [le_div_iff₀ hp]
    have h : (m : ℝ) ≤ 7 * ((m/4 : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ 7 * (m/4) by omega)
    linarith
  · rw [div_le_iff₀ hp]
    have h : 4 * ((m/4 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 4 * (m/4) ≤ m by omega)
    linarith

theorem echoRatio_mul {m : ℕ} (hm : 4 ≤ m) (t : ℝ) :
    echoRatio m * ((m : ℝ)*t) = ((m / 4 : ℕ) : ℝ)*t := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold echoRatio
  field_simp

theorem echoSin_sq_upper (x : ℝ) : Real.sin x ^ 2 ≤ x^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x)) 2

theorem echoSin_sq_lower {u : ℝ} (hu : u ^ 2 ≤ 1 / 64) :
    19/20*u^2 ≤ Real.sin u ^ 2 := by
  have hh : Real.sin |u| ≤ |Real.sin u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    rw [abs_of_nonpos h, Real.sin_neg]
    exact neg_le_abs _
  have hl : 99/100*|u| ≤ |Real.sin u| := by
    refine le_trans ?_ ((Real.sin_ge_sub_cube (abs_nonneg _)).trans hh)
    have ha : |u|^2 ≤ 1/64 := by rw [sq_abs]; exact hu
    nlinarith only [abs_nonneg u, mul_le_mul_of_nonneg_left ha (abs_nonneg u)]
  have h := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow, sq_abs, sq_abs] at h
  nlinarith only [h, sq_nonneg u]

theorem echoTarget_bounds (state : Bool) (u : ℝ) :
    let y := Real.sin u ^ 2
    1 - 8*y^2 ≤ (echoTarget state u).re ∧
    4*y*(1-y)*(1 - 4*y^2) ≤ -(echoTarget state u).im := by
  dsimp only
  rw [echoTarget_re, echoTarget_im]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  have hy : Real.sin u ^ 2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]
  have hn : 0 ≤ 1 - Real.sin u ^ 2 := sub_nonneg.mpr hy
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases state <;> simp
  nlinarith [sq_nonneg (Real.sin u ^ 2)]

private lemma echo_im_lower {y : ℝ} (hy : 0 ≤ y) (hh : y ≤ 1 / 64) :
    15/4*y ≤ 4*y*(1-y)*(1 - 4*y^2) := by
  have ha : 63/64 ≤ 1-y := by linarith
  have hb : 1023/1024 ≤ 1 - 4*y^2 := by nlinarith
  have h := mul_le_mul ha hb (by norm_num) (by linarith)
  nlinarith only [hy, mul_le_mul_of_nonneg_left h hy]

theorem echoSlope_separation (state : Bool) {r x : ℝ}
    (hr : r ^ 2 ≤ 1 / 16) (hx : x ^ 2 ≤ 1 / 4) :
    1 + 12*r^4*x^2 ≤ echoSlope r (echoTarget state (r*x)) := by
  have hu : (r*x)^2 ≤ 1/64 := by
    rw [mul_pow]
    exact (mul_le_mul hr hx (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  let y := Real.sin (r*x) ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  have hyu : y ≤ (r*x)^2 := echoSin_sq_upper _
  have him := echo_im_lower hy (hyu.trans hu)
  obtain ⟨ha,hb⟩ := echoTarget_bounds state (r*x)
  have hm : 15/4*y ≤ -(echoTarget state (r*x)).im := him.trans hb
  have hlow : 19/20*(r*x)^2 ≤ y := echoSin_sq_lower hu
  have hy2 : 8*y^2 ≤ 2*r^4*x^2 := by
    have hp := pow_le_pow_left₀ hy hyu 2
    nlinarith only [hp, mul_le_mul_of_nonneg_left hx (show 0 ≤ r^4*x^2 by positivity)]
  unfold echoSlope
  change 1 - 8*y^2 ≤ _ at ha
  nlinarith only [ha, hy2, mul_le_mul_of_nonneg_left hm (sq_nonneg r),
    mul_le_mul_of_nonneg_left hlow (sq_nonneg r), show 0 ≤ r^4*x^2 by positivity]

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
