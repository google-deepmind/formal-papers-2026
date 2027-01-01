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

public import Papers.quantum_learning_and_measurement.PaperAuditNineCubic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Secant bounds for phase dilution
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour


/-- If the affine function is above the reciprocal cube at both
endpoints, it is above it throughout the interval. -/
theorem secant {x y z u v k : ℝ} (hx : 0 < x) (hz : 0 < z) (hxy : x ≤ y) (hyz : y ≤ z)
    (hk : 0 ≤ k) (h₁ : k ≤ (u + v * x) * x ^ 3) (h₂ : k ≤ (u + v * z) * z ^ 3) :
    k ≤ (u+v*y)*y^3 := by
  have hy := hx.trans_le hxy
  have step (w : ℝ) (hw : 0 < w) (h : k ≤ (u+v*w)*w^3) :
      k*(4*y-3*w) ≤ (u+v*w)*y^4 := by
    have ha : 0 ≤ u+v*w := nonneg_of_mul_nonneg_left (hk.trans h) (by positivity)
    have ht : w^3*(4*y-3*w) ≤ y^4 := by
      linarith only [show 0 ≤ (y-w)^2*(y^2+2*y*w+3*w^2) by positivity]
    by_cases hc : 0 ≤ 4*y-3*w
    · exact (mul_le_mul_of_nonneg_right h hc).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht ha)
    · exact (mul_nonpos_of_nonneg_of_nonpos hk (le_of_not_ge hc)).trans (by positivity)
  rcases (hxy.trans hyz).eq_or_lt with he|he
  · rwa [← le_antisymm hxy (hyz.trans_eq he.symm)]
  apply le_of_mul_le_mul_right _ (show 0 < y*(z-x) by exact mul_pos hy (sub_pos.mpr he))
  linarith only [mul_le_mul_of_nonneg_right (step x hx h₁) (sub_nonneg.mpr hyz),
    mul_le_mul_of_nonneg_right (step z hz h₂) (sub_nonneg.mpr hxy)]

/-- `lineCap` is given by `∀ y : ℝ, a ≤ y → y ≤ b → (9/8)/l*phi y ≤ α+β*y`. -/
def lineCap (l α β a b : ℝ) : Prop :=
  ∀ y : ℝ, a ≤ y → y ≤ b → (9/8)/l*phi y ≤ α+β*y

theorem slice (l α β a b : ℝ) (hl : 0 < l) (hb : b ≤ 1 / 2) (ha : a ≤ b)
    (h₁ : (9 / 8) / l ≤ (α + β * a) * (1 - a / 3) ^ 3)
    (h₂ : (9 / 8) / l ≤ (α + β * b) * (1 - b / 3) ^ 3) : lineCap l α β a b := by
  intro y h h'
  rw [phi,max_eq_left (by linarith : 2*y ≤ 1),min_eq_right (h'.trans hb), ← mul_div_assoc,mul_one,
    div_le_iff₀ (pow_pos (by linarith : 0 < 1-y/3) _)]
  have e (t : ℝ) : α+β*t = (α+3*β)+(-3*β)*(1-t/3) := by ring
  rw [e] at h₁ h₂ ⊢
  exact secant (by linarith) (by linarith) (by linarith) (by linarith) (by positivity) h₂ h₁

theorem tail (y : ℝ) (hy : 1 / 2 ≤ y) : (9/8)/(8/17)*phi y ≤ 8.262*y := by
  rw [phi, max_eq_right (by linarith : 1 ≤ 2*y), min_eq_left hy]
  exact le_of_eq (by ring)

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
