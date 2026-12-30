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

public import Papers.quantum_learning_and_measurement.WordContourAlign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A joint bound for the phase error and loss of overlap
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour


/-- Charge a column once for the change in its phase and its loss of overlap. -/
def covers (l β T κ : ℝ) : Prop :=
  ∀ x : ℝ, x^2 ≤ 1 →
    T*((overlap l x)⁻¹-1)^2 * (1-x^2) + β*(1-overlap l x) ≤ κ*x^2

/-- `poly` is given by `κ*(1+u)*u^2 - β*l^2*u^2 - T*(1-u)*(u^2-v^2)`. -/
def poly (l v β T κ u : ℝ) :=
  κ*(1+u)*u^2 - β*l^2*u^2 - T*(1-u)*(u^2-v^2)

/-- `tangent` is given by `3*(κ+T)*a^2 + 2*(κ-β*l^2-T)*a - T*v^2`. -/
def tangent (l v β T κ a : ℝ) :=
  3*(κ+T)*a^2 + 2*(κ-β*l^2-T)*a - T*v^2

lemma bounds {l x : ℝ} (hl : 0 < l) (hl' : l < 1) (hx : x ^ 2 ≤ 1) :
    0 < Real.sqrt (1-l^2) ∧ Real.sqrt (1-l^2) ≤ overlap l x ∧
    overlap l x ≤ 1 ∧ (overlap l x)^2 = 1-l^2*x^2 := by
  have h : 0 < 1-l^2 := by nlinarith
  have h' : 1-l^2 ≤ 1-l^2*x^2 := by
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg l)]
  exact ⟨Real.sqrt_pos.mpr h, Real.sqrt_le_sqrt h',
    Real.sqrt_le_one.mpr (sub_le_self _ (by positivity)), Real.sq_sqrt (h.le.trans h')⟩

lemma from_poly {l v β T κ : ℝ} (hl : 0 < l) (hl' : l < 1)
    (hv : 0 ≤ v) (he : v ^ 2 = 1 - l ^ 2) (h : ∀ u, v ≤ u → u ≤ 1 → 0 ≤ poly l v β T κ u) :
    covers l β T κ := by
  intro x hx
  obtain ⟨hv',hu,hu',hs⟩ := bounds hl hl' hx
  have hpos := hv'.trans_le hu
  rw [← he, Real.sqrt_sq hv] at hu
  let u := overlap l x
  have hg : 0 ≤ (1-u) * poly l v β T κ u := mul_nonneg (sub_nonneg.mpr hu') (h _ hu hu')
  have hn : 0 < u := hpos
  apply le_of_mul_le_mul_left _ (show 0 < l^2*u^2 by positivity)
  rw [show l^2*u^2*(T*((overlap l x)⁻¹-1)^2*(1-x^2)+β*(1-overlap l x)) =
    l^2*(T*(1-u)^2*(1-x^2)+β*u^2*(1-u)) by
      change l^2*u^2*(T*(u⁻¹-1)^2*(1-x^2)+β*(1-u)) = _
      field_simp]
  unfold poly at hg
  change u^2 = 1-l^2*x^2 at hs
  linarith only [hg,congrArg (fun z => κ*u^2*z) hs,congrArg (fun z => T*(1-u)^2*z) hs,
    congrArg (fun z => T*(1-u)^2*z) he]

theorem certify (l v β T κ a : ℝ) (hl : 0 < l) (hl' : l < 1)
    (hv : 0 ≤ v) (he : v ^ 2 = 1 - l ^ 2) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hk : 0 ≤ κ + T) (hr : 0 ≤ (κ + T) * (v + 2 * a) + (κ - β * l ^ 2 - T))
    (ht : |tangent l v β T κ a| ≤ poly l v β T κ a) : covers l β T κ := by
  apply from_poly hl hl' hv he
  intro u hu hu'
  have hi : |u-a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := mul_le_of_le_one_right (abs_nonneg (tangent l v β T κ a)) hi
  rw [← abs_mul] at hp
  have hs := (abs_le.mp (hp.trans ht)).1
  have hq : 0 ≤ (κ+T)*(u+2*a)+(κ-β*l^2-T) :=
    hr.trans (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hk) _)
  unfold tangent poly at hs
  unfold poly
  linarith only [hs,mul_nonneg (sq_nonneg (u-a)) hq]

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
