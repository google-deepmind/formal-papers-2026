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

public import Papers.quantum_learning_and_measurement.ResetBridgePlanes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rational circle coordinates and a bound on chord excess
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P Q : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


/-- `X` is given by `(1-t^2)/(1+t^2)`. -/
def X (t : ℝ) := (1-t^2)/(1+t^2)
/-- `D` is given by `2*t/(1+t^2)`. -/
def D (t : ℝ) := 2*t/(1+t^2)
/-- `slack` is given by `(b-a)^2/(2*X b)`. -/
def slack (a b : ℝ) := (b-a)^2/(2*X b)

variable {a b r s : ℝ}

lemma circle (a : ℝ) : (D a)^2+(X a)^2=1 := by
  unfold D X
  field_simp
  ring

lemma X_pos (ha : 0 ≤ a) (hb : a < 1) : 0 < X a :=
  div_pos (by nlinarith) (by positivity)

lemma D_nonneg (ha : 0 ≤ a) : 0 ≤ D a := by unfold D;positivity

lemma X_order (ha : 0 ≤ a) (hb : a ≤ b) : X b ≤ X a := by
  unfold X
  field_simp
  linarith only [pow_le_pow_left₀ ha hb 2]

lemma D_order (ha : 0 ≤ a) (hb : a < b) (hc : b ≤ 1) : D a < D b := by
  have h : a*b < 1 := (mul_le_of_le_one_right ha hc).trans_lt (hb.trans_le hc)
  unfold D
  field_simp
  linarith only [mul_pos (sub_pos.mpr hb) (sub_pos.mpr h)]

lemma chord_length (a b : ℝ) :
    (X a-X b)^2 + (D a-D b)^2 ≤ 4*(b-a)^2 := by
  have h : (X a-X b)^2 + (D a-D b)^2 = 4*(b-a)^2/((1+a^2)*(1+b^2)) := by
    unfold X D
    field_simp
    ring
  rw [h]
  exact div_le_self (by positivity)
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_right (sq_nonneg _)))

lemma arc_order (hx : 0 ≤ x) (hd : 0 ≤ d) (he : d ^ 2 + x ^ 2 = 1)
    (h : d ≤ D b) : X b ≤ x := by
  exact le_of_sq_le_sq (by linarith only [circle b,he,pow_le_pow_left₀ hd h 2]) hx

lemma chord_bound (ha : 0 ≤ a) (hb : a ≤ b) (hc : b < 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : r + s = 1)
    (hx : 0 ≤ x) (hd : 0 ≤ d) (he : d ^ 2 + x ^ 2 = 1)
    (hl : d ≤ D b) (hm : d = r * D a + s * D b) :
    x - (r*X a+s*X b) ≤ slack a b := by
  let z := r*X a+s*X b
  have hp := X_pos (ha.trans hb) hc
  have hh : X b ≤ x := arc_order hx hd he hl
  have hz : X b ≤ z := by
    unfold z
    linarith only [congrArg (· * X b) ht,mul_le_mul_of_nonneg_left (X_order ha hb) hr]
  have h₁ : x^2 - z^2 = r*s*((X a-X b)^2+(D a-D b)^2) := by
    rw [hm] at he
    unfold z
    linarith only [he,congrArg (fun u => r^2*u) (circle a),congrArg (fun u => s^2*u)
      (circle b),congrArg (fun u => r*s*u) (circle a),
      congrArg (fun u => r*s*u) (circle b),congrArg (fun u => u^2) ht]
  have h₂ : r*s ≤ 1/4 := by nlinarith only [sq_nonneg (r-s),congrArg (fun u => u^2) ht]
  have h₃ : x^2 - z^2 ≤ (b-a)^2 := by
    rw [h₁]
    linarith only [mul_le_mul_of_nonneg_left (chord_length a b) (mul_nonneg hr hs),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (b-a))]
  change x-z ≤ _
  rw [slack,le_div_iff₀ (by positivity)]
  rcases le_total x z with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)).trans (sq_nonneg _)
  · linarith only [h₃,mul_le_mul_of_nonneg_left
      (show 2*X b ≤ x+z by linarith only [hh,hz]) (sub_nonneg.mpr h)]

end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
