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

public import Papers.quantum_learning_and_measurement.ReceiverBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Composition of first and second moments of the recorded signs
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem combine {a b u v s t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : a ^ 2 ≤ u * s) (hb : b ^ 2 ≤ v * t) :
    (a+b)^2 ≤ (u+v)*(s+t) := by
  have h : 2*a*b ≤ u*t+v*s := by
    apply le_of_sq_le_sq _ (by positivity)
    have h1 := mul_le_mul ha hb (sq_nonneg b) (mul_nonneg hu hs)
    nlinarith only [h1, sq_nonneg (u*t-v*s)]
  nlinarith only [h, ha, hb]

/-- `Certified` is given by `0 ≤ m - f 0 ^ 2 ∧ ∃ df, HasDerivAt f df 0 ∧ df^2 ≤ (m-f 0^2)*q`. -/
def Certified (q : ℝ) (f : ℝ → ℝ) (m : ℝ) : Prop :=
  0 ≤ m - f 0 ^ 2 ∧ ∃ df, HasDerivAt f df 0 ∧ df^2 ≤ (m-f 0^2)*q

theorem Certified.weaken {s t : ℝ} {f : ℝ → ℝ} {m : ℝ}
    (h : Certified s f m) (hst : s ≤ t) : Certified t f m := by
  obtain ⟨hv, d, hd, hl⟩ := h
  exact ⟨hv,d,hd,hl.trans (mul_le_mul_of_nonneg_left hst hv)⟩

/-- `mix` is given by `w*f x + (1-w)*g x`. -/
def mix (w : ℝ) (f g : ℝ → ℝ) (x : ℝ) := w*f x + (1-w)*g x

theorem mix_var {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (a b s t : ℝ) :
    w*(s-a^2) + (1-w)*(t-b^2) ≤ w*s+(1-w)*t-(w*a+(1-w)*b)^2 := by
  nlinarith only [mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw')) (sq_nonneg (a-b))]

theorem Certified.mix {q s t w : ℝ} {f g : ℝ → ℝ}
    (hf : Certified q f s) (hg : Certified q g t) (hq : 0 ≤ q)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Certified q (Receiver.mix w f g) (w*s+(1-w)*t) := by
  obtain ⟨vs,a,ha,ba⟩ := hf
  obtain ⟨vt,b,hb,bb⟩ := hg
  have hv := mix_var hw hw' (f 0) (g 0) s t
  have hw₁ : 0 ≤ 1-w := sub_nonneg.mpr hw'
  refine ⟨(add_nonneg (mul_nonneg hw vs) (mul_nonneg hw₁ vt)).trans hv, _,
    (ha.const_mul w).add (hb.const_mul (1-w)), ?_⟩
  change (w*a+(1-w)*b)^2 ≤ (w*s+(1-w)*t-(w*f 0+(1-w)*g 0)^2)*q
  nlinarith only [mul_le_mul_of_nonneg_right hv hq, mul_le_mul_of_nonneg_left ba hw,
    mul_le_mul_of_nonneg_left bb hw₁, mul_nonneg (mul_nonneg hw hw₁) (sq_nonneg (a-b))]

/-- `signMean` is given by `((1+v*Real.sin (y*x))*f x + (1-v*Real.sin (y*x))*g x)/2`. -/
def signMean (v y : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  ((1+v*Real.sin (y*x))*f x + (1-v*Real.sin (y*x))*g x)/2

theorem sign_response {v y a b : ℝ} {f g : ℝ → ℝ}
    (ha : HasDerivAt f a 0) (hb : HasDerivAt g b 0) :
    HasDerivAt (signMean v y f g) ((a+b)/2+(f 0-g 0)/2*(v*y)) 0 := by
  have H := (((hasDerivAt_id' (0:ℝ)).const_mul y).sin).const_mul v
  have H₁ := ((((H.const_add 1).mul ha).add ((H.const_sub 1).mul hb))).div_const 2
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, one_mul, add_zero, sub_zero] at H₁
  convert H₁ using 1
  · rfl
  · ring

theorem Certified.sign {q s t v y : ℝ} {f g : ℝ → ℝ}
    (hf : Certified q f s) (hg : Certified q g t) (hq : 0 ≤ q) :
    Certified (q+(v*y)^2) (signMean v y f g) ((s+t)/2) := by
  obtain ⟨vs,a,ha,ba⟩ := hf
  obtain ⟨vt,b,hb,bb⟩ := hg
  have hx : (s+t)/2-(signMean v y f g 0)^2 =
      ((s-f 0^2)+(t-g 0^2))/2 + ((f 0-g 0)/2)^2 := by
    simp only [signMean, mul_zero, Real.sin_zero]
    ring
  have hfresh : ((a+b)/2)^2 ≤ ((s-f 0^2)+(t-g 0^2))/2 * q := by
    nlinarith only [ba,bb,sq_nonneg (a-b)]
  have hx₀ : 0 ≤ ((s-f 0^2)+(t-g 0^2))/2 := by positivity
  refine ⟨by rw [hx]; exact add_nonneg hx₀ (sq_nonneg _), _, sign_response ha hb, ?_⟩
  rw [hx]
  exact combine hx₀ (sq_nonneg _) hq (sq_nonneg _) hfresh (le_of_eq (mul_pow _ _ _))

end QuantumLearning.Receiver



end

end Papers.quantum_learning_and_measurement
