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

public import Papers.quantum_learning_and_measurement.ResetBridgeKernelBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A quadratic lower certificate for accumulated separation

A common branch of mass p and incoming overlap p minus a times s squared
can acquire the increment x times the square root of p. The coefficient
can approach one half in the weak, untruncated regime.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram

/-- `common` has type `Gram` in A quadratic lower certificate for accumulated separation. -/
def common {p c : ℝ} (hc : 0 ≤ c) (hr : c ≤ p) : Gram :=
  ⟨p,p,c,hc.trans hr,hc.trans hr,hc,by rw [← sq];exact pow_le_pow_left₀ hc hr _⟩

variable {p s a r x : ℝ} {γ : Angle}

theorem gain (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hc : 0 ≤ p - a * s ^ 2)
    (h₁ : 2 * a * p ≤ r ^ 2 * (p - a * s ^ 2)) (h₂ : r * x ≤ γ.s)
    (h₃ : 0 ≤ p - a * (s + x * Real.sqrt p) ^ 2) :
    (common hc (sub_le_self p (mul_nonneg ha (sq_nonneg s)))).cut γ ≤
      p - a*(s+x*Real.sqrt p)^2 := by
  let c := p - a*s^2
  have hc' : c ≤ p := sub_le_self _ (mul_nonneg ha (sq_nonneg _))
  have hg : (γ.s)^2 ≤ 2*(1-γ.k) := by nlinarith [γ.unit,sq_nonneg (1-γ.k)]
  have hx' : (r*x)^2 ≤ (γ.s)^2 := pow_le_pow_left₀ (mul_nonneg hr hx) h₂ 2
  have hcos : a*x^2*p ≤ c*(1-γ.k) := by
    change 2*a*p ≤ r^2*c at h₁
    have h := mul_le_mul_of_nonneg_right h₁ (sq_nonneg x)
    have h' := mul_le_mul_of_nonneg_left (hx'.trans hg) (show 0 ≤ c from hc)
    linarith only [h,h']
  have hsqrt : 2*a*s*Real.sqrt p ≤ r*Real.sqrt (p*p-c^2) := by
    have hh : 4*a^2*s^2*p ≤ r^2 * (p*p-c^2) := by
      change 2*a*p ≤ r^2*c at h₁
      have h := mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ 2*a*s^2 by positivity)
      have h' := mul_le_mul_of_nonneg_left hc'
        (show 0 ≤ r^2*a*s^2 by positivity)
      have he : r^2 * (p*p-c^2) = r^2*a*s^2*(p+c) := by unfold c;ring
      linarith only [h,h',he]
    have hc2 : 0 ≤ p*p-c^2 := by
      rw [← sq]
      exact sub_nonneg.mpr (pow_le_pow_left₀ hc hc' _)
    have ht : (2*a*s*Real.sqrt p)^2 ≤ (r*Real.sqrt (p*p-c^2))^2 := by
      rw [mul_pow,mul_pow r,Real.sq_sqrt hp,Real.sq_sqrt hc2]
      linarith only [hh]
    exact le_of_sq_le_sq ht (mul_nonneg hr (Real.sqrt_nonneg _))
  have hsin : 2*a*s*x*Real.sqrt p ≤ Real.sqrt (p*p-c^2)*γ.s := by
    have h := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg (p*p-c^2))
    linarith only [h,mul_le_mul_of_nonneg_right hsqrt hx]
  have he : p-a*(s+x*Real.sqrt p)^2 = c - 2*a*s*x*Real.sqrt p - a*x^2*p := by
    unfold c
    rw [add_sq,mul_pow,Real.sq_sqrt hp]
    ring
  apply max_le h₃
  change c*γ.k - Real.sqrt (p*p-c^2)*γ.s ≤ _
  linarith only [he,hsin,hcos]

lemma weak_sine (hx : 0 ≤ x) (hu : x ≤ 1 / 2) (hb : x ≤ γ.θ) : (9/10)*x ≤ γ.s := by
  have h : x^2 ≤ 1/4 := by nlinarith
  refine le_trans ?_ (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ x) γ.le hb)
  linarith only [Real.sin_ge_sub_cube hx,mul_le_mul_of_nonneg_left h hx,hx]

lemma cost_nonneg (hp : 0 ≤ p) (hs : 0 ≤ s) (hu : s ≤ Real.sqrt p) :
    0 ≤ p - (1/4)*s^2 := by
  have h := (pow_le_pow_left₀ hs hu 2).trans_eq (Real.sq_sqrt hp)
  linarith

theorem weak_gain (hp : 0 ≤ p) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hu : x ≤ 1 / 2) (hb : x ≤ γ.θ) (ht : s + x * Real.sqrt p ≤ Real.sqrt p)
    (hc : 0 ≤ p - (1 / 4) * s ^ 2) (he : p - (1 / 4) * s ^ 2 ≤ p) :
    (common hc he).cut γ ≤ p-(1/4)*(s+x*Real.sqrt p)^2 := by
  have ha : s^2 ≤ p := (pow_le_pow_left₀ hs
    ((le_add_of_nonneg_right (mul_nonneg hx (Real.sqrt_nonneg _))).trans ht) 2).trans_eq
      (Real.sq_sqrt hp)
  exact gain (a := 1/4) (r := 9/10) (by norm_num) hp (by norm_num) hx hc
    (by linarith) (weak_sine hx hu hb)
    (cost_nonneg hp (add_nonneg hs (mul_nonneg hx (Real.sqrt_nonneg _))) ht)

end Gram
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
