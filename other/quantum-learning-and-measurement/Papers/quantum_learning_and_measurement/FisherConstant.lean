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

public import Papers.quantum_learning_and_measurement.PhaseMatrix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A rational bound for the two metrology coefficients

The two positive expansions use 2x as the numerator and 2 as the
denominator. On each half of the unit interval, switch to homogeneous
coordinates with both variables nonnegative. The kernel checks all
coefficients as well as the inequality on the closed interval.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology


private def certificate (u v : ℝ) : ℝ :=
  let d := (20*v^2-3*u^2)^3
  2*1641^2*(v^2+u^2)*d^2 - ((1641*v+775*u)*d+4000000*v^7)^2

private theorem cert_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ certificate b (2*(a+b)) := by
  unfold certificate
  ring_nf
  positivity

private theorem cert_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ certificate (a+2*b) (2*(a+b)) := by
  unfold certificate
  ring_nf
  positivity

theorem rational_bound {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) :
    ((547/100+(31/12)*x)*(1-3*x^2/20)^3+5/3)^2 ≤
      2*(547/100)^2*(1+x^2)*((1-3*x^2/20)^3)^2 := by
  have hc : 0 ≤ certificate (2*x) 2 := by
    obtain ⟨h0,h1⟩ := h
    rcases le_total (2*x) 1 with h2|h2
    · have h := cert_left (a := 1-2*x) (b := 2*x) (by linarith) (by linarith)
      rwa [show 2*(1-2*x+2*x)=2 by ring] at h
    · have h := cert_right (a := 2-2*x) (b := 2*x-1) (by linarith) (by linarith)
      rwa [show 2-2*x+2*(2*x-1)=2*x by ring, show 2*(2-2*x+(2*x-1))=2 by ring] at h
  unfold certificate at hc
  dsimp only at hc
  apply sub_nonneg.mp
  convert div_nonneg hc (show (0:ℝ) ≤ (300*8000*2^7)^2 by norm_num) using 1
  ring

theorem scalar_ratio {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) :
    (1+Real.sqrt (5/2))*x + (5/3)/(1-3*x^2/20)^3 ≤
       547/100 * (Real.sqrt (2+2*x^2)-1) := by
  obtain ⟨h0,h1⟩ := h
  have hz : 0 < (1-3*x^2/20)^3 := by
    have : 0 < 1-3*x^2/20 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    positivity
  have h2 : 1 + Real.sqrt (5/2) ≤ 31/12 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5/2 by norm_num)]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right h2 h0) _)
  rw [← le_sub_iff_add_le',div_le_iff₀ hz]
  have h3 := rational_bound ⟨h0,h1⟩
  have h4 : (547/100+(31/12)*x)*(1-3*x^2/20)^3+5/3 ≤
      547/100 * Real.sqrt (2+2*x^2)*(1-3*x^2/20)^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    convert h3 using 1
    ring
  linarith only [h4]


/-- One plus the square root of twice the remaining squared norm. -/
def cq (q : ℝ) := 1 + Real.sqrt (2*(1-q^2))

theorem cq_ge (q : ℝ) : 1 ≤ cq q := by
  unfold cq
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem cq_le (q : ℝ) : cq q ≤ 5/2 := by
  unfold cq
  have hr : Real.sqrt (2*(1-q^2)) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem ratio_unit {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    q / cq q ∈ Set.Icc (0:ℝ) 1 := by
  have h := cq_ge q
  have hq0 := hq.1
  have hc : 0 < cq q := by linarith
  exact ⟨by positivity, (div_le_one hc).mpr (hq.2.trans h)⟩

theorem ratio_identity {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (2+2*(q/cq q)^2) - 1 = 1 / cq q := by
  have hc : 0 < cq q := lt_of_lt_of_le zero_lt_one (cq_ge q)
  have he : (cq q - 1)^2 = 2*(1-q^2) := by
    rw [cq,add_sub_cancel_left,Real.sq_sqrt]
    nlinarith [hq.1,hq.2,mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  rw [sub_eq_iff_eq_add, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  field_simp
  nlinarith only [he]

theorem coefficient_sum {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (1+Real.sqrt (5/2))*q + (5/3)*cq q/(1-3*(q/cq q)^2/20)^3 ≤ 547/100 := by
  have hc : 0 < cq q := lt_of_lt_of_le zero_lt_one (cq_ge q)
  have h := mul_le_mul_of_nonneg_right (scalar_ratio (ratio_unit hq)) hc.le
  rw [ratio_identity hq, add_mul, mul_assoc,div_mul_cancel₀ _ hc.ne', mul_assoc (547/100),
    div_mul_cancel₀ _ hc.ne',mul_one,div_mul_eq_mul_div] at h
  exact h

theorem design_slack {c a b z : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hs : 499 / 500 * c ≤ a)
    (hz : z ≤ (547 / 100) ^ 2 * max c b) : z ≤ 30 * max a b := by
  rcases le_total c b with h|h
  · rw [max_eq_right h] at hz
    linarith [le_max_right a b]
  · rw [max_eq_left h] at hz
    linarith [le_max_left a b]

end Phase.Metrology



end

end Papers.quantum_learning_and_measurement
