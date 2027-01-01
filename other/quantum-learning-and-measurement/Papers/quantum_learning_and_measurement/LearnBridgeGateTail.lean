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

public import Papers.quantum_learning_and_measurement.LearnBridgeReportCombined
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSmall

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Unclipped Bernoulli tails at the weighted odd and even settings
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}

open scoped Classical in
theorem raw_tail (hk : 0 < k) (hx : 0 ≤ x) (h : (B.ρ + r.val) * (Real.exp x - 1) ≤ a) :
    (shots B r k).avg (fun z => mark (2*a < |raw B z - r.val|)) ≤
      2 * Real.exp (-(k * B.κ * x * a)) := by
  have hκ := B.contrast
  have hy : 0 ≤ k * B.κ * x := by positivity
  refine le_trans (Law.mono _ fun z => mark_exp (2*a) hy |raw B z - r.val|) ?_
  rw [Law.left]
  refine (mul_le_mul_of_nonneg_left (raw_mgf B r hx hk) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  gcongr
  linarith [mul_le_mul_of_nonneg_left h hy]

open scoped Classical in
theorem scaled_tail (hk : 0 < k) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (h : w * (B.ρ + r.val) * (Real.exp x - 1) ≤ a)
    (hd : d * w ≤ k * B.κ * x * a) (ha : 0 ≤ a) :
    (shots B r k).avg (fun z => mark (2*a < w*|raw B z - r.val|)) ≤
      2 * Real.exp (-d) := by
  rcases hw.eq_or_lt with hw | hw
  · simp_rw [← hw,zero_mul,mark_no (not_lt_of_ge (by positivity : 0 ≤ 2*a)),Law.const]
    positivity
  have he (z : Outcomes k) : 2*a < w*|raw B z - r.val| ↔
      2*(a/w) < |raw B z - r.val| := by rw [← mul_div_assoc,div_lt_iff₀' hw]
  simp_rw [he]
  refine (raw_tail hk hx ((le_div_iff₀' hw).mpr (by rwa [← mul_assoc]))).trans ?_
  rw [← mul_div_assoc]
  gcongr
  exact (le_div_iff₀ hw).mpr hd

open scoped Classical in
theorem quadratic (h : Proxy B A q w r) (ht : 0 < t) (hR : 0 ≤ R)
    (hc : 1 ≤ k * B.κ * t) (h₀ : R ≤ k * B.κ * t)
    (h₁ : R * (B.ρ + q) ≤ 2 * (k * B.κ) * t ^ 2) :
    (shots B r k).avg (fun z => mark (2*(4*A*t) < w*|raw B z - r.val|)) ≤
      2 * Real.exp (-R) := by
  have hA : 0 < A := zero_lt_one.trans_le h.one
  have hw := h.nonneg
  have hc' : 0 < (k:ℝ)*B.κ*t := zero_lt_one.trans_le hc
  have hκ : 0 < (k:ℝ)*B.κ := pos_of_mul_pos_left hc' ht.le
  have hbk := B.contrast
  have hk : 0 < (k:ℝ) := pos_of_mul_pos_left hκ hbk.le
  let x := R*w/(k*B.κ*t*A)
  have hx : 0 ≤ x := div_nonneg (by positivity) (by positivity)
  have hx' : |x| ≤ 1 := by
    rw [abs_of_nonneg hx]
    exact (div_le_one (by positivity)).mpr (mul_le_mul h₀ h.weight hw hc'.le)
  refine scaled_tail (Nat.cast_pos.mp hk) hx hw ?_ ?_ (by positivity)
  · have he := Real.abs_exp_sub_one_le hx'
    rw [abs_of_nonneg hx] at he
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he)
      (mul_nonneg hw (add_nonneg B.rho_nonneg r.property.1))).trans ?_
    have h₁' := mul_le_mul_of_nonneg_left h₁ hA.le
    have h₂ := mul_le_mul_of_nonneg_left h.variance hR
    unfold x
    field_simp
    linarith [mul_le_mul_of_nonneg_right h.one
      (by positivity : 0 ≤ k*B.κ*t^2*A)]
  unfold x
  field_simp
  linarith [mul_nonneg hR hw]


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
