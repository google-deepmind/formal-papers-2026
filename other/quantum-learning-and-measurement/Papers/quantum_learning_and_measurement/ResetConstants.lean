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

public import Papers.quantum_learning_and_measurement.ResetTaylor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common fraction for a bounded report and a list of coherent blocks
-/

noncomputable section
namespace QuantumLearning.Reset

/-- `infoWeight` is given by `1 + Real.sqrt (5/2)`. -/
def infoWeight : ℝ := 1 + Real.sqrt (5/2)

/-- `defectWeight` is given by `1 + 4*(1+Real.sqrt 2)/3`. -/
def defectWeight : ℝ := 1 + 4*(1+Real.sqrt 2)/3

/-- `phaseWeight` is given by `5*(1+Real.sqrt 2)/6`. -/
def phaseWeight : ℝ := 5*(1+Real.sqrt 2)/6

lemma rt_bound : Real.sqrt 2 ≤ 14143/10000 := by
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem phase_bound : phaseWeight ≤ 2013/1000 := by
  unfold phaseWeight
  linarith [rt_bound]

theorem mixed_budget :
    defectWeight/(109/20) + (infoWeight/(109/20))^2 ≤ 1 := by
  have hu : Real.sqrt (5/2) ≤ 15812/10000 := by
    have h : (Real.sqrt (5/2))^2 = 5/2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h : (Real.sqrt (5/2))^2 = 5/2 := Real.sq_sqrt (by norm_num)
  unfold defectWeight infoWeight
  nlinarith [rt_bound]

theorem bridged_phase {v x q B : ℝ} (hq : 0 ≤ q) (hl : q ≤ 1 + Real.sqrt 2)
    (hx : q * x ^ 2 ≤ 1) (hb : B ≤ 9 / 50)
    (hv : v ≤ 9 * x ^ 2 / 20 + B / 2 * max 1 (v / (7 / 25))) :
    q * max 1 (v/(7/25)) ≤ 1+Real.sqrt 2 := by
  by_cases hc : v/(7/25) ≤ 1
  · rwa [max_eq_left hc, mul_one]
  have hu := le_of_not_ge hc
  rw [max_eq_right hu] at hv ⊢
  have hw : 19*v ≤ 45*(7/25)*x^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ v by linarith)]
  have hp : (7:ℝ)/5 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_left hw hq]

theorem retained_bounded {A : ℝ} (h : 0 ≤ A) (hu : A ≤ 1 / 8) :
   4/15*A ≤ 2*A/5*(67/100-A^2/30) := by
  have h2 : A^2 ≤ 1/64 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h]

theorem retained_phase {B b : ℝ} (h : 0 ≤ B) (hg : 63 / 64 * B ≤ b) :
   8/45 * min B (9/50) ≤
      12/25*(1/2)*(755/1000-(9/100)^2/6)*min b (9/50) := by
  have h1 : 0 ≤ min B (9/50) := le_min h (by norm_num)
  have h2 : 63/64*min B (9/50) ≤ min b (9/50) := by
    apply le_min
    · linarith [min_le_left B (9/50)]
    · linarith [min_le_right B (9/50)]
  linarith

theorem retained_signs {S u : ℝ} (hs : 0 ≤ S) (hc : S ≤ 1 / 4)
    (hl : S / (1 + (12 / 25) ^ 2) ≤ u) (hh : u ≤ S) :
    12/25*S ≤ 3/5*(u-u^3/6) := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1+(12/25:ℝ)^2)] at hl
  have hp : 0 ≤ u := by linarith
  have hq : u^2 ≤ 1/16 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hq hp]

/-- The last implication uses the local converse only if both attainable
designs are below their respective saturation levels. -/
theorem reset_fraction {A B T t : ℝ} (unit : T ≤ 1) (hB : 0 ≤ B)
    (bound : B ≤ 9 / 50 → T ≤ 109 / 20 * A + phaseWeight * B)
    (report : 4 / 15 * min A (1 / 8) ≤ t) (phase : 8 / 45 * min B (9 / 50) ≤ t) :
    T/32 ≤ t := by
  by_cases h : 1/8 ≤ A
  · rw [min_eq_right h] at report
    linarith
  by_cases k : 9/50 ≤ B
  · rw [min_eq_right k] at phase
    linarith
  rw [min_eq_left (le_of_not_ge h)] at report
  rw [min_eq_left (le_of_not_ge k)] at phase
  linarith [bound (le_of_not_ge k),mul_le_mul_of_nonneg_right phase_bound hB]

end QuantumLearning.Reset


end

end Papers.quantum_learning_and_measurement
