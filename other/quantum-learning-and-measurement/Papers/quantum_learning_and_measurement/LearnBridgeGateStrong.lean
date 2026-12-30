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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateSmall
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkStrength

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exponential large-residual scale at each screen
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
/-- `exponent` is given by `D * (u / A) / (A*t)`. -/
def exponent (A D t u : ℝ) := D * (u / A) / (A*t)

open scoped Classical in
theorem strong_scale (hb : Budget B h t R D k) (ha : 2 ≤ A) (hu : A * t ≤ u) :
    0 < u/A ∧ 0 < exponent A D t u ∧
    1 ≤ k*B.κ*(u/A) ∧
    exponent A D t u ≤ k*B.κ*(u/A) ∧
    exponent A D t u * (B.ρ + (h+u)) ≤ 2*(k*B.κ)*(u/A)^2 := by
  have hA : 0 < A := by linarith
  have ht := hb.accuracy
  have hv := (le_div_iff₀' hA).mpr hu
  have hx := ht.trans_le hv
  have hκ := B.contrast
  have hD := zero_lt_one.trans_le hb.unit
  have hm : 0 ≤ k * B.κ := by positivity
  have hr : D * (B.ρ + h) ≤ 2*(k*B.κ)*t^2 := by
    have he := mul_le_mul_of_nonneg_right hb.order (add_nonneg B.rho_nonneg hb.baseline)
    linarith [hb.noise,hb.leakage]
  unfold exponent
  refine ⟨hx,by positivity,hb.trials.trans (mul_le_mul_of_nonneg_left hv hm),?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hb.linear hx.le).trans ?_
    linarith [mul_le_mul_of_nonneg_right ha
      (show 0 ≤ k*B.κ*t*(u/A) by positivity),show 0 ≤ k*B.κ*t*(u/A) by positivity]
  rw [← add_assoc,mul_add,two_mul,add_mul]
  refine add_le_add ?_ ?_
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right hr hx.le).trans ?_
    have hh := (mul_le_mul_of_nonneg_right ha hx.le).trans' (mul_le_mul_of_nonneg_left hv
        zero_le_two)
    linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ k*B.κ*t*(u/A))]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb.linear hx.le) (show 0 ≤
      u from (mul_pos hA ht).le.trans hu)).trans_eq ?_
  field_simp


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
