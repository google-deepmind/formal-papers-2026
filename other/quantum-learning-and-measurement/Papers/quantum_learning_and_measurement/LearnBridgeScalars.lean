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

public import Papers.quantum_learning_and_measurement.LearnBridgeRowMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exponential estimates for the centered direction

The half-line bounds used below hold for both signs of the transform
parameter. No relation between the copy count and the dimension is needed.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Real

/-- `offset` is given by `Real.exp (-s * ((i + 1 : ℕ) : ℝ)) * (1 - s)⁻¹ ^ (i+1)`. -/
def offset (s : ℝ) (i : ℕ) :=
  Real.exp (-s * ((i + 1 : ℕ) : ℝ)) * (1 - s)⁻¹ ^ (i+1)

theorem offset_sq {s : ℝ} (hs : |s| ≤ 1 / 4) (i : ℕ) :
    offset s i ^ 2 ≤ Real.exp (4 * s ^ 2 * ((i+1 : ℕ) : ℝ)) := by
  have hs' := (abs_le.mp hs).2
  have hp : 0 < 1 - s := by linarith
  have ha : (1 - s)⁻¹ ≤ Real.exp (s + 2 * s ^ 2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 1 - 2 * s by linarith)]
  have hb := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) ha (i+1)
  rw [← Real.exp_natCast_mul] at hb
  unfold offset
  apply pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) 2 |>.trans
  rw [← Real.exp_add, sq, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem inverse_sq {s : ℝ} (hs : |s| ≤ 1 / 4) :
    ((1 - s)⁻¹ : ℝ) ^ 2 - 1 ≤ 2 * s + 16 * s ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  have hp : 0 < 1 - s := by linarith
  have hc : (3 - 2 * s) ≤ 16 * (1 - s) ^ 2 := by
    nlinarith only [hl, hu, sq_nonneg (s - 1/4)]
  rw [inv_pow, sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg s)]

theorem count_exp {p s : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hs : |s| ≤ 1 / 4) (t : ℕ) :
    Real.exp (-s * t * p) ^ 2 * (1 + (((1 - s)⁻¹ : ℝ) ^ 2 - 1) * p) ^ t ≤
      Real.exp (16 * s ^ 2 * (t * p)) := by
  have hn : 0 ≤ 1 + ((1 - s)⁻¹ ^ 2 - 1) * p := by
    nlinarith only [hu, mul_nonneg (sq_nonneg (1 - s)⁻¹) hp]
  have hb : 1 + ((1 - s)⁻¹ ^ 2 - 1) * p ≤ Real.exp ((2 * s + 16 * s ^ 2) * p) :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_right (inverse_sq hs) hp])
      (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hb t) (sq_nonneg _)).trans
  rw [sq, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem offset_exp {t : ℕ} {m : ℕ → ℝ} (hm : ∀ i ∈ range t, 0 ≤ m i)
    (h₁ : ∑ i ∈ range t, m i = 1)
    (hb : ∀ i ∈ range t, m i ≤ (t.choose (i + 1) : ℝ) / (i + 1).factorial)
    {s : ℝ} (hs : |s| ≤ 1 / 4) :
    ∑ i ∈ range t, offset s i ^ 2 * m i ≤ Real.exp (16 * s ^ 2 * Real.sqrt t) := by
  have hu : 4 * s ^ 2 ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hs
    nlinarith
  apply (sum_le_sum (s := range t) (fun i hi =>
    mul_le_mul_of_nonneg_right (offset_sq hs i) (hm i hi))).trans
  apply (row_mgf hm h₁ hb (by positivity) hu).trans
  exact Real.exp_le_exp.mpr (by linarith)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
