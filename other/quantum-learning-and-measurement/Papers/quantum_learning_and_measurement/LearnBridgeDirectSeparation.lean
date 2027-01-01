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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectProbe
public import Papers.quantum_learning_and_measurement.LearnBridgeVisibleCalibration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operational separation by a constant probe at any positive allowed coupling
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct

open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

variable {K ε b₀ : ℝ}

open scoped Classical in
/-- `dcScale` is given by `1 / (g^2 * dcCoherence g M)`. -/
def dcScale (M g : ℝ) := 1 / (g^2 * dcCoherence g M)

open scoped Classical in
theorem dcScale_pos (M : ℝ) (hg : 0 < g) : 0 < dcScale M g := by
  unfold dcScale dcCoherence
  positivity

open scoped Classical in
theorem dc_contrast (hab : a ≤ b) (hb : b ≤ M) (g : ℝ) :
    g^2 * dcCoherence g M * (b-a) ≤
      (1 - dcCoherence g b)/2 - (1 - dcCoherence g a)/2 := by
  have h₁ : dcCoherence g M ≤ dcCoherence g b := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hb (by have := sq_nonneg g; linarith))
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*g^2*(b-a)))
    (Real.exp_pos (-2*g^2*b)).le
  rw [← Real.exp_add,show -2*g^2*b + 2*g^2*(b-a) = -2*g^2*a by ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg g)) (sub_nonneg.mpr hab)
  unfold dcCoherence at h₃ ⊢
  linarith only [h₂,h₃]

open scoped Classical in
theorem dc_separation (i : ι) (hg : 0 < g) (hG : g ≤ G)
    (ha : admissible M s (0, a)) (hb : admissible M s (0, b))
    (he : 0 < ε) (hk : dcScale M g < K) (hd : b - a = 2 * K * ε) :
    2*ε < During.distance G (spike i ha) (spike i hb) := by
  have hK : 0 < K := (dcScale_pos M hg).trans hk
  have hab : a ≤ b := sub_nonneg.mp (hd.symm ▸ (by positivity : 0 ≤ 2*K*ε))
  have hp : 0 < g^2 * dcCoherence g M := mul_pos (by positivity) (Real.exp_pos _)
  have h := During.setup_le (dcProbe i hg hG) id (spike i ha) (spike i hb)
  simp only [id_eq,dc_probability] at h
  rw [abs_sub_comm] at h
  refine lt_of_lt_of_le ?_ ((dc_contrast hab hb.mass g).trans ((le_abs_self _).trans h))
  rw [hd]
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hk) he
  linarith only [hh]

open scoped Classical in
theorem dc_symmetric_separation (i : ι) (hg : 0 < g) (hG : g ≤ G)
    (hv : admissible M s (0, b₀ - K * ε)) (hw : admissible M s (0, b₀ + K * ε))
    (he : 0 < ε) (hk : dcScale M g < K) :
    2*ε < During.distance G (spike i hv) (spike i hw) :=
  dc_separation i hg hG hv hw he hk (by ring)


end QuantumLearning.Stationary.Info.Direct
end

end Papers.quantum_learning_and_measurement
