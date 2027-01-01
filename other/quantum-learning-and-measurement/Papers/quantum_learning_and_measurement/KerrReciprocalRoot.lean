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

public import Papers.quantum_learning_and_measurement.KerrScattering

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rational bounds for the two radial square roots
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

/-- `amp` is given by `Real.sqrt (1/(1-y))`. -/
def amp (y : ℝ) := Real.sqrt (1/(1-y))
/-- `approxRoot` is given by `1 + y/2 + k*y^2`. -/
def approxRoot (k y : ℝ) := 1 + y/2 + k*y^2
/-- `gap` is given by `(3/4-2*k)+(1/4+k)*y+(k-k^2)*y^2+k^2*y^3`. -/
def gap (k y : ℝ) :=
  (3/4-2*k)+(1/4+k)*y+(k-k^2)*y^2+k^2*y^3

theorem gap_identity (k y : ℝ) :
    1 - (1-y)*approxRoot k y^2 = y^2 * gap k y := by
  unfold approxRoot gap
  ring

theorem amp_sq {y : ℝ} (hy : y < 1) : amp y ^ 2 = 1/(1-y) := by
  have h := sub_pos.mpr hy
  exact Real.sq_sqrt (by positivity)

theorem amp_below {y k : ℝ} (hy : y < 1) (hg : 0 ≤ gap k y) :
    approxRoot k y ≤ amp y := by
  have hs : approxRoot k y ^ 2 ≤ amp y ^ 2 := by
    rw [amp_sq hy,le_div_iff₀ (by linarith)]
    linarith only [gap_identity k y,mul_nonneg (sq_nonneg y) hg]
  nlinarith only [hs,show 0 ≤ amp y from Real.sqrt_nonneg _]

theorem amp_above {y k : ℝ} (hy : y < 1) (hg : gap k y ≤ 0)
    (hp : 0 ≤ approxRoot k y) : amp y ≤ approxRoot k y := by
  have hs : amp y ^ 2 ≤ approxRoot k y ^ 2 := by
    rw [amp_sq hy,div_le_iff₀ (by linarith)]
    linarith only [gap_identity k y,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hg]
  nlinarith only [hs,hp]

theorem scatter_root {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1 / 5) :
    approxRoot (3/8) y ≤ amp y ∧ amp y ≤ approxRoot (1/2) y := by
  have hc : y < 1 := by linarith
  have h₂ : y^2 ≤ (1/5:ℝ)^2 := pow_le_pow_left₀ ha hb _
  have h₃ : y^3 ≤ (1/5:ℝ)^3 := pow_le_pow_left₀ ha hb _
  constructor
  · apply amp_below hc
    unfold gap
    linarith only [ha,sq_nonneg y,pow_nonneg ha 3]
  · apply amp_above hc
    · unfold gap
      linarith only [hb,h₂,h₃]
    · unfold approxRoot
      positivity

theorem infall_root {y : ℝ} (ha : -0.18 ≤ y) (hb : y ≤ 0.005) :
    approxRoot 0.25 y ≤ amp y ∧ amp y ≤ approxRoot 0.4 y := by
  have hc : y < 1 := by linarith
  have h₂ : y^2 ≤ 0.18^2 := by nlinarith
  have h₃ := mul_nonneg (show 0 ≤ y + 0.18 by linarith) (sq_nonneg y)
  have h₄ := mul_nonneg (show 0 ≤ 0.005-y by linarith) (sq_nonneg y)
  constructor
  · apply amp_below hc
    unfold gap
    linarith only [ha,h₃,sq_nonneg y]
  · apply amp_above hc
    · unfold gap
      linarith only [hb,h₂,h₄]
    · unfold approxRoot
      linarith only [ha,sq_nonneg y]

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
