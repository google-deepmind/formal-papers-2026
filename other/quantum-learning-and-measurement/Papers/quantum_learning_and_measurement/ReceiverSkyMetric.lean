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

public import Papers.quantum_learning_and_measurement.ReceiverSkyTags

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The local metric of the tagged signal and all fixed instruments
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- The normalization agrees with ordinary Fisher information at positive masses. -/
def Rate (c : ℝ → ℝ → ℝ) (φ I : ℝ) :=
  Tendsto (fun h : ℝ => 4*c (φ+h) φ / h^2) (𝓝[≠] 0) (𝓝 I)

/-- `phaseInfo` is given by `4*oddMoment^2 * (fraction*major^2*Real.cos φ^2 +
(1-fraction)*minor^2*Real.sin φ^2)`. -/
def phaseInfo (φ : ℝ) :=
  4*oddMoment^2 * (fraction*major^2*Real.cos φ^2 + (1-fraction)*minor^2*Real.sin φ^2)

lemma rotation_rate {f : ℝ → ℝ} {φ v : ℝ} (h : HasDerivAt f v φ) :
    Rate (fun x y => separationSq (f x) (f y)) φ (4*v^2) := by
  have a := (hasDerivAt_iff_tendsto_slope_zero.mp h.cos).pow 2
  have b := (hasDerivAt_iff_tendsto_slope_zero.mp h.sin).pow 2
  have c := (a.add b).const_mul (4:ℝ)
  rw [show 4*((-Real.sin (f φ)*v)^2+(Real.cos (f φ)*v)^2) = 4*v^2 by
    linear_combination 4*v^2 * (Real.sin_sq_add_cos_sq (f φ))] at c
  refine c.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul,separationSq,div_eq_mul_inv,← inv_pow]
  ring

theorem phase_rate (φ : ℝ) : Rate prepared φ (phaseInfo φ) := by
  have a : HasDerivAt first (-(oddMoment*major)*Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul _
  have b : HasDerivAt second (-(oddMoment*minor)* -Real.sin φ) φ :=
    (Real.hasDerivAt_cos φ).const_mul _
  have d := ((rotation_rate a).const_mul fraction).add
    ((rotation_rate b).const_mul (1-fraction))
  rw [show fraction*(4*(-(oddMoment*major)*Real.cos φ)^2) +
      (1-fraction)*(4*(-(oddMoment*minor)* -Real.sin φ)^2) = phaseInfo φ by
    unfold phaseInfo; ring] at d
  refine d.congr' (Eventually.of_forall fun t => ?_)
  simp only [prepared]
  ring

theorem record_rate (φ : ℝ) : Rate (fun x y => roots (observed x) (observed y)) φ (phaseInfo φ) :=
    by
  simp only [observed_chord]
  exact phase_rate _

variable {A H : Type*} [Fintype A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem instrument_bound (M N : Instrument Qubit H A) (φ I : ℝ)
    (h : Rate (fun x y => roots (measured M N x) (measured M N y)) φ I) :
    I ≤ phaseInfo φ := by
  apply le_of_tendsto_of_tendsto' h (record_rate φ)
  intro t
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (optimal_chord M N _ _) (by norm_num)) (sq_nonneg t)

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
