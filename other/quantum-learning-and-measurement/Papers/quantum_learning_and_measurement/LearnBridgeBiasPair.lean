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

public import Papers.quantum_learning_and_measurement.LearnBridgeBiasWeights

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform bias for an ordered pair of real field modulations
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Original
open ProductTest Samples Wick.Readout
open Wick.Inverse (mix_ofReal mix_sub mix_add mix_left mix_right mix_div mix_const)

variable {X : Type} [Fintype X] {L : Law X} {k j : ℕ}
    {z : Set.Icc (0 : ℝ) 1} {B : BinaryDevice} {ι : Type} [Fintype ι]
    {M G t u v w A R : ℝ} {T : Tuning M G} {P : Spectrum ι M} {n : ℤ}

open Wick.Inverse (estimate linear_bias)

open scoped Classical in
/-- `loss` is given by `2048*gain T*(cost T)^2`. -/
def loss (T : Tuning M G) := 2048*gain T*(cost T)^2

open scoped Classical in
theorem loss_pos (T : Tuning M G) : 0 < loss T := by
  have : 0 < gain T := zero_lt_one.trans_le (gain_one T)
  have : 0 < cost T := zero_lt_one.trans_le (cost_one T)
  unfold loss
  positivity

open scoped Classical in
theorem channel_bias (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (hk : 0 < k) (e : Bool) (a b : Channel ι) :
    ‖(observe B T P n k).mix (fun y => estimate (contrast B e a b false y)
      (contrast B e a b true y)) - (T.amp : ℂ)^2 * P.mixed (signed n e) a b‖ ≤
      loss T * √((B.ρ+P.both n)*(B.ρ+1))/(k*B.κ) := by
  have hκ := B.contrast
  have h₁ := contrast_mean B T P n hk e a b false
  have h₂ := contrast_mean B T P n hk e a b true
  have h₃ := even_second B T P n hk e a b
  have h₄ := odd_second B T P n hk e a b
  have h₅ := weight_odd B T P n e a b
  rw [T.even] at h₁ h₃
  rw [T.odd] at h₂ h₄ h₅
  exact ((T.weak P (signed n e) a b).bias h₁ h₂ h₄ h₃).trans
    (linear_bias (gain_one T) (cost_one T)
      (add_nonneg B.rho_nonneg (P.both_nonneg _)) (add_nonneg B.rho_nonneg zero_le_one)
      (by positivity) (weight_power B T P n) h₅)

open scoped Classical in
theorem pair_bias (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (hk : 0 < k) (e : Bool) (a b : Channel ι) :
    ‖(observe B T P n k).mix (fun y => T.estimatePair (fun z => raw B (y (e,z))) a b)
      - P.mixed (signed n e) a b‖ ≤
      (loss T/T.amp^2) * √((B.ρ+P.both n)*(B.ρ+1))/(k*B.κ) := by
  have hh := channel_bias B T P n hk e a b
  have ht := T.positive
  unfold Tuning.estimatePair
  rw [mix_div,div_sub' (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.ne')),
    norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring)


end Original
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
