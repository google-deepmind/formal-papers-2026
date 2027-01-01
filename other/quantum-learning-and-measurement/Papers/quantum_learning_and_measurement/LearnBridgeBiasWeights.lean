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

public import Papers.quantum_learning_and_measurement.LearnBridgeBiasComplex

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Common variance and small-signal weights for the two parities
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

open scoped Classical in
/-- `gain` is given by `16 * level T`. -/
def gain (T : Tuning M G) := 16 * level T

open scoped Classical in
/-- `cost` is given by `1 + 2*|M| + level T`. -/
def cost (T : Tuning M G) := 1 + 2*|M| + level T

open scoped Classical in
theorem gain_one (T : Tuning M G) : 1 ≤ gain T := by
  unfold gain
  linarith [level_one T]

open scoped Classical in
theorem cost_one (T : Tuning M G) : 1 ≤ cost T := by
  unfold cost
  linarith [level_one T,abs_nonneg M]

open scoped Classical in
theorem weight_power (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) :
    B.ρ + P.both n ≤ cost T * (B.ρ + 1) := by
  rw [mul_add,mul_one]
  exact add_le_add (le_mul_of_one_le_left B.rho_nonneg (cost_one T))
    ((P.both_bound n).trans (by unfold cost; linarith [le_abs_self M,level_pos T]))

open scoped Classical in
theorem weight_odd (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (e : Bool) (a b : Channel ι) :
    ‖T.parity P (signed n e) a b true‖ * (B.ρ+1) ≤ cost T*(B.ρ+P.both n) := by
  rw [mul_add,mul_add,mul_one]
  have ho := T.parity_rare P (signed n e) a b
  refine add_le_add (mul_le_mul_of_nonneg_right
    ((ho.trans (T.band_le _ _)).trans (cost_one T)) B.rho_nonneg) (ho.trans ?_)
  rw [Tuning.band,both_signed]
  exact mul_le_mul_of_nonneg_right (by unfold cost level; linarith [abs_nonneg M]) (P.both_nonneg n)

open scoped Classical in
theorem even_second (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (hk : 0 < k) (e : Bool) (a b : Channel ι) :
    (observe B T P n k).avg
      (fun y => ‖contrast B e a b false y - T.parity P (signed n e) a b false‖^2) ≤
      gain T*(B.ρ+1)/(k*B.κ) := by
  have := B.contrast
  refine (contrast_second B T P n hk e a b false (v := B.ρ+1)
    (fun i => add_le_add le_rfl (ideal _ _ _ _).property.2)).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) (level_one T)) (add_nonneg B.rho_nonneg zero_le_one))
    (by positivity)

open scoped Classical in
theorem odd_second (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (hk : 0 < k) (e : Bool) (a b : Channel ι) :
    (observe B T P n k).avg
      (fun y => ‖contrast B e a b true y - T.parity P (signed n e) a b true‖^2) ≤
      gain T*(B.ρ+P.both n)/(k*B.κ) := by
  rw [gain,mul_assoc]
  refine contrast_second B T P n hk e a b true ?_
  intro i
  have h := (proxy B T P n (e,a,b,true,i)).variance
  simpa only [weightAt,↓reduceIte,one_pow,one_mul] using h


end Original
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
