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

public import Papers.quantum_learning_and_measurement.LearnBridgeParityMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fourth moments of the recovered complex matrix entries at each frequency
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout

variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}
open Calibration ProductTest Samples
variable {k m : ℕ}

open scoped Classical in
/-- `pairCost` is given by `(8/T.amp^2)^4 * 8 * (2 * 768) * (1+T.amp^2)^2`. -/
def pairCost := (8/T.amp^2)^4 * 8 * (2 * 768) * (1+T.amp^2)^2

open scoped Classical in
/-- `factor` is given by `4^4 * T.pairCost`. -/
def factor := 4^4 * T.pairCost

open scoped Classical in
theorem pairCost_nonneg : 0 ≤ T.pairCost := by unfold pairCost; positivity

open scoped Classical in
theorem factor_nonneg : 0 ≤ T.factor := mul_nonneg (by norm_num) T.pairCost_nonneg

open scoped Classical in
theorem pair_point (w : Batch ι m) :
    ‖T.estimatePair (empirical w) a b - P.mixed n a b‖^4 ≤ (8/T.amp^2)^4 * 8 *
      (‖T.parityError P n a b true w‖^4 +
        (‖T.parity P n a b true‖ * ‖T.parityError P n a b false w‖)^4) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (T.pair_error P n a b (empirical w)) 4).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_four _ _) (by positivity)

open scoped Classical in
theorem mixed_four (hm : 0 < m) :
    (T.batch P n m).avg (fun w => ‖T.estimatePair (empirical w) a b - P.mixed n a b‖^4) ≤
      T.pairCost * fourth (P.both n) m := by
  refine ((T.batch P n m).mono (fun w => T.pair_point P n a b w)).trans ?_
  rw [Law.left,Law.add,pairCost]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (T.odd_four P n a b hm) (T.weighted_four P n a b hm))
    (by positivity : 0 ≤ (8/T.amp^2)^4*8)).trans ?_
  have he := T.fourth_scale P n m
  calc
    _ = (8/T.amp^2)^4 * 8 * (2 * 768) * fourth (T.band P n) m := by ring
    _ ≤ _ := by rw [mul_assoc _ ((1+_)^2)]; gcongr

open scoped Classical in
theorem moment4 (hm : 0 < m) (i j : ι) :
    (T.batch P n m).avg (fun w => ‖T.estimate (empirical w) i j - P.mode i j n‖^4) ≤
      T.factor * fourth (P.both n) m := by
  let F (z : Spoke) (w : Batch ι m) :=
    T.estimatePair (empirical w) (i,z.1) (j,z.2) - P.mixed n (i,z.1) (j,z.2)
  refine (norm_average_four (T.batch P n m) (F := F)
    (c := T.pairCost * fourth (P.both n) m) ?_ ?_).trans_eq ?_
  · intro w
    rw [estimate,P.mode_parts,Spectrum.combine_sub,Fintype.sum_prod_type]
    exact Spectrum.combine_bound _
  · exact fun q => T.mixed_four P n (i,q.1) (j,q.2) hm
  norm_num [factor,Spoke,mul_assoc]

open scoped Classical in
/-- `error` is given by `∑ i, ∑ j, ‖T.estimate (empirical w) i j - P.mode i j n‖^4`. -/
def error (w : Batch ι m) :=
  ∑ i, ∑ j, ‖T.estimate (empirical w) i j - P.mode i j n‖^4

open scoped Classical in
/-- `errorFactor` is given by `(Fintype.card ι : ℝ)^2 * T.factor`. -/
def errorFactor (ι : Type) [Fintype ι] := (Fintype.card ι : ℝ)^2 * T.factor

open scoped Classical in
theorem error_nonneg (w : Batch ι m) : 0 ≤ T.error P n w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

open scoped Classical in
theorem errorFactor_nonneg (ι : Type) [Fintype ι] : 0 ≤ T.errorFactor ι :=
  mul_nonneg (sq_nonneg _) T.factor_nonneg

open scoped Classical in
theorem expected_error (hm : 0 < m) :
    (T.batch P n m).avg (T.error P n) ≤ T.errorFactor ι * fourth (P.both n) m := by
  unfold error
  simp only [Law.sum_avg]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => T.moment4 P n hm i j).trans_eq ?_
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,errorFactor]
  ring


end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
