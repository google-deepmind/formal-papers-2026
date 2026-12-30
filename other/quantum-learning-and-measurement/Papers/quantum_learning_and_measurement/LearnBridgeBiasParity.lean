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

public import Papers.quantum_learning_and_measurement.LearnBridgeBiasWeighted

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The original deconvolved estimates at a signed frequency pair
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

variable {d : ℝ} {y : Data ι k}

open scoped Classical in
/-- `discrepancy` is given by `weightAt T P n z * |raw B (y z) - (ideal T P n z).val|`. -/
def discrepancy (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (y : Data ι k) (z : Menu ι) :=
  weightAt T P n z * |raw B (y z) - (ideal T P n z).val|

open scoped Classical in
theorem discrepancy_nonneg (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (y : Data ι k) (z : Menu ι) : 0 ≤ discrepancy B T P n y z :=
  mul_nonneg (proxy B T P n z).nonneg (abs_nonneg _)

open scoped Classical in
theorem parity_diff (h : ∀ z, discrepancy B T P n y z ≤ d)
    (e : Bool) (a b : Channel ι) (o : Bool) :
    (if o then 1 else T.band P n) *
    ‖Tuning.parityValue (fun z => raw B (y (e,z))) a b o -
       T.parity P (signed n e) a b o‖ ≤ 4*d := by
  rw [← T.parity_exact,Tuning.parityValue,Tuning.parityValue,read_sub]
  have hw : 0 ≤ if o then 1 else T.band P n := by
    split
    · exact zero_le_one
    · exact T.band_nonneg P n
  refine (mul_le_mul_of_nonneg_left (read_bound _) hw).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => d) (fun z _ => h (e,a,b,o,z))).trans_eq ?_
  simp [Spoke]

open scoped Classical in
theorem pair_diff (h : ∀ z, discrepancy B T P n y z ≤ d)
    (e : Bool) (a b : Channel ι) :
    ‖T.estimatePair (fun z => raw B (y (e,z))) a b - P.mixed (signed n e) a b‖ ≤
      (64/T.amp^2)*d := by
  have ho := parity_diff h e a b true
  simp only [↓reduceIte,one_mul] at ho
  have he := parity_diff h e a b false
  simp only [Bool.false_eq_true,↓reduceIte] at he
  have hh := T.parity_rare P (signed n e) a b
  rw [Tuning.band,both_signed] at hh
  refine (T.pair_error P (signed n e) a b _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add ho ((mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans he))
    (by positivity : (0:ℝ) ≤ 8/T.amp^2)).trans_eq ?_
  ring

open scoped Classical in
theorem recovery (hd : 0 ≤ d) (h : ∀ z, discrepancy B T P n y z ≤ d) :
    ‖read B T y - target P n‖ ≤ parityFactor T * d := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (parityFactor_pos T).le hd)).mpr ?_
  rintro ⟨e,i,j⟩
  simp only [Pi.sub_apply,read,target,Tuning.estimate,P.mode_parts,Spectrum.combine_sub]
  refine (Spectrum.combine_bound _).trans ((sum_le_sum fun a _ =>
    sum_le_sum fun b _ => pair_diff h e (i,a) (j,b)).trans_eq ?_)
  simp only [Fintype.sum_bool,parityFactor]
  ring



end Original
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
