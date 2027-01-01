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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateRare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# When there is no smooth component the noisy even settings can be unrestricted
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

variable {data : Data ι k}

open scoped Classical in
theorem capped_pair (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (a b : Channel ι)
    (f : Station ι → ℝ) :
    ‖T.estimatePair f a b - P.mixed n a b‖ ≤ (8/T.amp^2) *
      (‖Tuning.parityValue f a b true - T.parity P n a b true‖ +
        ‖T.parity P n a b true‖) := by
  have ht := (T.weak P n a b).capped (Tuning.parityValue f a b false)
    (Tuning.parityValue f a b true)
  rw [Tuning.estimatePair,div_sub' (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr T.positive.ne')),
    norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg T.positive.le,T.odd]
  refine (div_le_div_of_nonneg_right (ht.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)))
      (by norm_num : (0:ℝ) ≤ 8))) (sq_nonneg _)).trans_eq ?_
  ring

open scoped Classical in
theorem odd_pair (hd : T.band P n ≤ d)
    (hf : ∀ z, weightAt T P n z = 1 → Original.discrepancy B T P n data z ≤ d)
    (e : Bool) (a b : Channel ι) :
    ‖T.estimatePair (fun z => raw B (data (e,z))) a b - P.mixed (signed n e) a b‖ ≤
      (64/T.amp^2)*d := by
  have he : ‖Tuning.parityValue (fun z => raw B (data (e,z))) a b true -
      T.parity P (signed n e) a b true‖ ≤ 4*d := by
    rw [← T.parity_exact,Tuning.parityValue,Tuning.parityValue,read_sub]
    refine (read_bound _).trans ((sum_le_sum (g := fun _ => d) ?_).trans_eq ?_)
    · intro p _
      have h := hf (e,a,b,true,p) rfl
      change 1 * _ ≤ d at h
      rwa [one_mul] at h
    simp [Spoke]
  have hh := T.parity_rare P (signed n e) a b
  rw [Tuning.band,both_signed] at hh
  have hu : 0 ≤ d := (T.band_nonneg P n).trans hd
  refine (capped_pair _ _ _ _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add he (hh.trans hd))
    (by positivity : (0:ℝ) ≤ 8/T.amp^2)).trans ?_
  have := T.positive
  field_simp
  linarith

open scoped Classical in
theorem recovered (hd : 0 ≤ d) (hb : h = 0 → T.band P n ≤ d)
    (hf : ∀ z, (h = 0 → weightAt T P n z = 1) → Original.discrepancy B T P n data z ≤ d) :
    ‖Original.read B T data - target P n‖ ≤ parityFactor T * d := by
  by_cases hh : h = 0
  · have he := odd_pair (hb hh) (fun z hz => hf z (fun _ => hz))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (parityFactor_pos T).le hd)).mpr ?_
    rintro ⟨e,i,j⟩
    simp only [Pi.sub_apply,Original.read,target,Tuning.estimate,P.mode_parts,Spectrum.combine_sub]
    refine (Spectrum.combine_bound _).trans ((sum_le_sum fun a _ =>
      sum_le_sum fun b _ => he e (i,a) (j,b)).trans_eq ?_)
    simp only [Fintype.sum_bool,parityFactor]
    ring
  exact Original.recovery hd (fun z => hf z (fun h => (hh h).elim))


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
