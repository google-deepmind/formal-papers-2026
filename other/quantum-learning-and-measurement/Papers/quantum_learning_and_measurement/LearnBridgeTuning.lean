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

public import Papers.quantum_learning_and_measurement.LearnBridgeModeParts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common nonzero amplitude for any one or two fields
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

open scoped Classical in
/-- Fields of `Tuning` for A common nonzero amplitude for any one or two fields: `amp`,
`positive`, `total`, `small`. -/
structure Tuning (M G : ℝ) where
  /-- `Tuning.amp` has type `ℝ`. -/
  amp : ℝ
  /-- `Tuning.positive` has type `0 < amp`. -/
  positive : 0 < amp
  /-- `Tuning.total` has type `2 * amp ≤ G`. -/
  total : 2 * amp ≤ G
  /-- `Tuning.small` has type `amp * Real.sqrt M ≤ 1/4`. -/
  small : amp * Real.sqrt M ≤ 1/4

namespace Tuning

open scoped Classical in
/-- `fixed` in A common nonzero amplitude for any one or two fields. -/
def fixed (M : ℝ) (hG : 0 < G) : Tuning M G where
  amp := min (G/2) ((1/4)/(Real.sqrt M + 1))
  positive := lt_min (by positivity) (by positivity)
  total := by linarith [min_le_left (G/2) ((1/4)/(Real.sqrt M+1))]
  small := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg M)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity : (0:ℝ) ≤ (1/4)/(Real.sqrt M + 1))).trans_eq
        (div_mul_cancel₀ _ (by positivity))

variable (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (a b : Channel ι)

open scoped Classical in
/-- `modulation` in A common nonzero amplitude for any one or two fields. -/
def modulation : Path ι where
  atLabel i t := if i = a.1 then realTone n a.2 t else 0
  strong i := by
    by_cases h : i = a.1
    · simp only [h,↓reduceIte]
      exact (realTone_continuous n a.2).stronglyMeasurable
    simp only [h,↓reduceIte]
    exact stronglyMeasurable_const
  small i t := by
    split
    · exact realTone_bound _ _ _
    norm_num

open scoped Classical in
/-- `pair` in A common nonzero amplitude for any one or two fields. -/
def pair : Budget ι G where
  strength i := if i = a.1 ∨ i = b.1 then T.amp else 0
  nonneg i := by split; exacts [T.positive.le,le_rfl]
  total := by
    refine le_trans (sum_le_sum (g := fun i : ι =>
      (if i = a.1 then T.amp else 0) + (if i = b.1 then T.amp else 0)) (fun i _ => ?_)) ?_
    · have hp := T.positive
      split_ifs <;> grind
    rw [sum_add_distrib]
    simpa [two_mul] using T.total

open scoped Classical in
theorem signal_eq {g : ι → ℝ} (hg : g a.1 = T.amp) (t : ℝ) :
    (modulation n a).signal P g t =
      (T.amp : ℂ) • (realTone n a.2 t : ℂ) • P.field a.1 t := by
  rw [Path.signal,sum_eq_single a.1]
  · simp only [modulation,hg,↓reduceIte,mul_smul]
  · intro i _ hi
    simp [modulation,hi]
  simp

open scoped Classical in
theorem shift_eq {g : ι → ℝ} (hg : g a.1 = T.amp) :
    (modulation n a).shift P g = (T.amp : ℂ) • P.component n a := by
  simp only [Path.shift,T.signal_eq P n a hg,integral_smul,Spectrum.component]

open scoped Classical in
theorem shift_norm {g : ι → ℝ} (hg : g a.1 = T.amp) :
    ‖(modulation n a).shift P g‖ = T.amp * ‖P.component n a‖ := by
  rw [T.shift_eq P n a hg,norm_smul,Complex.norm_real,Real.norm_of_nonneg T.positive.le]

open scoped Classical in
theorem shift_small {g : ι → ℝ} (hg : g a.1 = T.amp) :
    ‖(modulation n a).shift P g‖ ≤ 1/4 := by
  rw [T.shift_norm P n a hg]
  exact (mul_le_mul_of_nonneg_left (P.component_bound _ _) T.positive.le).trans T.small

open scoped Classical in
theorem left (a b : Channel ι) : (T.pair a b).strength a.1 = T.amp := by simp [pair]

open scoped Classical in
theorem right (a b : Channel ι) : (T.pair a b).strength b.1 = T.amp := by simp [pair]

open scoped Classical in
theorem dot_eq :
    (modulation n a).dot (modulation n b) P (T.pair a b).strength =
      (T.amp : ℂ)^2 * P.mixed n a b := by
  rw [Path.dot,T.shift_eq P n a (T.left a b),T.shift_eq P n b (T.right a b),
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← sq]
  rfl


end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
