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

public import Papers.quantum_learning_and_measurement.LearnBridgeSmallSignal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sine and cosine probes recover the original complex Fourier vectors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

/-- Abbreviation for `ι × Bool`. -/
abbrev Channel (ι : Type) := ι × Bool

/-- `realTone` is given by `if b then (tone n t).im else (tone n t).re`. -/
def realTone (n : ℤ) (b : Bool) (t : ℝ) := if b then (tone n t).im else (tone n t).re

theorem realTone_sin (n : ℤ) (t : ℝ) :
    realTone n true t = Real.sin (Real.pi * n * t) := by
  simp only [realTone,↓reduceIte,tone,wave,mul_right_comm _ Complex.I,
    ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im]

theorem realTone_cos (n : ℤ) (t : ℝ) :
    realTone n false t = Real.cos (Real.pi * n * t) := by
  simp only [realTone,Bool.false_eq_true,↓reduceIte,tone,wave,mul_right_comm _ Complex.I,
    ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem realTone_continuous (n : ℤ) (b : Bool) : Continuous (realTone n b) := by
  cases b
  · exact (wave_continuous _).re
  exact (wave_continuous _).im

theorem realTone_bound (n : ℤ) (b : Bool) (t : ℝ) : |realTone n b t| ≤ 1 := by
  cases b
  · exact (Complex.abs_re_le_norm _).trans_eq (tone_norm _ _)
  exact (Complex.abs_im_le_norm _).trans_eq (tone_norm _ _)

theorem fullTone (n : ℤ) (t : ℝ) :
    tone n t = (realTone n false t : ℂ) + Complex.I * realTone n true t := by
  rw [mul_comm]
  exact (Complex.re_add_im _).symm

theorem fullTone_neg (n : ℤ) (t : ℝ) :
    tone (-n) t = (realTone n false t : ℂ) - Complex.I * realTone n true t := by
  rw [tone_neg,fullTone,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,
    neg_mul,sub_eq_add_neg]

namespace Spectrum

variable (P : Spectrum ι M) (n : ℤ) (a : Channel ι)

/-- `component` is given by `∫ t in time, (realTone n a.2 t : ℂ) • P.field a.1 t`. -/
def component := ∫ t in time, (realTone n a.2 t : ℂ) • P.field a.1 t

theorem component_int : IntegrableOn (fun t => (realTone n a.2 t : ℂ) • P.field a.1 t) time :=
  (show Continuous (fun t => (realTone n a.2 t : ℂ) • P.field a.1 t) by
    have h := realTone_continuous n a.2
    have he := P.field_continuous a.1
    fun_prop).continuousOn.integrableOn_Icc.mono_set
    Set.Ico_subset_Icc_self

theorem component_bound : ‖P.component n a‖ ≤ Real.sqrt M := by
  refine (norm_setIntegral_le_of_norm_le_const (by simp [time,Real.volume_Ico])
    (C := Real.sqrt M) (fun t _ => ?_)).trans_eq ?_
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (realTone_bound _ _ _)).trans (P.field_bound _ _)
  simp [Measure.real,time,Real.volume_Ico]

theorem coefficient_parts (i : ι) :
    P.coefficient i n = P.component n (i,false) - Complex.I • P.component n (i,true) := by
  simp only [coefficient,fullTone_neg,sub_smul,mul_smul]
  refine Eq.trans (integral_sub (P.component_int n (i,false)) ((P.component_int n (i,
      true)).smul Complex.I)) ?_
  simp only [integral_smul,component]

theorem coefficient_neg_parts (i : ι) :
    P.coefficient i (-n) = P.component n (i,false) + Complex.I • P.component n (i,true) := by
  simp only [coefficient,neg_neg,fullTone n,add_smul,mul_smul]
  refine Eq.trans (integral_add (P.component_int n (i,false)) ((P.component_int n (i,
      true)).smul Complex.I)) ?_
  simp only [integral_smul,component]


end Spectrum
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
