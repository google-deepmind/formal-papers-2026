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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineCovariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact response of real cosine modulation at integer frequencies
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick


open scoped Classical in
/-- `cosine` is given by `Real.cos (freq m * t)`. -/
def cosine (m : ℤ) (t : ℝ) := Real.cos (freq m * t)
open scoped Classical in
/-- `sine` is given by `Real.sin (freq m * t)`. -/
def sine (m : ℤ) (t : ℝ) := Real.sin (freq m * t)

open scoped Classical in
theorem gain_freq (n : ℤ) : Stationary.gain (freq n) = if n = 0 then 1 else 0 := by
  split
  · subst n
    simp [freq,gain_zero]
  exact gain_even _ (by assumption)

open scoped Classical in
theorem wave_re (n : ℤ) (t : ℝ) : (wave (freq n) t).re = cosine n t := by
  simp only [wave,mul_right_comm _ Complex.I,← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re,cosine]

open scoped Classical in
theorem wave_im (n : ℤ) (t : ℝ) : (wave (freq n) t).im = sine n t := by
  simp only [wave,mul_right_comm _ Complex.I,← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_im,sine]

open scoped Classical in
theorem cosine_profile (m : ℤ) (t : ℝ) : realTone (2*m) false t = cosine m t := by
  rw [realTone_cos,cosine,freq]
  push_cast
  congr 1
  ring

open scoped Classical in
theorem carrier (m n : ℤ) (t : ℝ) :
    wave (freq n) t * (cosine m t : ℂ) =
      (wave (freq (n+m)) t + wave (freq (n-m)) t)/2 := by
  rw [← wave_re,Complex.re_eq_add_conj,
    show freq (n+m) = freq n + freq m by simp [freq,mul_add],
    show freq (n-m) = freq n - freq m by simp [freq,mul_sub],
    wave_add,wave_sub,mul_div_assoc',mul_add]

open scoped Classical in
/-- `matched` is given by `if n = m then 1/2 else 0`. -/
def matched (m n : ℤ) : ℝ := if n = m then 1/2 else 0

open scoped Classical in
theorem carrier_int (m n : ℤ) :
    IntegrableOn (fun t => wave (freq n) t * (cosine m t : ℂ)) time :=
  ((wave_continuous _).mul (show Continuous (fun t => (cosine m t : ℂ)) by
    unfold cosine; fun_prop)).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

open scoped Classical in
theorem carrier_mean (hm : 0 < m) (hn : 0 ≤ n) :
    (∫ t in time, wave (freq n) t * (cosine m t : ℂ)) = (matched m n : ℂ) := by
  simp_rw [carrier]
  rw [integral_div]
  unfold time
  rw [integral_add (wave_int _ _ _) (wave_int _ _ _)]
  change (Stationary.gain (freq (n+m)) + Stationary.gain (freq (n-m)))/2 = _
  rw [gain_freq,gain_freq,matched]
  by_cases h : n = m
  · subst n
    simp [show m+m ≠ 0 by omega]
  simp [h,sub_ne_zero.mpr h,show n+m ≠ 0 by omega]

open scoped Classical in
theorem cosine_orthogonal (hm : 0 < m) (hn : 0 ≤ n) :
    (∫ t in time, cosine n t * cosine m t) = matched m n := by
  have h := (integral_re (carrier_int m n)).trans
    (congrArg RCLike.re (carrier_mean hm hn))
  simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,wave_re] using h

open scoped Classical in
theorem sine_orthogonal (hm : 0 < m) (hn : 0 ≤ n) :
    (∫ t in time, sine n t * cosine m t) = 0 := by
  have h := (integral_im (carrier_int m n)).trans
    (congrArg RCLike.im (carrier_mean hm hn))
  simpa only [RCLike.im_to_complex,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,wave_im] using h


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
