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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectSignal
public import Papers.quantum_learning_and_measurement.LearnBridgeMatchedComponent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A constant normal field and the zero-frequency spectral atom
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct

open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

open scoped Classical in
theorem dc_admissible (hs : 0 < s) (ha : 0 ≤ a) (hb : a ≤ M) :
    admissible M s (0,a) := by
  exact ⟨ha,by simpa [profile,freq,Real.zero_rpow hs.ne'] using hb⟩

open scoped Classical in
theorem dc_atom (ha : 0 ≤ a) :
    paired 0 a = ENNReal.ofReal a • Measure.dirac (0 : ℝ) := by
  rw [paired,atoms,Fin.sum_univ_two]
  simp only [freq,Int.cast_zero,mul_zero,neg_zero,ite_self,← add_smul,
    ← ENNReal.ofReal_add (div_nonneg ha zero_le_two) (div_nonneg ha zero_le_two),add_halves]

open scoped Classical in
theorem dc_sample (v : ℝ≥0) (z : Seed) (t : ℝ) :
    sample (0,v) z t = scalar v z := by
  simp [sample,waveAt_eq,scalar]

open scoped Classical in
theorem dc_law (v : ℝ≥0) (t : ℝ) :
    seeds.map (fun z => sample (0,v) z t) = field v := by
  simp only [dc_sample,scalar_map]

variable (i : ι) (h : admissible M s (0, b))

open scoped Classical in
theorem dc_spectrum :
    (spike i h).ν = ENNReal.ofReal b • Measure.dirac (0 : ℝ) ∧ Moment (spike i h) s :=
  ⟨dc_atom h.1,spike_moment i h⟩

open scoped Classical in
theorem dc_kernel (t : ℝ) :
    (spike i h).kernel i i t = (b : ℂ) := by
  simp [paired_kernel,freq]

open scoped Classical in
theorem dc_projection (t : ℝ) :
    inner ℂ ((spike i h).field i t) ((spike i h).component 0 (i,false)) = (b : ℂ) := by
  let P := spike i h
  rw [Spectrum.component,← integral_inner (P.component_int 0 (i,false))]
  simp [P,Spectrum.field_pair,dc_kernel,realTone_cos,
    time,Measure.real,Real.volume_Ico]

open scoped Classical in
theorem dc_energy :
    ‖(spike i h).component 0 (i,false)‖^2 = b := by
  let P := spike i h
  have he : inner ℂ (P.component 0 (i,false)) (P.component 0 (i,false)) = (b : ℂ) := by
    conv_lhs => arg 3; unfold Spectrum.component
    rw [← integral_inner (P.component_int 0 (i,false))]
    simp only [inner_smul_right,realTone_cos,Int.cast_zero,mul_zero,zero_mul,
      Real.cos_zero,Complex.ofReal_one,one_mul]
    have he (t : ℝ) : inner ℂ (P.component 0 (i,false)) (P.field i t) = (b : ℂ) := by
      rw [← inner_conj_symm,dc_projection i h t,Complex.conj_ofReal]
    simp [he,time,Measure.real,Real.volume_Ico]
  rw [inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he


end QuantumLearning.Stationary.Info.Direct
end

end Papers.quantum_learning_and_measurement
