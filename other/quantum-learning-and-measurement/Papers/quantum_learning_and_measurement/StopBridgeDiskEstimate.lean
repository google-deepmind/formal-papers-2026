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

public import Papers.quantum_learning_and_measurement.StopBridgeShrinkLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

theorem Disk.log_slope (hf : Disk f) :
    HasDerivAt (fun r : ℝ => log ‖f r‖) (deriv f 1).re 1 := by
  have ha := Complex.hasDerivAt_log (z:=f 1) (by rw [hf.anchor]; exact Complex.one_mem_slitPlane)
  have hh : HasDerivAt (Complex.log ∘ f) (deriv f 1) ((1:ℝ):ℂ) := by
    rw [Complex.ofReal_one]
    simpa only [hf.anchor,inv_one,one_mul] using ha.comp _ hf.smooth.hasDerivAt
  simpa only [Function.comp_apply,Complex.log_re] using hh.real_of_complex

theorem Disk.zero_slope (hf : Disk f) :
    HasDerivAt (fun r : ℝ => offset (f r)) 0 1 := by
  have hh : HasDerivAt (fun z : ℂ => f z - 1) (deriv f 1) ((1:ℝ):ℂ) := by
    rw [Complex.ofReal_one]
    exact hf.smooth.hasDerivAt.sub_const _
  have h := hh.real_of_complex.sub hf.log_slope
  rwa [sub_self] at h

theorem Disk.correction_limit (hf : Disk f) : Tendsto (correction f) (𝓝[<] 1) (𝓝 0) := by
  have hh := hf.zero_slope.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)
  have ht := hh.const_mul (-2)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards with r
  rw [slope_def_field,Complex.ofReal_one,hf.anchor,show offset 1 = 0 by simp [offset],
    sub_zero,correction,← neg_sub r 1,div_neg]
  ring

theorem Disk.rescale (hf : Disk f) (hr : band r) :
    approached (dev f) r ≤ ENNReal.ofReal ((1+r)/(2*r)) * weighted (dev f) := by
  have hh := scaled_radial (L:=dev f) hr (fun t ht => by
    simp [dev,residual,at_anchor ht,hf.anchor])
  have hp := hr.1
  refine le_trans ?_ (mul_le_mul' le_rfl hh)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    show ((1+r)/(2*r)) * (2*r/(1+r)) = 1 by field_simp,ENNReal.ofReal_one,one_mul]

theorem inverse_scale :
    Tendsto (fun r : ℝ => (1+r)/(2*r)) (𝓝[<] 1) (𝓝 1) := by
  have ht : ContinuousAt (fun r : ℝ => (1+r)/(2*r)) 1 := by fun_prop (disch:=norm_num)
  simpa [show (1:ℝ)+1=2 from by norm_num] using
    (ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1)))

theorem Disk.inequality (hf : Disk f) : weighted (loss f) ≤ weighted (dev f) := by
  have hh := ENNReal.Tendsto.mul_const (b:=weighted (dev f))
    (ENNReal.tendsto_ofReal inverse_scale) (Or.inl (by simp))
  have hl := hh.add (ENNReal.tendsto_ofReal hf.correction_limit)
  rw [ENNReal.ofReal_zero,ENNReal.ofReal_one,one_mul,add_zero] at hl
  refine (weighted_fatou hf.loss_continuous.measurable.aemeasurable).trans
    ((liminf_le_liminf ?_).trans_eq hl.liminf_eq)
  have hn : f 1 ≠ 0 := by rw [hf.anchor];exact one_ne_zero
  filter_upwards [band_eventual,radial_tendsto.eventually
    (hf.smooth.continuousAt.eventually_ne hn)] with r hr hz
  refine (hf.mean hr hz).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl))
  rw [← error_approach hf.continuous hr]
  exact hf.rescale hr

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
