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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpectralMode

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Identification of the tapered Fourier coefficients by Fubini
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M)

theorem weight_lags (w : ℝ) (n : ℤ) :
    (weight n w : ℂ) = ∫ t in lags, wave (-w) t * (triangular t • tone n t) := by
  have h := congrArg (starRingEnd ℂ) (taper_lag (w-Real.pi*n))
  rw [Complex.conj_ofReal,← integral_conj] at h
  refine h.symm.trans ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [Complex.real_smul,map_mul,Complex.conj_ofReal,wave_sub,map_mul,wave_conj,
    starRingEnd_self_apply,Complex.real_smul,tone]
  ring

theorem mode_fubini (i j : ι) (n : ℤ) :
    Integrable (Function.uncurry (fun w t =>
      wave (-w) t * (triangular t • tone n t) * P.entry i j w))
      (P.ν.prod (volume.restrict lags)) := by
  have hi : IntegrableOn (fun t => triangular t • tone n t) lags :=
    (show Continuous (fun t => triangular t • tone n t) by
      unfold triangular tone wave
      fun_prop).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hp := Integrable.op_fst_snd (op := fun x y : ℂ => y*x)
    (by unfold Function.uncurry; fun_prop)
    ⟨1,fun x y => by rw [one_mul,norm_mul,mul_comm]⟩ (P.entry_int i j) hi
  simp only [mul_assoc]
  exact hp.bdd_mul
    (show Continuous (fun z : ℝ × ℝ => wave (-z.1) z.2) by
      unfold wave
      fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun _ => (wave_norm _ _).le)

theorem mode_fourier (i j : ι) (n : ℤ) :
    P.mode i j n = ∫ t in lags, tone n t * damped (P.kernel i j) t := by
  simp only [mode,weight_lags,← integral_mul_const]
  rw [integral_integral_swap (P.mode_fubini i j n)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [damped,kernel,← integral_smul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Complex.real_smul]
  ring


end Spectrum
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
