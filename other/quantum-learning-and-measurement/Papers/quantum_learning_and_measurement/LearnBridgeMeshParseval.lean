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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshError
public import Papers.quantum_learning_and_measurement.LearnBridgeModeFourier
public import Papers.quantum_learning_and_measurement.LearnBridgeWindowResidual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Parseval converts uniform lag error into square-summable mode error
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum

variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

open Dual.Window

open scoped Classical in
theorem energy_control {F : ℝ → ℂ} (hf : Bounded F)
    (hc : ∀ t ∈ lags, ‖F t‖ ≤ δ) :
    Dual.Window.energy F ≤ δ^2 := by
  let : IsFiniteMeasure (volume.restrict lags) := by unfold lags; infer_instance
  refine (mul_le_mul_of_nonneg_left (integral_mono_ae hf.square
    (integrable_const (δ^2)) ?_) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_le_pow_left₀ (norm_nonneg _) (hc t ht) _
  rw [setIntegral_const,smul_eq_mul,lags,Real.volume_real_Ioc]
  norm_num
  linarith

open scoped Classical in
theorem bounded (P : Spectrum ι M) (i j : ι) : Bounded (P.kernel i j) :=
  ⟨(P.kernel_continuous i j).measurable,M,fun t _ => P.kernel_bound _ _ t⟩

open scoped Classical in
theorem mode_frequency (P : Spectrum ι M) (i j : ι) (n : ℤ) :
    P.mode i j n = 2 * frequency (damped (P.kernel i j)) (-n) := by
  rw [P.mode_fourier,frequency,neg_neg,Complex.real_smul]
  push_cast
  ring

open scoped Classical in
theorem difference (P Q : Spectrum ι M) (i j : ι) (n : ℤ) :
    P.mode i j n - Q.mode i j n =
      2 * frequency (damped (P.kernel i j - Q.kernel i j)) (-n) := by
  have he : damped (P.kernel i j - Q.kernel i j) =
      damped (P.kernel i j) - damped (Q.kernel i j) := by
    funext x
    simp only [Pi.sub_apply,damped,smul_sub]
  rw [he,frequency_sub (bounded P i j).damped (bounded Q i j).damped,
    mode_frequency P,mode_frequency Q,mul_sub]

open scoped Classical in
theorem parse (i j : ι) (hc : ∀ t, |t| ≤ 1 → ‖P.kernel i j t - Q.kernel i j t‖ ≤ δ)
    (S : Finset ℤ) :
    ∑ n ∈ S, ‖P.mode i j n - Q.mode i j n‖^2 ≤ (2*δ)^2 := by
  let F := P.kernel i j - Q.kernel i j
  have hf : Bounded F := (bounded P i j).sub (bounded Q i j)
  have hl := energy_control hf (δ := δ) fun t ht => hc t (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  have hn : 0 ≤ Dual.Window.energy (residual (damped F) (S.image Neg.neg)) :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  rw [residual_energy hf.damped] at hn
  have hs := sub_nonneg.mp hn
  rw [sum_image (fun _ _ _ _ he => neg_injective he)] at hs
  simp only [difference,norm_mul,Complex.norm_ofNat,mul_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.trans ((damped_energy hf).trans hl)) (sq_nonneg _)


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
