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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineBessel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite vector integral bounds in squared norm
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

theorem joint_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f : I → Y → ℝ} {g : Y → ℝ}
    (hi : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (h : ∀ᵐ t ∂μ, √(∑ i, f i t ^ 2) ≤ g t) :
    ∑ i, (∫ t, f i t ∂μ)^2 ≤ (∫ t, g t ∂μ)^2 := by
  let v := fun i => ∫ t, f i t ∂μ
  let c := √(∑ i, v i^2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have he : c^2 = ∑ i, v i^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have h₁ : c^2 ≤ c * (∫ t, g t ∂μ) := by
    rw [he,← integral_const_mul]
    have e (i) : v i^2 = ∫ t, v i * f i t ∂μ := by rw [sq,integral_const_mul]
    simp_rw [e]
    rw [← integral_finsetSum _ fun i _ => (hi i).const_mul (v i)]
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => (hi i).const_mul (v i))
      (hg.const_mul c) ?_
    filter_upwards [h] with t ht
    exact (Real.sum_mul_le_sqrt_mul_sqrt univ v (fun i => f i t)).trans
      (mul_le_mul_of_nonneg_left ht hc)
  change ∑ i, v i^2 ≤ _
  rw [← he]
  nlinarith [sq_nonneg (c - ∫ t, g t ∂μ)]

theorem joint_constant {f : I → ℝ → ℝ} {C : ℝ}
    (hi : ∀ i, ContinuousOn (f i) (Set.Icc 0 1))
    (h : ∀ t ∈ time, ∑ i, f i t ^ 2 ≤ C ^ 2) :
    ∑ i, (∫ t in time, f i t)^2 ≤ C^2 := by
  have h₁ : ∀ᵐ t ∂volume.restrict time, √(∑ i, f i t ^ 2) ≤ |C| := by
    filter_upwards [ae_restrict_mem (show MeasurableSet time from measurableSet_Ico)] with t ht
    exact (Real.sqrt_le_sqrt (h t ht)).trans_eq (Real.sqrt_sq_eq_abs _)
  refine (joint_integral (fun i => (hi i).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    (integrableOn_const (by simp [Real.volume_Ico])) h₁).trans_eq ?_
  simp [Measure.real,Real.volume_Ico]

theorem normSum_two {A f g : I → ℝ} (h : ∀ i, 0 ≤ A i)
    (hle : ∀ i, A i ≤ f i + g i) :
    ∑ i, A i ^2 ≤ 2*(∑ i, f i ^2) + 2*(∑ i, g i ^2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => (pow_le_pow_left₀ (h i) (hle i) 2).trans ?_
  nlinarith [sq_nonneg (f i - g i)]

theorem sqrt_integral : (∫ t in time, √t) = 2/3 := by
  simp only [time,Real.sqrt_eq_rpow,integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by norm_num))]
  norm_num

theorem joint_sqrt {f : I → ℝ → ℝ} {C : ℝ}
    (hi : ∀ i, ContinuousOn (f i) (Set.Icc 0 1))
    (h : ∀ t ∈ time, ∑ i, f i t ^ 2 ≤ C ^ 2 * t / 2) :
    ∑ i, (∫ t in time, f i t)^2 ≤ 2*C^2/9 := by
  have h₁ : ∀ᵐ t ∂volume.restrict time, √(∑ i, f i t ^ 2) ≤ √(C^2/2) * √t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet time from measurableSet_Ico)] with t ht
    refine (Real.sqrt_le_sqrt (h t ht)).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity),div_mul_eq_mul_div]
  have hc : Continuous (fun t => √(C^2/2) * √t) := by fun_prop
  refine (joint_integral (fun i => (hi i).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    (hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) h₁).trans_eq ?_
  have hi' := sqrt_integral
  unfold time at hi'
  rw [integral_const_mul,hi',mul_pow,Real.sq_sqrt (by positivity)]
  ring


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
