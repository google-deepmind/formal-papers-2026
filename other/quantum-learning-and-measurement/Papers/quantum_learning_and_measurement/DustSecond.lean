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

public import Papers.quantum_learning_and_measurement.DustTransport
public import Papers.quantum_learning_and_measurement.DustKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform error through the second tidal response
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


/-- `twice` is given by `evolve E (shear E)`. -/
def twice (E : ℝ → ℂ) := evolve E (shear E)
/-- `secondPoint` is given by `(1 + twice earth finish)*z + pull (shear earth finish) z`. -/
def secondPoint (z : ℂ) := (1 + twice earth finish)*z + pull (shear earth finish) z

theorem twice_apply (E : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    evolve E (fun s => pull (shear E s) z) t = twice E t * z := by
  simp only [twice,evolve,forcing,pull,shear,Complex.real_smul,map_mul,starRingEnd_self_apply,
    ← mul_assoc]
  rw [intervalIntegral.integral_mul_const]

theorem shear_cont {E : ℝ → ℂ} (h : Continuous E) : Continuous (shear E) :=
  continuous_iff_continuousAt.mpr fun t => (shear_deriv h t).continuousAt

theorem twice_bound : ‖twice earth finish‖ ≤ 1/10^64 := by
  have h : ∀ s ∈ Icc 0 finish, ‖shear earth s‖ ≤ finish^2*amplitude := by
    intro s hs
    refine (shear_ceiling hs.1 (fun t ht => earth_bound (Icc_subset_Icc_right hs.2 ht))).trans ?_
    have he := pow_le_pow_left₀ hs.1 hs.2 2
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg s]) earth_small.bound
  have ht := right_mem_Icc.mpr duration_pos.le
  refine (evolve_bound earth_small.bound (by norm_num [finish,amplitude])
    earth_small.size h ht).trans_eq ?_
  norm_num [finish,amplitude]

theorem second_error (z : ℂ) : ‖endpoint z-secondPoint z‖ ≤ 2/10^96*‖z‖ := by
  let w := fun _ : ℝ => z
  let u := fun s => pull (shear earth s) z
  have hw : ContinuousOn w (Icc 0 finish) := continuousOn_const
  have hu : ContinuousOn u (Icc 0 finish) := by
    have he := shear_cont earth_continuous
    unfold u pull
    fun_prop
  obtain ⟨h,hx,hv⟩ := motion z
  have hc := path_continuous h
  have ht := right_mem_Icc.mpr duration_pos.le
  have hd : ∀ s ∈ Icc 0 finish, ‖(track z-w) s - u s‖ ≤ errorFraction*‖z‖ :=
    fun _ hs => earth_small.first_error earth_half h hx hv hs
  have hd' := evolve_distance earth_small.bound
    (mul_nonneg (by norm_num [errorFraction,finish,amplitude]) (norm_nonneg _))
    earth_continuous earth_small.size (hc.sub hw) hu hd ht
  rw [← evolve_sub earth_continuous hc hw ht] at hd'
  unfold w u at hd'
  rw [evolve_constant,twice_apply] at hd'
  rw [endpoint,motion_eq h earth_continuous hx hv ht,secondPoint]
  convert hd' using 1
  · congr 1
    ring
  · rw [fraction_value]
    norm_num [finish,amplitude]
    ring

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
