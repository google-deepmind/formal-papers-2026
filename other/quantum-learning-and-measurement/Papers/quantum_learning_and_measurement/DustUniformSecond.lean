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

public import Papers.quantum_learning_and_measurement.DustUniformTransfer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quadratic expansion and a uniform cubic bound
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

/-- `secondPoint` is given by `(1 + twice p.E p.T)*z + pull (shear p.E p.T) z`. -/
def secondPoint (z : ℂ) := (1 + twice p.E p.T)*z + pull (shear p.E p.T) z

theorem twice_bound : ‖twice p.E p.T‖ ≤ p.ξ^2 := by
  have h : ∀ s ∈ Icc 0 p.T, ‖shear p.E s‖ ≤ p.T^2*p.A := by
    intro s hs
    refine (shear_ceiling hs.1 (fun t ht => p.ok.size _ (Icc_subset_Icc_right hs.2 ht))).trans ?_
    have he := pow_le_pow_left₀ hs.1 hs.2 2
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg s]) p.ok.bound
  have ht := right_mem_Icc.mpr p.ok.duration
  refine (evolve_bound p.ok.bound p.nonneg
    p.ok.size h ht).trans_eq ?_
  unfold ξ
  ring

theorem second_error (z : ℂ) : ‖p.endpoint z-p.secondPoint z‖ ≤ 2*p.ξ^3*‖z‖ := by
  let w := fun _ : ℝ => z
  let u := fun s => pull (shear p.E s) z
  have hw : ContinuousOn w (Icc 0 p.T) := continuousOn_const
  have hu : ContinuousOn u (Icc 0 p.T) := by
    have he := shear_cont p.ok.field
    unfold u pull
    fun_prop
  obtain ⟨h,hx,hv⟩ := p.motion z
  have hc := path_continuous h
  have ht := right_mem_Icc.mpr p.ok.duration
  have hd : ∀ s ∈ Icc 0 p.T, ‖(p.track z-w) s - u s‖ ≤ 2*p.ξ^2*‖z‖ :=
    fun _ hs => p.ok.first_error p.half h hx hv hs
  have hd' := evolve_distance p.ok.bound
    (mul_nonneg (by positivity) (norm_nonneg _))
    p.ok.field p.ok.size (hc.sub hw) hu hd ht
  rw [← evolve_sub p.ok.field hc hw ht] at hd'
  unfold w u at hd'
  rw [evolve_constant,twice_apply] at hd'
  rw [endpoint,motion_eq h p.ok.field hx hv ht,secondPoint]
  convert hd' using 1
  · congr 1
    ring
  · unfold ξ
    ring
end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
