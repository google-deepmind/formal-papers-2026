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

public import Papers.quantum_learning_and_measurement.LearnBridgeIntertwine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The operator integral equation for measurable bounded controls
-/

open MeasureTheory Set Filter
open scoped ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F Y Z R : ℝ → Op H} {a b r t x y : ℝ}

omit [CompleteSpace H] in
theorem Generator.uniform (h : Generator F a) (ht : t ∈ Icc 0 r) (n : ℕ) :
    ‖iter F 0 n t‖ ≤ bound (a*r) n := by
  have hh := h.estimate ContinuousLinearMap.norm_id_le ht.1 n
  rw [sub_zero] at hh
  exact hh.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg h.nonneg ht.1)
      (mul_le_mul_of_nonneg_left ht.2 h.nonneg) n) (Nat.cast_nonneg _))

theorem Generator.evolution (h : Generator F a) (r : ℝ) :
    ContinuousOn (evolve F 0) (Icc 0 r) := by
  have hu := tendstoUniformlyOn_tsum (f := iter F 0) (bound_sum (a*r)).summable
    (s := Icc 0 r) (fun n t ht => h.uniform ht n)
  exact (hu.continuousOn (Eventually.frequently (Eventually.of_forall fun _ =>
    (continuous_finsetSum _ (fun i _ => h.iter_continuous 0 i)).continuousOn))).congr
    (fun t ht => (evolve_sum h ht.1).tsum_eq.symm)

omit [CompleteSpace H] in
theorem Generator.timesOn (h : Generator F a)
    (hy : ContinuousOn Y (Icc 0 r)) :
    IntegrableOn (fun s => F s * Y s) (Ico 0 r) :=
  (hy.integrableOn_Icc.mono_set Ico_subset_Icc_self).bdd_mul
    h.measurable.aestronglyMeasurable (Eventually.of_forall h.limited)

theorem Generator.drive (h : Generator F a) (r : ℝ) :
    IntegrableOn (fun s => F s * evolve F 0 s) (Ico 0 r) := h.timesOn (h.evolution r)

theorem Generator.integral_eq (h : Generator F a) (hr : 0 ≤ r) :
    (∫ s in Ico 0 r, F s * evolve F 0 s) = evolve F 0 r - 1 := by
  have hh := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ico 0 r))
    (F := fun n s => F s * iter F 0 n s) (f := fun s => F s * evolve F 0 s)
    (fun n _ => a * bound (a*r) n)
    (fun n => (h.integrable 0 r n).aestronglyMeasurable)
    (fun n => (ae_restrict_mem measurableSet_Ico).mono fun t ht =>
      (norm_mul_le _ _).trans (mul_le_mul (h.limited t)
        (h.uniform (r:=r) (Ico_subset_Icc_self ht) n) (norm_nonneg _) h.nonneg))
    (Eventually.of_forall fun _ => (bound_sum (a*r)).summable.mul_left a)
    (integrableOn_const (s := Ico 0 r) (μ := volume) (C := ∑' n, a * bound (a*r) n) (by simp
        [Real.volume_Ico]))
    ((ae_restrict_mem measurableSet_Ico).mono fun t ht => (evolve_sum h ht.1).mul_left (F t))
  change HasSum (fun n => iter F 0 (n+1) r) (∫ s in Ico 0 r, F s * evolve F 0 s) at hh
  have hk := (hasSum_nat_add_iff' (f := fun n => iter F 0 n r) 1).mpr (evolve_sum h hr)
  rw [Finset.sum_range_one,iter_zero] at hk
  exact hh.unique hk

theorem Generator.left_inverse (h : Generator F a) (hs : Skew F) (ht : 0 ≤ t) :
    star (evolve F 0 t) * evolve F 0 t = 1 :=
  norm_preserving h hs ht 1 (by simp)

theorem Generator.evolve_norm (h : Generator F a) (hs : Skew F) (ht : 0 ≤ t) :
    ‖evolve F 0 t‖ ≤ 1 :=
  iso_le (h.left_inverse hs ht)

theorem Generator.isometry (h : Generator F a) (hs : Skew F) (ht : 0 ≤ t) (v : H) :
    ‖evolve F 0 t v‖ = ‖v‖ := by
  have hh : inner ℂ (evolve F 0 t v) (evolve F 0 t v) = inner ℂ v v := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun L : Op H => inner ℂ v (L v)) (h.left_inverse hs ht)
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  have he : ‖evolve F 0 t v‖^2 = ‖v‖^2 := by exact_mod_cast hh
  nlinarith [norm_nonneg (evolve F 0 t v),norm_nonneg v]

theorem Generator.adjoint_isometry [FiniteDimensional ℂ H] (h : Generator F a)
    (hs : Skew F) (ht : 0 ≤ t) (v : H) :
    ‖star (evolve F 0 t) v‖ = ‖v‖ := by
  let U := evolve F 0 t
  have hin : Function.Injective U.toLinearMap := by
    apply Function.LeftInverse.injective (g := (star U : Op H))
    exact fun w => congrArg (fun L : Op H => L w) (h.left_inverse hs ht)
  obtain ⟨w,rfl⟩ := LinearMap.surjective_of_injective hin v
  change ‖(star U * U) w‖ = ‖U w‖
  rw [show star U * U = 1 from h.left_inverse hs ht]
  exact (h.isometry hs ht _).symm


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
