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

public import Papers.quantum_learning_and_measurement.LearnBridgeIntegralEvolution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Variation of constants, in operator form, for a finite controlled space
-/

open MeasureTheory Set Filter
open scoped ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F Y Z R : ℝ → Op H} {a b r t x y : ℝ}

omit [CompleteSpace H] in
theorem times_integrable (hy : IntegrableOn Y (Ico 0 r))
    (hz : ContinuousOn Z (Icc 0 r)) :
    IntegrableOn (fun t => Y t * Z t) (Ico 0 r) := by
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  exact hy.mul_bdd (hz.integrableOn_Icc.mono_set Ico_subset_Icc_self).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ico).mono fun t ht => hc _ (Ico_subset_Icc_self ht))

omit [CompleteSpace H] in
theorem times_left_integrable (hy : IntegrableOn Y (Ico 0 r))
    (hz : ContinuousOn Z (Icc 0 r)) :
    IntegrableOn (fun t => Z t * Y t) (Ico 0 r) := by
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  exact hy.bdd_mul (hz.integrableOn_Icc.mono_set Ico_subset_Icc_self).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ico).mono fun t ht => hc _ (Ico_subset_Icc_self ht))

theorem Generator.variation (h : Generator F a) (hs : Skew F)
    (hr : 0 ≤ r) (hy : IntegrableOn Y (Ico 0 r)) (hz : ContinuousOn Z (Icc 0 r))
    (he : ∀ t ∈ Icc 0 r, (∫ s in Ico 0 t, Y s) = Z t) :
    star (evolve F 0 r) * Z r =
      ∫ t in Ico 0 r, star (evolve F 0 t) * (Y t - F t * Z t) := by
  let U := evolve F 0
  let D := fun t => star (F t * U t)
  have hi : IntegrableOn D (Ico 0 r) := (dagger (E := H)).integrable_comp (h.drive r)
  have hd (t) (ht : 0 ≤ t) : (∫ s in Ico 0 t, D s) = star (U t) - 1 := by
    unfold D U
    rw [← star_integral (h.drive t),h.integral_eq ht,star_sub,star_one]
  have h₁ :
      (∫ t in Ico 0 r, D t * ∫ s in Ico 0 t, Y s) = ∫ t in Ico 0 r, D t * Z t :=
    setIntegral_congr_fun measurableSet_Ico fun t ht =>
      congrArg (D t * ·) (he t (Ico_subset_Icc_self ht))
  have h₂ :
      (∫ t in Ico 0 r, (∫ s in Ico 0 t, D s) * Y t) =
        ∫ t in Ico 0 r, (star (U t) - 1) * Y t :=
    setIntegral_congr_fun measurableSet_Ico fun t ht => by rw [hd _ ht.1]
  have h₃ := product_rule hi hy
  rw [hd _ hr,he r ⟨hr,le_rfl⟩,h₁,h₂,sub_mul,one_mul] at h₃
  rw [sub_eq_iff_eq_add] at h₃
  have hu : ContinuousOn (fun t => star (U t) - 1) (Icc 0 r) :=
    (h.evolution r).star.sub continuousOn_const
  rw [h₃,← integral_add (times_integrable hi hz) (times_left_integrable hy hu),
    ← he r ⟨hr,le_rfl⟩,← integral_add
      (f := fun t => D t * Z t + (star (U t) - 1) * Y t)
      ((times_integrable hi hz).add (times_left_integrable hy hu)) hy]
  refine setIntegral_congr_fun measurableSet_Ico fun t _ => ?_
  simp only [D,U,star_mul,hs t,mul_neg,neg_mul,sub_mul,one_mul,mul_sub,mul_assoc]
  abel

theorem Generator.forced_norm [FiniteDimensional ℂ H]
    (h : Generator F a) (hs : Skew F) (hr : 0 ≤ r)
    (hy : IntegrableOn Y (Ico 0 r)) (hz : ContinuousOn Z (Icc 0 r))
    (he : ∀ t ∈ Icc 0 r, (∫ s in Ico 0 t, Y s) = Z t) (v : H) :
    ‖Z r v‖ ≤ ∫ t in Ico 0 r, ‖(Y t - F t * Z t) v‖ := by
  have hi := times_left_integrable (hy.sub (h.timesOn hz)) (h.evolution r).star
  rw [← h.adjoint_isometry hs hr]
  change ‖(star (evolve F 0 r) * Z r) v‖ ≤ _
  rw [h.variation hs hr hy hz he]
  have ht := (ContinuousLinearMap.apply ℂ H v).integral_comp_comm hi
  change (∫ t in Ico 0 r, star (evolve F 0 t) ((Y t - F t * Z t) v)) =
    (∫ t in Ico 0 r, star (evolve F 0 t) * (Y t - F t * Z t)) v at ht
  rw [← ht]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact setIntegral_congr_fun measurableSet_Ico fun t ht => h.adjoint_isometry hs ht.1 _


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
