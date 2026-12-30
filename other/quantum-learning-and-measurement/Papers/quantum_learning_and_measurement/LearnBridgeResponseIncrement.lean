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

public import Papers.quantum_learning_and_measurement.LearnBridgeDriven

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Perturbation bound uniform in the interrogation and its dimension
-/

open MeasureTheory Set Filter
open scoped ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F Y Z R : ℝ → Op H} {a b r t x y : ℝ}

theorem Generator.sol_continuous (h : Generator F a) (x r : ℝ) :
    ContinuousOn (sol F x) (Icc 0 r) :=
  (h.pulsed x).evolution r

theorem Generator.shift_continuous (h : Generator F a) (x r : ℝ) :
    ContinuousOn (shift F x) (Icc 0 r) :=
  (h.sol_continuous x r).sub continuousOn_const

omit [CompleteSpace H] in
theorem term_continuous (h : ContinuousOn Z (Icc 0 r)) (v : H) :
    ContinuousOn (fun t => ‖Z t v‖) (Icc 0 r) :=
  (h.clm_apply continuousOn_const).norm

variable [FiniteDimensional ℂ H]

theorem Generator.increment (h : Generator F a) (hs : Skew F)
    (hy : 0 ≤ y) (hx : x ≤ y) (hr : 0 ≤ r) (v : H) :
    ‖changeTail F x y r v‖ ≤
      (y-x) * ∫ t in Ico 0 r, a * (‖shift F x t v‖ + y * ‖lead F t v‖) := by
  refine ((h.pulsed y).forced_norm (hs.pulse y) hr (h.change_integrable x y r)
    (h.change_continuous x y r) (fun t ht => h.change_eq x y ht.1) v).trans ?_
  rw [← integral_const_mul]
  have hm : ContinuousOn (fun t => (y-x)*(a*(‖shift F x t v‖ + y*‖lead F t v‖)))
      (Icc 0 r) := continuousOn_const.mul (continuousOn_const.mul
    ((term_continuous (h.shift_continuous x r) v).add
      (continuousOn_const.mul (term_continuous h.lead_continuous.continuousOn v))))
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hm.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [change_algebra,smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hx)]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hx)
  change ‖F t (shift F x t v + y • lead F t v)‖ ≤ _
  refine ((F t).le_of_opNorm_le (h.limited _) _).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy])

theorem Generator.remainder (h : Generator F a) (hs : Skew F)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (v : H) :
    ‖shift F x r v - x • lead F r v‖ ≤ x^2*a * ∫ t in Ico 0 r, ‖lead F t v‖ := by
  have hu := h.increment hs hx hx hr v
  have hu' (t) (ht : 0 ≤ t) : shift F 0 t = 0 := sub_eq_zero.mpr (h.sol_zero ht)
  have he : (∫ t in Ico 0 r, a * (‖shift F 0 t v‖ + x * ‖lead F t v‖)) =
      a * (x * ∫ t in Ico 0 r, ‖lead F t v‖) := by
    rw [← integral_const_mul,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ico fun t ht => by simp [hu' t ht.1]
  rw [changeTail,h.sol_zero hr,sub_zero,he] at hu
  refine hu.trans_eq ?_
  ring

theorem Generator.shift_bound (h : Generator F a) (hs : Skew F)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (v : H) :
    ‖shift F x r v‖ ≤ x * ‖lead F r v‖ + x^2*a * ∫ t in Ico 0 r, ‖lead F t v‖ := by
  refine (norm_le_norm_sub_add _ (x • lead F r v)).trans ?_
  rw [add_comm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx]
  exact add_le_add le_rfl (h.remainder hs hx hr v)

theorem Generator.difference (h : Generator F a) (hs : Skew F)
    (hy : 0 ≤ y) (hx : x ≤ y) (hr : 0 ≤ r) (v : H) :
    ‖sol F y r v - sol F x r v‖ ≤ (y-x) *
      (‖lead F r v‖ + ∫ t in Ico 0 r, a * (‖shift F x t v‖ + y * ‖lead F t v‖)) := by
  refine (norm_le_norm_sub_add _ ((y-x) • lead F r v)).trans ?_
  rw [add_comm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx),mul_add (y-x)]
  exact add_le_add le_rfl (h.increment hs hy hx hr v)


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
