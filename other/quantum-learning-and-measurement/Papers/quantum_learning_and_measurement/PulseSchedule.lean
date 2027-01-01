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

public import Papers.quantum_learning_and_measurement.PulseTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite schedules and their exact reference energies

Each pulse lasts 2T, with the peak at its midpoint. The head of the
list is the last pulse. We keep the same auxiliary level at every switch.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Filter Topology Real Set MeasureTheory Submodule InnerProductSpace
open scoped InnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [InnerProductSpace ℂ E] in
/-- `duration` is given by `(l.length : ℝ) * (2 * T)`. -/
def duration (T : ℝ) (l : SimpleTrain E) : ℝ := (l.length : ℝ) * (2 * T)

omit [InnerProductSpace ℂ E] in
lemma duration_nonneg {T : ℝ} (hT : 0 ≤ T) (l : SimpleTrain E) : 0 ≤ duration T l := by
  unfold duration
  positivity

omit [InnerProductSpace ℂ E] in
lemma duration_cons (T : ℝ) (y : Pole × {v : E // ‖v‖ = 1}) (l : SimpleTrain E) :
    duration T (y :: l) = duration T l + 2 * T := by
  simp [duration, add_mul]

/-- `error` in finite schedules and their exact reference energies. -/
def error (T : ℝ) : SimpleTrain E → ℝ
  | [] => 0
  | (a, _) :: l => error T l + 2 * tailError a.val.im T

omit [InnerProductSpace ℂ E] in
lemma error_limit (l : SimpleTrain E) : Tendsto (fun T => error T l) atTop (𝓝 0) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons y l ih =>
    obtain ⟨a, v⟩ := y
    simpa only [mul_zero, add_zero] using! ih.add ((tailError_limit a.property).const_mul 2)

/-- `finiteEnergy` in finite schedules and their exact reference energies. -/
def finiteEnergy (T : ℝ) : SimpleTrain E → E → ℝ
  | [], _ => 0
  | (a, v) :: l, x =>
    finiteEnergy T l x + 2 * primitive a.val.im T * ‖(ℂ ∙ v.val).starProjection x‖ ^ 2

lemma finiteEnergy_limit [FiniteDimensional ℂ E] (l : SimpleTrain E) (x : E) :
    Tendsto (fun T => finiteEnergy T l x) atTop (𝓝 (energy (expand l) x)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons y l ih =>
    obtain ⟨a, v⟩ := y
    rw [expand_cons, energy_cons, add_comm]
    exact ih.add (((primitive_top a.property).const_mul 2).mul_const _)

lemma finiteEnergy_le [FiniteDimensional ℂ E] (T : ℝ) (l : SimpleTrain E) (x : E) :
    finiteEnergy T l x ≤ energy (expand l) x := by
  induction l with
  | nil => exact le_rfl
  | cons y l ih =>
    obtain ⟨a, v⟩ := y
    rw [expand_cons, energy_cons, finiteEnergy, add_comm]
    have h : primitive a.val.im T ≤ a.val.im :=
      mul_le_of_le_one_right a.property.le (Real.tanh_lt_one _).le
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) (sq_nonneg _)) ih

variable (J : E →ₗᵢ[ℂ] V) (w : V)

/-- `schedule` in finite schedules and their exact reference energies. -/
def schedule (T : ℝ) : SimpleTrain E → ℝ → V →L[ℂ] V
  | [] => fun _ => 0
  | (a, v) :: l =>
    joinAt (duration T l) (schedule T l) (control a (J v) w (duration T l + T))

theorem schedule_skew (T : ℝ) (l : SimpleTrain E) (t : ℝ) (y : V) :
    (⟪y, schedule J w T l t y⟫_ℂ).re = 0 := by
  induction l with
  | nil => simp [schedule]
  | cons s l ih =>
    obtain ⟨a, v⟩ := s
    rw [schedule, joinAt]
    split
    · exact ih
    · exact control_skew _ _ _ _ _ _

theorem schedule_bounded (T : ℝ) (l : SimpleTrain E) (b d : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc b d, ‖schedule J w T l t‖ ≤ C := by
  induction l with
  | nil => exact ⟨0, fun _ _ => by simp [schedule]⟩
  | cons s l ih =>
    obtain ⟨a, v⟩ := s
    obtain ⟨C, hC⟩ := ih
    have hc := control_continuous a (J v) w (duration T l + T)
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn (s := Icc b d))
    refine ⟨max C D, fun t ht => ?_⟩
    rw [schedule, joinAt]
    split
    · exact (hC t ht).trans (le_max_left _ _)
    · exact (hD t ht).trans (le_max_right _ _)

theorem schedule_measurable (T : ℝ) (l : SimpleTrain E) :
    @Measurable _ _ _ (borel (V →L[ℂ] V)) (schedule J w T l) := by
  let _ := borel (V →L[ℂ] V)
  have _ : BorelSpace (V →L[ℂ] V) := ⟨rfl⟩
  induction l with
  | nil => exact measurable_const
  | cons s l ih =>
    obtain ⟨a, v⟩ := s
    exact Measurable.ite measurableSet_Iic ih
      (control_continuous a (J v) w (duration T l + T)).measurable

theorem schedule_reference (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    (T : ℝ) (l : SimpleTrain E) (x : E) (t : ℝ) :
    rankOne ℂ w w (schedule J w T l t (J x)) = schedule J w T l t (J x) := by
  induction l with
  | nil => simp [schedule]
  | cons s l ih =>
    obtain ⟨a, v⟩ := s
    rw [schedule, joinAt]
    split
    · exact ih
    · rw [control_reference J w ho]
      rw [map_smul, map_smul, rankOne_apply]
      simp [inner_self_eq_norm_sq_to_K, hw]

lemma integral_join {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume b c) :
    IntervalIntegrable (joinAt b f g) volume a c ∧
      (∫ t in a..c, joinAt b f g t) = (∫ t in a..b, f t) + (∫ t in b..c, g t) := by
  have hx : EqOn (joinAt b f g) f (uIoc a b) := by
    rw [uIoc_of_le hab]
    exact fun _ ht => joinAt_left _ _ ht.2
  have hy : EqOn (joinAt b f g) g (uIoc b c) := by
    rw [uIoc_of_le hbc]
    exact fun _ ht => ite_eq_right ht.1.not_ge
  have hi := IntervalIntegrable.congr hx.symm hf
  have hj := IntervalIntegrable.congr hy.symm hg
  refine ⟨hi.trans hj, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  exact congrArg₂ (· + ·)
    (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => hx ht))
    (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => hy ht))

theorem schedule_energy (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    {T : ℝ} (hT : 0 ≤ T) (l : SimpleTrain E) (x : E) :
    IntervalIntegrable (fun t => ‖schedule J w T l t (J x)‖ ^ 2) volume 0 (duration T l) ∧
    (∫ t in (0 : ℝ)..duration T l, ‖schedule J w T l t (J x)‖ ^ 2) = finiteEnergy T l x := by
  induction l with
  | nil => simp [duration, finiteEnergy, schedule]
  | cons s l ih =>
    obtain ⟨a, v⟩ := s
    let b := duration T l
    let g := control a (J v) w (b + T)
    have hc : Continuous (fun t => ‖g t (J x)‖ ^ 2) :=
      ((control_continuous _ _ _ _).clm_apply continuous_const).norm.pow 2
    have he := integral_join (duration_nonneg hT l) (show b ≤ b + 2 * T by linarith)
      ih.1 (hc.intervalIntegrable _ _)
    have eq : (fun t => ‖schedule J w T ((a, v) :: l) t (J x)‖ ^ 2) =
        joinAt b (fun t => ‖schedule J w T l t (J x)‖ ^ 2) (fun t => ‖g t (J x)‖ ^ 2) := by
      funext t
      simp only [schedule, joinAt, b, g]
      split <;> rfl
    rw [eq, duration_cons, finiteEnergy]
    refine ⟨he.1, he.2.trans ?_⟩
    exact congrArg₂ (· + ·) ih.2 (truncated_power J w hw ho a v.property x b T)

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
