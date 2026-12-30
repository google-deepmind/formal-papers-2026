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

public import Papers.quantum_learning_and_measurement.PulseSchedule
public import Papers.quantum_learning_and_measurement.BandMeasurement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From the explicit pulse schedules to the physical detector model

The differential equations are solved for every complex parameter and a
fixed initial condition. On the physical axis the comparison with the ideal
pulses is uniform in frequency. The reference path is constant.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Filter Topology Real Set MeasureTheory Submodule InnerProductSpace
open scoped InnerProductSpace
open QuantumLearning.Band (Dynamics edge)

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma run_unit [FiniteDimensional ℂ E] (l : Train E) (ξ : ℝ) {x : E} (hx : ‖x‖ = 1) :
    ‖run l ξ x‖ = 1 := by
  have h := congrArg Complex.re (run_inner l ξ x x)
  have he : ‖run l ξ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) x]
    exact h
  nlinarith [norm_nonneg (run l ξ x)]

lemma generator_join (A B : ℝ → V →L[ℂ] V) (b : ℝ) (w : V) (z : ℂ) :
    generator (joinAt b A B) w z = joinAt b (generator A w z) (generator B w z) := by
  funext t
  simp only [generator, joinAt]
  split <;> rfl

variable (J : E →ₗᵢ[ℂ] V) (w : V)

/-- The coupling direction w is fixed for the entire exposure. -/
def experiment (hw : ‖w‖ = 1) {T : ℝ} (hT : 0 ≤ T) (l : SimpleTrain E) : Dynamics V where
  T := duration T l
  T0 := duration_nonneg hT l
  K := schedule J w T l
  G := fun _ => rankOne ℂ w w
  A := fun _ => rankOne ℂ w w
  M := ‖rankOne ℂ w w‖
  M0 := norm_nonneg _
  coeff := by
    refine Eventually.of_forall fun t => ⟨le_rfl, schedule_skew J w T l t, fun y => ?_⟩
    rw [auxiliary_inner, rankOne_apply, norm_smul, hw, mul_one, Complex.normSq_eq_norm_sq]

/-- `omitted` is given by `schedule J w T l t (J x)`. -/
def omitted (T : ℝ) (l : SimpleTrain E) (x : E) (t : ℝ) : V := schedule J w T l t (J x)

theorem experiment_reference (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    {T : ℝ} (hT : 0 ≤ T) (l : SimpleTrain E) {x : E} (hx : ‖x‖ = 1) :
    (experiment J w hw hT l).Reference (fun _ => J x) (omitted J w T l x) (J x) := by
  refine ⟨rfl, fun _ _ => (J.norm_map x).trans hx, ?_,
    (schedule_energy J w hw ho hT l x).1, ?_⟩
  · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
    exact LipschitzOnWith.of_dist_le_mul (by intros; simp)
  · refine Eventually.of_forall fun t => ?_
    have hz : rankOne ℂ w w (J x) = 0 := by rw [rankOne_apply, ho, zero_smul]
    refine ⟨hz, hz, 0, hasDerivAt_const t _, fun y => ?_⟩
    change ⟪y, omitted J w T l x t - 0⟫_ℂ =
      ⟪rankOne ℂ w w y, omitted J w T l x t⟫_ℂ
    have he (u v : V) : ⟪rankOne ℂ w w u, v⟫_ℂ = ⟪u, rankOne ℂ w w v⟫_ℂ := by
      rw [rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right,
        inner_conj_symm, mul_comm]
    rw [sub_zero, he, omitted, schedule_reference J w hw ho]

theorem experiment_cost (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    {T : ℝ} (hT : 0 ≤ T) (l : SimpleTrain E) (x : E) :
    (experiment J w hw hT l).cost (omitted J w T l x) = finiteEnergy T l x :=
  (schedule_energy J w hw ho hT l x).2

variable [FiniteDimensional ℂ E] [CompleteSpace V]

/-- Solve one additional finite pulse after the incoming path. This helper
keeps the complex-parameter solution independent of any real-axis estimate. -/
lemma append_path {A B : ℝ → V →L[ℂ] V} {b d : ℝ} (hb : 0 ≤ b) (hd : b ≤ d)
    (hB : Continuous B) (z : ℂ) {f : ℝ → V}
    (hf : PathOn (generator A w z) 0 b f) :
    ∃ g : ℝ → V, g b = f b ∧ PathOn (generator B w z) b d g ∧
      PathOn (generator (joinAt b A B) w z) 0 d (joinAt b f g) := by
  obtain ⟨g, hg, hg'⟩ := linear_path_exists (generator_continuous hB w z) hd (f b)
  rw [generator_join]
  exact ⟨g, hg, hg', hf.join hg' hb hd hg.symm⟩

theorem schedule_path (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    {T : ℝ} (hT : 0 ≤ T) (l : SimpleTrain E) {x : E} (hx : ‖x‖ = 1) :
    ∃ ψ : ℂ → ℝ → V, (∀ z, ψ z 0 = J x) ∧
      (∀ z, PathOn (generator (schedule J w T l) w z) 0 (duration T l) (ψ z)) ∧
      ∀ ξ : ℝ, ‖ψ (edge ξ) (duration T l) - J (run (expand l) ξ x)‖ ≤ error T l := by
  induction l with
  | nil =>
    refine ⟨fun _ _ => J x, fun _ => rfl, fun z => ?_, fun ξ => ?_⟩
    · apply PathOn.of_deriv (generator_continuous (by rw [schedule]; exact continuous_const) w z)
      intro t
      rw [generator_apply, ho]
      simpa [schedule] using hasDerivAt_const t (J x)
    · simp [expand, run, error]
  | cons s l ih =>
    obtain ⟨a, v⟩ := s
    obtain ⟨ψ, hψ, hp, he⟩ := ih
    let b := duration T l
    have hb := duration_nonneg hT l
    have hd : b ≤ b + 2 * T := by linarith
    choose g hg hg' hjoin using fun z => append_path w hb hd
      (control_continuous a (J v) w (b + T)) z (hp z)
    refine ⟨fun z => joinAt b (ψ z) (g z), fun z => ?_, fun z => ?_, fun ξ => ?_⟩
    · exact (joinAt_left _ _ hb).trans (hψ z)
    · rw [duration_cons, schedule]
      exact hjoin z
    · have hh := truncated_error J w hw ho a v.property (run_unit (expand l) ξ hx)
        ξ b T hT (hg' (edge ξ))
      rw [hg] at hh
      dsimp only
      rw [duration_cons, joinAt_right (hg (edge ξ)).symm hd, expand_cons, run, error]
      exact hh.trans (add_le_add (he ξ) le_rfl)

/-- Every ideal train has a finite-time realization with a uniform error
bound. This is a solution of the same Dynamics used by the converse. -/
theorem experiment_solution (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    {T : ℝ} (hT : 0 ≤ T) (l : SimpleTrain E) {x : E} (hx : ‖x‖ = 1) :
    ∃ ψ : ℂ → ℝ → V, (experiment J w hw hT l).Solution ψ (J x) ∧
      ∀ ξ : ℝ, ‖ψ (edge ξ) (duration T l) - J (run (expand l) ξ x)‖ ≤ error T l := by
  obtain ⟨ψ, hf, hp, he⟩ := schedule_path J w hw ho hT l hx
  refine ⟨ψ, ⟨(J.norm_map x).trans hx, fun z _ => hf z,
    fun z _ => (hp z).ac (duration_nonneg hT l), fun z _ => ?_⟩, he⟩
  exact (ae_restrict_iff' measurableSet_Icc).mpr (hp z).ode

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
