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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFifteen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An ideal binary decision with eleven unrestricted stellar rivals
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- The unselected pulses may be completely arbitrary. -/
def sensorResponse (t : Fin 12) : Tape Times →ₗ[ℝ] ℂ where
  toFun e := gridResponse (dualWeights t) (readGrid e)
  map_add' e f := by
    rw [← respond_add]
    rfl
  map_smul' c e := by
    simp only [gridResponse,readGrid,PiLp.smul_apply,RingHom.id_apply,Complex.real_smul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- `hiddenStars` is given by `LinearMap.ker (sensorResponse t)`. -/
def hiddenStars (t : Fin 12) := LinearMap.ker (sensorResponse t)

theorem exact_background (t : Fin 12) (e : Tape Times) :
    e ∈ hiddenStars t ↔ otherStars t e :=
  (full_background t e).symm

/-- `orbitLevel` is given by `((unitAction*10^70 : ℝ) : ℂ) / 10^120`. -/
def orbitLevel : ℂ := ((unitAction*10^70 : ℝ) : ℂ) / 10^120

theorem orbit_level_ne : orbitLevel ≠ 0 := by
  have ha : unitAction*10^70 ≠ 0 := by have h := unit_pos; positivity
  exact div_ne_zero (by exact_mod_cast ha) (by norm_num)

/-- Index t specifies the target, including its phase and normalization. -/
def gridMatches (t : Fin 12) (F : Times → ℂ) :=
  ∀ j, F (gridSlot j) = encoded (gridCentres t) j / 10^120

theorem grid_action {t : Fin 12} {F : Times → ℂ} (h : gridMatches t F) (j : Fin 15) :
    historyAction F (gridSlot j) = orbitLevel * encoded (gridCentres t) j := by
  rw [sample_scaled,pulseScale,grid_weight,h j,Complex.real_smul]
  simp only [Nat.cast_one,mul_one,orbitLevel]
  ring

theorem exact_pulse_response {t : Fin 12} {F : Times → ℂ} (h : gridMatches t F) :
    sensorResponse t (historyAction F) = orbitLevel * coord pivot := by
  have hp := reads_target t _ (allFilters t) t
  rw [ite_eq_left rfl] at hp
  change gridResponse (dualWeights t) (readGrid (historyAction F)) = _
  rw [← hp]
  simp only [gridResponse,readGrid,grid_action h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem target_visible {t : Fin 12} {F : Times → ℂ} (h : gridMatches t F) :
    historyAction F ∉ hiddenStars t := by
  change sensorResponse t (historyAction F) ≠ 0
  rw [exact_pulse_response h]
  exact mul_ne_zero orbit_level_ne pivot_ne

/-- One decision at a time. Both rival skies may vary independently. -/
theorem twelve_star_test (t : Fin 12) (F : Times → ℂ) (h : gridMatches t F) :
    ∃ p : ℝ, 1/2 < p ∧ ∃ (u : Times → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) (M : Readout Bool),
    ∀ x y : Tape Times, otherStars t x → otherStars t y →
      (tideReading hu M).law x false = p ∧
      (tideReading hu M).law (y + historyAction F) true = p := by
  let N := hiddenStars t
  let e := historyAction F
  have hd : 0 < Metric.infDist e (N : Set _) :=
    (N.isClosed_of_finiteDimensional.notMem_iff_infDist_pos N.nonempty).mp (target_visible h)
  have ha : 0 < separation e N := lt_min hd (by positivity)
  have hb : separation e N < π :=
    (angle_range e N).2.trans_lt (by linarith only [Real.pi_pos])
  have hs := Real.sin_pos_of_pos_of_lt_pi ha hb
  obtain ⟨u,hu,M,hm⟩ := tidal_success e N
  exact ⟨odds e N,by unfold odds; linarith only [hs],u,hu,M,
    fun x y hx hy => ⟨(hm x ((exact_background t x).mpr hx)).1,
      (hm y ((exact_background t y).mpr hy)).2⟩⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
