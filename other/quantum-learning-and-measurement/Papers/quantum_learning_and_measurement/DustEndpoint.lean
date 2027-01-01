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

public import Papers.quantum_learning_and_measurement.DustSectors

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The relative position at the encounter plane
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


/-- `track` is given by `(earth_small.from_rest z).choose`. -/
def track (z : ℂ) : ℝ → ℂ := (earth_small.from_rest z).choose
/-- `speed` is given by `(earth_small.from_rest z).choose_spec.choose`. -/
def speed (z : ℂ) : ℝ → ℂ := (earth_small.from_rest z).choose_spec.choose

theorem motion (z : ℂ) : Trajectory vacuum earth finish (track z) (speed z) ∧
    track z 0 = z ∧ speed z 0 = 0 := (earth_small.from_rest z).choose_spec.choose_spec

/-- `endpoint` is given by `track z finish`. -/
def endpoint (z : ℂ) : ℂ := track z finish

theorem agrees {z : ℂ} {x v : ℝ → ℂ} (h : Trajectory vacuum earth finish x v)
    (hx : x 0 = z) (hv : v 0 = 0) : EqOn x (track z) (Icc 0 finish) :=
  (earth_small.unique h (motion z).1 (hx.trans (motion z).2.1.symm) hv (motion z).2.2).1

theorem comparison_track {z : ℂ} {y u : ℝ → ℂ} (g : Trajectory vacuum absent finish y u)
    (hy : y 0 = z) (hu : u 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 finish) : y t = z := by
  have hr := motion_eq g (by unfold absent; exact continuous_const) hy hu ht
  simpa only [evolve,shear,forcing,pull,absent,zero_mul,smul_zero,
    intervalIntegral.integral_zero,add_zero] using hr

theorem crossed {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ gained r) :
    r < ‖z‖ ∧ ‖endpoint z‖ < r ∧ FirstContact (track z) r finish := by
  obtain ⟨h,hx,hv⟩ := motion z
  obtain ⟨hi,hf⟩ := closer hr hz h hx hv
  exact ⟨hi,hf,first_touch duration_pos (path_continuous h) (by rwa [hx]) hf⟩

theorem leaves {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ lost r) :
    ‖z‖ ≤ r ∧ r < ‖endpoint z‖ :=
  further hr hz (motion z).1 (motion z).2.1 (motion z).2.2

theorem opposite_regions {r : ℝ} (hr : 0 < r) :
    ∃ A B : Set ℂ, MeasurableSet A ∧ MeasurableSet B ∧ A ⊆ impact r ∧ B ⊆ impact r ∧
      Disjoint A B ∧ 118/10^37 < fraction r A ∧ 118/10^37 < fraction r B ∧
      (∀ z ∈ A, r < ‖z‖ ∧ ‖endpoint z‖ < r ∧ FirstContact (track z) r finish) ∧
      ∀ z ∈ B, ‖z‖ ≤ r ∧ r < ‖endpoint z‖ := by
  refine ⟨gained r,lost r,(gained_set r hr).1,(lost_set r hr).1,
    (gained_set r hr).2,(lost_set r hr).2,?_,gained_mass hr,lost_mass hr,
    fun _ hz => crossed hr hz,fun _ hz => leaves hr hz⟩
  exact Set.disjoint_left.mpr fun _ ha hb => (crossed hr ha).1.not_ge (leaves hr hb).1

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
