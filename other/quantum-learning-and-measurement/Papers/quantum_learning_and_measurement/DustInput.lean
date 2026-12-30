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

public import Papers.quantum_learning_and_measurement.DustWave

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The tabulated Earth–Moon contribution forces a relative displacement
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

/-- `tick` is given by `500`. -/
def tick : ℝ := 500
/-- `finish` is given by `100000`. -/
def finish : ℝ := 100000

/-- Physical time in seconds and tidal components per square second. -/
def earth (t : ℝ) := ((1:ℝ)/10^70) • wave template (t/tick)

/-- `first` is given by `⟨-270117151592448945802000000,40124084065475346260000000⟩`. -/
def first : Point := ⟨-270117151592448945802000000,40124084065475346260000000⟩

theorem connected_samples : Joined template := by
  unfold Joined
  decide +kernel

theorem earth_continuous : Continuous earth :=
  by
    have hw := continuous_wave connected_samples
    unfold earth
    fun_prop

theorem first_raw : wave template 0 = pair first := by
  exact wave_start _ _

theorem earth_at_start : earth 0 ≠ 0 := by
  rw [earth,zero_div,first_raw]
  apply smul_ne_zero (by norm_num)
  intro he
  have h := congrArg Complex.re he
  norm_num [pair,first] at h

theorem early_displacement {B : ℝ → ℂ → ℂ → ℂ} {x v y u : ℝ → ℂ}
    (h : Trajectory B earth finish x v) (g : Trajectory B absent finish y u)
    (hx : x 0 = y 0) (hv : v 0 = u 0) (hn : x 0 ≠ 0) :
    ∃ δ ∈ Ioc 0 finish, ∀ t ∈ Ioc 0 δ, x t ≠ y t :=
  changed_positions (by norm_num [finish]) h g hx hv hn earth_at_start

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
