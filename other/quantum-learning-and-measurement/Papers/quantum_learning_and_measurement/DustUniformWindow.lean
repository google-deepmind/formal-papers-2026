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

public import Papers.quantum_learning_and_measurement.DustUniformDrift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# More pairs meet in every observation window in the stated orbital band
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

open Set MeasureTheory
open scoped ComplexConjugate



variable (o : Orbit) (ho : o.Band)

theorem ceiling_size (h : o.Band) : finish^2*o.limit ≤ 3037/10^37 := by
  apply (mul_le_mul_of_nonneg_left (o.ceiling h) (sq_nonneg finish)).trans
  norm_num [finish]

/-- `window` in more pairs meet in every observation window in the stated orbital band. -/
def window (h : o.Band) : Run where
  E := o.incident
  T := finish
  A := o.limit
  ok := o.regular duration_pos.le (o.duration h (right_mem_Icc.mpr duration_pos.le))
  tiny := (ceiling_size o h).trans (by norm_num)

theorem band_net {r : ℝ} (hr : 0 < r) :
    let p := window o ho
    6208/10^74 < p.newly r - p.missed r ∧ p.newly r - p.missed r < 38431/10^73 := by
  intro p
  have hs : p.ξ ≤ 3037/10^37 := ceiling_size o ho
  have ht := pow_le_pow_left₀ p.nonneg hs 2
  have hu := pow_le_pow_left₀ p.nonneg hs 3
  have hl := p.energy_lower (B := 386/10^47) (by norm_num)
    (fun _ hh => floor_impulse o ho hh)
  have hT : p.T = 100000 := rfl
  rw [hT] at hl
  have he := abs_le.mp (p.count_error hr)
  constructor
  · rw [hT] at he
    linarith only [he.1,hl,hu]
  · linarith only [he.2,p.energy_upper,ht,hu]

theorem crossings {r : ℝ} (hr : 0 < r) :
    let p := window o ho
    ∃ z ∈ impact r, r < ‖z‖ ∧ ‖p.endpoint z‖ ≤ r ∧
      (∃ t ∈ Ioc 0 p.T, ‖p.track z t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖p.track z s‖) := by
  intro p
  have hn : (p.meets r \ reference r).Nonempty := by
    by_contra! h
    have hx : p.newly r = 0 := by rw [Run.newly,h,fraction]; simp
    have hu : 0 ≤ p.missed r := div_nonneg measureReal_nonneg measureReal_nonneg
    have hd : 6208/10^74 < p.newly r - p.missed r := (band_net o ho hr).1
    linarith
  obtain ⟨z,hz⟩ := hn
  exact ⟨z,p.enclosed r hz.1,p.newly_cross hz⟩

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
