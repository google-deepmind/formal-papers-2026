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

public import Papers.quantum_learning_and_measurement.DustUniformBand

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Solar System contacts in any completed interval of one hundred thousand seconds
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

open Set MeasureTheory
open scoped ComplexConjugate



/-- `experiment` is given by `window (solar (last-finish) phase) (in_band _ _)`. -/
def experiment (last phase : ℝ) : Run :=
  window (solar (last-finish) phase) (in_band _ _)

theorem epoch_contacts (last phase : ℝ) {r : ℝ} (hr : 0 < r) :
    let o := solar (last-finish) phase
    let p := experiment last phase
    Radiates o.source p.E ∧ p.T = finish ∧ o.epoch + p.T = last ∧
    (∀ t ∈ Icc 0 p.T, o.epoch+t-o.delay < o.epoch+t ∧ o.epoch+t ≤ last) ∧
    (∀ z, Trajectory vacuum p.E p.T (p.track z) (p.speed z) ∧
      p.track z 0 = z ∧ p.speed z 0 = 0) ∧
    p.meets r ⊆ impact r ∧
    (∀ z ∈ p.meets r \ reference r, r < ‖z‖ ∧ ‖p.endpoint z‖ ≤ r ∧
      ∃ t ∈ Ioc 0 p.T, ‖p.track z t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖p.track z s‖) ∧
    fraction r (reference r) = 1/4 ∧
    323/10^38 < p.missed r ∧ p.missed r < p.newly r ∧ p.newly r < 2417/10^38 ∧
    p.newly r - p.missed r = fraction r (p.meets r) - 1/4 ∧
    6208/10^74 < p.newly r - p.missed r ∧ p.newly r - p.missed r < 38431/10^73 := by
  intro o p
  have h : o.Band := in_band _ _
  obtain ⟨hl,hm,hu⟩ := band_exchange o h hr
  have hd := solar_history last phase (diameter:ℂ)
    (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos diameter_pos])
  refine ⟨hd.1,rfl,hd.2.1,hd.2.2.1,p.motion,p.enclosed _,fun _ hz => p.newly_cross hz,
    (p.net_fraction hr).1,hl,hm,hu,?_,band_net o h hr⟩
  rw [p.count_difference hr,(p.net_fraction hr).1]

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
