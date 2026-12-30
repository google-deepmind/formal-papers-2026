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

public import Papers.quantum_learning_and_measurement.PaperWitnessDust

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! S51. The closed contact disk includes pairs on the boundary at the last sample. -/

noncomputable section
namespace QuantumLearning.PaperWitness.Dust

open Set Receiver.Grain

/-- Every newly counted pair in the interpolated template has a first contact in (0,T]. -/
theorem tabulated_contacts {r : ℝ} {z : ℂ} (hz : z ∈ meets r \ reference r) :
    z ∈ impact r ∧ r < ‖z‖ ∧ ‖endpoint z‖ ≤ r ∧
      ∃ t ∈ Ioc 0 finish, ‖track z t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖track z s‖ := by
  have hi : r < ‖z‖ := lt_of_not_ge (fun h => hz.2 (reference_member.mpr h))
  have hf := meets_member.mp hz.1
  obtain ⟨h, hx, _⟩ := motion z
  exact ⟨enclosed r hz.1, hi, hf, Uniform.Run.first_arrival duration_pos
    (path_continuous h) (by rwa [hx]) hf⟩

/-- The boundary case occurs at a positive radius for a pair initially outside the disk. -/
theorem endpoint_equality :
    ∃ (r : ℝ) (z : ℂ), 0 < r ∧ z ∈ meets r \ reference r ∧
      z ∈ impact r ∧ r < ‖z‖ ∧ ‖endpoint z‖ = r ∧
      ∃ t ∈ Ioc 0 finish, ‖track z t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖track z s‖ := by
  have hn : (meets diameter \ reference diameter).Nonempty := by
    by_contra! h
    have hz : newly diameter = 0 := by rw [newly, h, fraction]; simp
    exact (reference_epoch.2.1.trans reference_epoch.2.2.1).ne' hz
  obtain ⟨z, hz⟩ := hn
  have hp : 0 < ‖endpoint z‖ := by
    linarith only [outside z, (tabulated_contacts hz).2.1, diameter_pos]
  have hi := (meets_member.mp hz.1).trans_lt (tabulated_contacts hz).2.1
  have hg : z ∈ meets ‖endpoint z‖ \ reference ‖endpoint z‖ :=
    ⟨meets_member.mpr le_rfl, fun h => hi.not_ge (reference_member.mp h)⟩
  obtain ⟨hs, h, _, ht⟩ := tabulated_contacts hg
  exact ⟨_, z, hp, hg, hs, h, rfl, ht⟩

end QuantumLearning.PaperWitness.Dust
end
end Papers.quantum_learning_and_measurement
