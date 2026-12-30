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

public import Papers.quantum_learning_and_measurement.KerrWindow
public import Papers.quantum_learning_and_measurement.KerrPassage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every permitted outgoing radial path crosses, including both daughters
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- The geodesic continuation starts at the event with the stated initial
four-momentum. Only the exterior equations enter the universal result. -/
def Captured (u : Momentum) : Prop :=
  Falls u ∧ 0 < u.e - spin*u.l/(2*horizon spin) ∧
  ∀ (r v s : ℝ → ℝ), v 0 = radialSpeed u →
    Flight spin start u.e u.l (carter u) r v s → Passes spin start r v

theorem criterion {u : Momentum} (h : Falls u)
    (p : Permit spin start u.e u.l (carter u)) : Captured u :=
  ⟨h,future_generator p,fun _ _ _ _ f => enters p f⟩

theorem captured_merged : Captured merged :=
  criterion falls_merged merged_permit

theorem captured_daughter {b : ℝ} (h : smallKick b) : Captured (daughter b) :=
  criterion (daughter_state (slow h)) (daughter_permit h)

theorem contact {b m : ℝ} (hm : 0 < m) (h : smallKick b) :
    0 < mass m b ∧ mass m (-b) = mass m b ∧
    plus (times (mass m b) (daughter b)) (times (mass m (-b)) (daughter (-b))) =
      plus (times m (source 6)) (times m (source (-6))) ∧
    Captured (daughter b) ∧ Captured (daughter (-b)) := by
  obtain ⟨hp,he⟩ := counts_mass hm (slow h)
  exact ⟨hp,he,conserve m (slow h),captured_daughter h,captured_daughter (reflected h)⟩

theorem speed_interval {b : ℝ} (h : |b| * 299792.458 ≤ 78.8927) : smallKick b := by
  have h₁ : |b| ≤ 78.8927 / 299792.458 := (le_div_iff₀ (by norm_num)).mpr h
  have h₂ := pow_le_pow_left₀ (abs_nonneg b) h₁ 2
  rw [sq_abs] at h₂
  exact h₂.trans_lt (by norm_num [start])

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
