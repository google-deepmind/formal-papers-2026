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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignReceiver

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single fixed projection with no false alarms
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `dark` in A single fixed projection with no false alarms. -/
def dark : Readout Bool where
  a i := if i then 0 else 1
  b i := if i then 1 else 0
  c _ := 0
  d _ := 0
  complete x y := by
    rw [Fintype.sum_bool]
    simp [intensity,add_comm]

theorem dark_probability (t : ℝ) : prob dark t true = Real.sin t ^ 2 := by
  simp [prob,intensity,dark]

variable {ι : Type*} [Fintype ι]

theorem dark_reading {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) (x : Tape ι) :
    (tideReading hu dark).law x true = Real.sin (phaseSum u x)^2 := by
  change outcome (implement dark) (rotated (phaseSum u x)) true = _
  rw [implemented,dark_probability]

theorem signed_schedule (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1), ∀ x ∈ N,
      (tideReading hu dark).law x true = 0 ∧
      (tideReading hu dark).law (x+e) true = Real.sin (separation e N)^2 ∧
      (tideReading hu dark).law (x-e) true = Real.sin (separation e N)^2 := by
  obtain ⟨L,hN,he⟩ := choose_phase e N
  obtain ⟨u,hu,hu'⟩ := decompose_phase L
  refine ⟨u,hu,fun x hx => ?_⟩
  simp only [dark_reading,← hu',map_add,map_neg,hN x hx,he,sub_eq_add_neg,zero_add,
    Real.sin_zero,Real.sin_neg,neg_sq,zero_pow (by decide : (2:ℕ) ≠ 0),and_self]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
