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

public import Papers.quantum_learning_and_measurement.LearnBridgeAveragingFailure
public import Papers.quantum_learning_and_measurement.LearnBridgeContinuousTheorem

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! The two one-cell averages are distinguishable even by a spin measurement. -/

noncomputable section
namespace QuantumLearning.PaperWitness.ContinuousControl

open Calibration Control Control.Device Control.Counterexample


/-- `models` is given by `(system 1 b).averaged zero_lt_one 1`. -/
def models (b : Bool) : Device 1 := (system 1 b).averaged zero_lt_one 1

theorem separated :
    0 < fullDist 1 (models true) (models false) ∧ 0 < bitDist 1 (models true) (models false) :=
  ⟨(changes_distance zero_lt_one (Operational.full zero_lt_one zero_le_one)).2,
   (changes_distance zero_lt_one (Operational.bit zero_lt_one zero_le_one)).2⟩

/-- `d` is given by `fullDist 1 (models i) (models j)`. -/
def d (i j : Bool) := fullDist 1 (models i) (models j)

theorem covered : Covered d := by
  intro γ h
  refine ⟨Finset.univ, fun x => ⟨x, Finset.mem_univ _, ?_⟩⟩
  rw [d,full_diag zero_lt_one zero_le_one]
  exact h.le

theorem calibration :
    UniformCalibration (protocols.{0,0} Bool) d ∧
      CompactMoments zero_lt_one 1 models ∧
      Calibrates (binary 1 models) d := by
  obtain ⟨hc,hm,hs,hb⟩ := full_control zero_lt_one zero_lt_one models
  have h := hm.mp covered
  exact ⟨hc.mpr covered,h,hb.mp (hs.mp h)⟩


end QuantumLearning.PaperWitness.ContinuousControl
end

end Papers.quantum_learning_and_measurement
