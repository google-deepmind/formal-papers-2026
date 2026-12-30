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

public import Papers.quantum_learning_and_measurement.ReceiverLimitTime

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two exact scalar ceilings for the proposed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust



/-- `top` is given by `(19374323087629/10^16)^2`. -/
def top : ℝ := (19374323087629/10^16)^2
/-- `ceilingSignal` is given by `top + δ/1200*(rows.map extra).sum`. -/
def ceilingSignal (δ : ℝ) := top + δ/1200*(rows.map extra).sum
/-- `floorNoise` is given by `(rows.map portion).sum`. -/
def floorNoise := (rows.map portion).sum

/-- Fields of `CeilingTest` for two exact scalar ceilings for the proposed waveform: `eps`, `fee`,
`one`, `strict`. -/
structure CeilingTest (δ γ : ℝ) : Prop where
  /-- `CeilingTest.eps` has type `0 ≤ δ`. -/
  eps : 0 ≤ δ
  /-- `CeilingTest.fee` has type `0 < γ`. -/
  fee : 0 < γ
  /-- `CeilingTest.one` has type `0 < singleBound Nsig signedPower δ`. -/
  one : 0 < singleBound Nsig signedPower δ
  /-- `CeilingTest.strict` has type `ceilingSignal δ ^ 2 < γ * (singleBound Nsig signedPower
  δ)^2 * floorNoise`. -/
  strict : ceilingSignal δ ^ 2 < γ * (singleBound Nsig signedPower δ)^2 * floorNoise

theorem noise_floor_pos : 0 < floorNoise := by
  norm_num [floorNoise,rows,portion,Row.lower,visibility,limit]

theorem fine_ceiling : CeilingTest (1/10000) (466949/100000) := by
  constructor <;>
    norm_num [ceilingSignal,top,rows,extra,count,toll,Row.left,Row.right,Row.lower,Row.upper,
      visibility,floorNoise,portion,limit,singleBound,Nsig,signedPower,benchmark,axisScale,
      unitScale,highScale]

theorem wide_ceiling : CeilingTest (1/1000) (40815/10000) := by
  constructor <;>
    norm_num [ceilingSignal,top,rows,extra,count,toll,Row.left,Row.right,Row.lower,Row.upper,
      visibility,floorNoise,portion,limit,singleBound,Nsig,signedPower,benchmark,axisScale,
      unitScale,highScale]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
