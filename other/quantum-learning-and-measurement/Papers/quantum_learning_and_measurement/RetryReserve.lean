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

public import Papers.quantum_learning_and_measurement.RetryFaults

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A half-percent reserve at one million devices -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

lemma admissible242 : w 242 < x := by norm_num [w,denom,x_exact]

lemma box242 : 94870/10000000 < rate 242 ∧ rate 242 < 94871/10000000 := by
  apply rate_box _ _ _ admissible242 <;> norm_num [x_exact,w,denom]

theorem robust242 : errorCap 242 < 608/10000000 ∧ retryCap 242 < 95/10000 := by
  unfold errorCap retryCap cleanError denom noise
  obtain ⟨lo,hi⟩ := box242
  constructor <;> linarith

theorem half_percent (F : Faults) :
    (device 242 admissible242 F).errors < 608/10000000 ∧
    (device 242 admissible242 F).retries < 95/10000 :=
  ⟨(device_bounds admissible242 F).1.trans_lt robust242.1,
    (device_bounds admissible242 F).2.trans_lt robust242.2⟩

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
