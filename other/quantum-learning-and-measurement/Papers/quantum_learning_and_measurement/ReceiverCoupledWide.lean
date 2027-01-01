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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledFine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Precision at relative waveform error one part in one thousand
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust



theorem wide_tag :
    ∀ r ∈ rows, Tag r (1/1000) (6086825/10^10) (K true (6086825/10^10) r) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl)
  all_goals norm_num [Tag,K,Row.left,Row.right,Row.lower,Row.upper,Row.floor,visibility]

theorem wide_test :
    Test rows (1/1000) (6086825/10^10) (40189/10000) (K true (6086825/10^10)) := by
  refine ⟨by norm_num,by norm_num,by norm_num,wide_tag,?_,?_⟩
  · norm_num [bills,bill,rows,low,K,Row.upper,Row.lower,Row.left,Row.right,visibility]
  · norm_num [prices,price,rows,Row.upper,limit,visibility]

theorem shared_error :
    ∃ w, Inside storeFit.center storedRadius w ∧
      (∀ v, planValue w selected ≤ planValue v selected) ∧
      best Stored location = planValue w selected ∧
      improves w (1/10000) (466886/100000) ∧
      improves w (1/1000) (40189/10000) := by
  obtain ⟨w,hw,hm,_,_,_,_,he⟩ := stored_exact
  have hp := certified hw.closed
  exact ⟨w,hw,hm,he,fine_test.guarantee hw.closed hm hp,wide_test.guarantee hw.closed hm hp⟩

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
