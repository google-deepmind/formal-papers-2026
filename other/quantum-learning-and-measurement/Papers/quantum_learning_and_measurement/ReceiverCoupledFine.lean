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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledCertificate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Precision at relative waveform error one part in ten thousand
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `K` is given by `if loose && r.n == 33 then c + r.right else if r.n == 46 then r.right-c else
c-r.left`. -/
def K (loose : Bool) (c : ℝ) (r : Row) :=
  if loose && r.n == 33 then c + r.right
  else if r.n == 46 then r.right-c
  else c-r.left


theorem fine_tag :
    ∀ r ∈ rows, Tag r (1/10000) (6560586/10^10) (K false (6560586/10^10) r) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl)
  all_goals norm_num [Tag,K,Row.left,Row.right,Row.lower,Row.upper,Row.floor,visibility]

theorem fine_test :
    Test rows (1/10000) (6560586/10^10) (466886/100000) (K false (6560586/10^10)) := by
  refine ⟨by norm_num,by norm_num,by norm_num,fine_tag,?_,?_⟩
  · norm_num [bills,bill,rows,low,K,Row.upper,Row.lower,Row.left,Row.right,visibility]
  · norm_num [prices,price,rows,Row.upper,limit,visibility]
end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
