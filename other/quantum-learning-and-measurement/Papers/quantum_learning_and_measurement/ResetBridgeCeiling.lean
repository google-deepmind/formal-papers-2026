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

public import Papers.quantum_learning_and_measurement.ResetBridgePanelsP

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The classical upper certificate for equal priors
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


lemma prior_coordinates : Tree.prior.Represents 1 0 1 := by
  norm_num [Tree.prior,Gram.fresh,Gram.scale,Gram.Represents,Gram.link,Gram.bias,Gram.mass]

theorem classical : exam.value false false Tree.prior ≤ 8728995/10000000 := by
  have hb := (usable readyP (f := firstPlane) List.mem_cons_self).1
  refine (boundP.delay hb pulse 23 Tree.prior).trans_eq ?_
  rw [Face.fee_eq _ prior_coordinates,Face.amount,Face.pull,firstPlane,Cost.val]
  simp only [Q.add_val,Q.mul_val,Q.zero,k_value (by decide : 23 ≤ 86)]
  have he : limit.val = 8728995/10000000 := by norm_num [limit,eightPlaces,Q.val]
  rw [he]
  ring

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
