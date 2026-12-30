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

public import Papers.quantum_learning_and_measurement.UnitaryLabels
public import Papers.quantum_learning_and_measurement.UnitaryReplica

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From an arbitrary joint experiment to a register of derivative rank plus one
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {p r h m : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
    {q : Fin h → ℝ} {R : Matrix (Fin r) (Fin h) ℝ} {G : Matrix (Fin h) (Fin p) ℝ}

open QuantumLearning.CombFactor

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  {A : Option (Fin p) → Mat n} {U : (Fin p → ℝ) → Mat n}
  {J : Fin h → Mat (Slots m n)}

/-- All probabilities, including zeros, and all first derivatives
are reproduced. The single fixed register has r+1 quantum levels.
There is no conditioning on a successful outcome. -/
theorem reproduce (hu : Sensor U A) (ht : JointTester J) (hm : 0 < m)
    (hr : (gradients (outputLaw J U)).rank = r) :
    Replicates U m r (outputLaw J U 0) (gradients (outputLaw J U)) := by
  obtain ⟨ρ,L,hf⟩ := labels_feasible hu ht hm
  exact hf.replicate hu (output_nonneg ht 0) (output_normalized ht hu 0) hr

/-- Hence the feasible-program criterion is necessary for each
physical tester and sufficient to realize the requested local data
on an explicit memory-limited device, including rank zero. -/
theorem indicator_test (hu : Sensor U A) (hm : 0 < m)
    (hn : ∀ w, 0 ≤ q w) (hq : ∑ w, q w = 1) :
    ((∃ J : Fin h → Mat (Slots m n), JointTester J ∧
      outputLaw J U 0 = q ∧ gradients (outputLaw J U) = G) →
      ∃ ρ L, Feasible m A G (indicatorCov q) ρ L) ∧
    ((∃ ρ L, Feasible m A G (indicatorCov q) ρ L) →
      Replicates U m G.rank q G) := by
  constructor
  · rintro ⟨J,hJ,rfl,rfl⟩
    exact labels_feasible hu hJ hm
  rintro ⟨ρ,L,hf⟩
  exact hf.replicate hu hn hq rfl

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
