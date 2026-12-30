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

public import Papers.quantum_learning_and_measurement.ReceiverTiming

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Splitting corrected controls and distance bounds at common cut times
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Fields of `Slice` for splitting corrected controls and distance bounds at common cut times:
`duration`, `power`, `cost`, `amount`. -/
structure Slice where
  /-- `Slice.duration` has type `ℕ`. -/
  duration : ℕ
  /-- `Slice.power` has type `ℕ`. -/
  power : ℕ
  /-- `Slice.cost` has type `ℕ`. -/
  cost : ℕ
  /-- `Slice.amount` has type `ℕ`. -/
  amount : ℕ

/-- `batchesFor` in splitting corrected controls and distance bounds at common cut times. -/
def batchesFor : List Slice → List Entry → List Batch
  | [], _ => []
  | u::us, es => ⟨es.take u.duration,u.power,u.cost⟩ :: batchesFor us (es.drop u.duration)

/-- `estimatesFor` in splitting corrected controls and distance bounds at common cut times. -/
def estimatesFor : List Slice → List Radii → List Estimate
  | [], _ => []
  | u::us, rs =>
    ⟨(rs.take u.duration).map Radii.total,rs.take u.duration,u.amount⟩ ::
      estimatesFor us (rs.drop u.duration)

theorem same_assemblies (us : List Slice) (es : List Entry) (rs : List Radii) :
    (batchesFor us es).length = (estimatesFor us rs).length := by
  induction us generalizing es rs with
  | nil => rfl
  | cons u us ih => rw [batchesFor,estimatesFor,List.length_cons,List.length_cons,
      ih _ (rs.drop u.duration)]

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
