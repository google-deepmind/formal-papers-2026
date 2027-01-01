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

public import Papers.quantum_learning_and_measurement.ReceiverSkyReadBit
public import Papers.quantum_learning_and_measurement.ReceiverSkyPure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The optimal quantum readout of a crossing record in three orthogonal states
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- Abbreviation for `Option Bool`. -/
abbrev Pointer := Option Bool
/-- Abbreviation for `EuclideanSpace ℂ Pointer`. -/
abbrev Register := EuclideanSpace ℂ Pointer

/-- `pointe` is given by `if a=b then 1 else 0`. -/
def pointe (a : Pointer) (b : Pointer) : ℝ := if a=b then 1 else 0

lemma pointe_law (a : Pointer) : Law (pointe a) := by
  constructor
  · intro i
    unfold pointe
    split <;> norm_num
  simp [pointe]

variable {A H : Type*} [Fintype A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conditional outcome statistics of a quantum instrument on an orthogonal record. -/
def readKernel (M : Instrument Register H A) (i : Pointer) :=
  outcome M (encode (pointe i))

theorem read_law (M : Instrument Register H A) (i : Pointer) : Law (readKernel M i) := by
  constructor
  · intro j
    exact sq_nonneg _
  change ∑ j, ‖M.op j (encode (pointe i))‖^2 = 1
  rw [M.total,encoded_unit (pointe_law _),one_pow]

theorem direct_read (w : ℝ) :
    processBit (readKernel basis) w = erased w := by
  funext t y
  simp only [processBit,readKernel,encoded_outcome (pointe_law _),pointe]
  simp

theorem pointer_quantum_bound (M : Instrument Register H A) {w t : ℝ}
    (hw : 0 ≤ w) (hu : w ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    fisher (processBit (readKernel M) w) t ≤ w*priorF t :=
  bit_data_processing (read_law M) hw hu ht ht'

theorem pointer_quantum_optimum {w t : ℝ}
    (hw : 0 < w) (hu : w ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    fisher (processBit (readKernel basis) w) t = w*priorF t ∧
    ∀ n m : ℕ, ∀ M : Instrument Register (EuclideanSpace ℂ (Fin n)) (Fin m),
      fisher (processBit (readKernel M) w) t ≤ fisher (processBit (readKernel basis) w) t := by
  rw [direct_read,erased_fisher hw ht ht']
  exact ⟨rfl,fun _ _ M => pointer_quantum_bound M hw.le hu ht ht'⟩
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
