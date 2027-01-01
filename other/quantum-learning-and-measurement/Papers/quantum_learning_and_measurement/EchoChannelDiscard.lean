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

public import Papers.quantum_learning_and_measurement.EchoChannelCap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Discarding the inaccessible environment

The output of the purified experiment consists of system b and
environment e. Tracing out e leaves the system and the untouched
reference in their original order. This postprocessing contracts the
trace norm of arbitrary differences.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {b e r : Type} [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r]

/-- `channelOmit` is given by `(1 : Mat (b × e)).submatrix (fun i => (i,j)) id`. -/
def channelOmit (j : e) : Matrix b (b × e) ℂ :=
  (1 : Mat (b × e)).submatrix (fun i => (i,j)) id

theorem channelOmit_complete :
    ∑ j : e, (channelOmit (b := b) j)ᴴ * channelOmit (b := b) j = 1 := by
  have he : channelStack (channelOmit (e := e) (b := b)) = 1 := rfl
  rw [← channelStack_gram, he, Matrix.conjTranspose_one, Matrix.one_mul]

omit [Fintype b] [Fintype e] [Fintype r] in
lemma channelOmit_entry (j : e) (x : b × r) (v : (b × e) × r) :
    channelTail (r := r) (channelOmit j) x v = (1 : Mat ((b × e) × r)) ((x.1,j),x.2) v := by
  rw [← Matrix.one_kronecker_one]
  rfl

/-- `channelDiscard` is given by `channelAmplify channelOmit X`. -/
def channelDiscard (X : Mat ((b × e) × r)) : Mat (b × r) := channelAmplify channelOmit X

theorem channelDiscard_apply (X : Mat ((b × e) × r)) (x y : b × r) :
    channelDiscard X x y = ∑ j, X ((x.1,j),x.2) ((y.1,j),y.2) := by
  rw [channelDiscard, channelAmplify, channelMap, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, channelOmit_entry, Matrix.one_apply]

theorem channelDiscard_trace (X : Mat ((b × e) × r)) :
    (channelDiscard X).trace = X.trace :=
  channelAmplify_trace channelOmit_complete X

theorem channelDiscard_positive {X : Mat ((b × e) × r)} (hx : X.PosSemidef) :
    (channelDiscard X).PosSemidef :=
  channelAmplify_positive _ hx

theorem channelDiscard_bound (X Y : Mat ((b × e) × r)) :
    channelTraceNorm (channelDiscard X - channelDiscard Y) ≤ channelTraceNorm (X - Y) := by
  have hs : channelDiscard X - channelDiscard Y = channelDiscard (X - Y) := by
    ext i j
    simp only [Matrix.sub_apply, channelDiscard_apply, Finset.sum_sub_distrib]
  rw [hs]
  exact channelAmplify_contract channelOmit_complete _


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
