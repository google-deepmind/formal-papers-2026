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

public import Papers.quantum_learning_and_measurement.EchoChannelReference

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The trivial cap for a pair of channel outputs

Both completely positive trace-preserving maps contract the trace norm
on every matrix and every reference extension.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

open QuantumLearning.Block.Lower (pair trace_dual trace_dual_bound)

variable {a h r ι : Type} [Fintype a] [DecidableEq a] [Fintype h] [DecidableEq h]
  [Fintype r] [DecidableEq r] [Fintype ι]

lemma channelTraceNorm_sub (X Y : Mat h) :
    channelTraceNorm (X - Y) ≤ channelTraceNorm X + channelTraceNorm Y := by
  obtain ⟨M,hm,he⟩ := trace_dual (X - Y)
  have hp : pair M (X - Y) = pair M X + pair (-M) Y := by
    rw [pair, pair, pair, Matrix.mul_sub, Matrix.neg_mul, Matrix.trace_sub, Matrix.trace_neg,
      Complex.sub_re, Complex.neg_re, sub_eq_add_neg]
  unfold channelTraceNorm
  rw [← he, hp]
  exact add_le_add (trace_dual_bound _ hm) (trace_dual_bound _ (by rwa [norm_neg]))

theorem channelAmplify_contract {R : ι → Matrix h a ℂ}
    (hr : ∑ i, (R i)ᴴ * R i = 1) (X : Mat (a × r)) :
    channelTraceNorm (channelAmplify R X) ≤ channelTraceNorm X :=
  channelMap_contract (R := fun i => channelTail (r := r) (R i)) (channelTail_complete hr) X

theorem channelTarget_contract {T : Matrix h a ℂ} (ht : Tᴴ * T = 1) (X : Mat (a × r)) :
    channelTraceNorm (channelTarget T X) ≤ channelTraceNorm X := by
  have he : channelTarget T X = channelAmplify (fun _ : Unit => T) X := by
    rw [channelAmplify, channelMap, Fintype.sum_unique]
    rfl
  rw [he]
  apply channelAmplify_contract
  rw [Fintype.sum_unique]
  exact ht

theorem channelAmplify_cap {R : ι → Matrix h a ℂ} {T : Matrix h a ℂ}
    (hr : ∑ i, (R i)ᴴ * R i = 1) (ht : Tᴴ * T = 1) (X : Mat (a × r)) :
    channelTraceNorm (channelTarget T X - channelAmplify R X) / 2 ≤ channelTraceNorm X := by
  have h := (channelTraceNorm_sub _ _).trans
    (add_le_add (channelTarget_contract ht X) (channelAmplify_contract hr X))
  exact (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
