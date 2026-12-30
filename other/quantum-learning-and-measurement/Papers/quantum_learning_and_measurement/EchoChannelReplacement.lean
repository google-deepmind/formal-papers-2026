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
# One fixed replacement channel for all alternatives

The reference is arbitrary. The combined Kraus family is exactly a
fixed isometry followed by a single powered query and a fixed complete
decoder. Only that query depends on the alternative V.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

open QuantumLearning.Block.Lower (traceNorm_nonneg)

variable {k a h ι r : Type} [Fintype k] [DecidableEq k] [Fintype a] [DecidableEq a]
  [Fintype h] [DecidableEq h] [Fintype r] [DecidableEq r] [Fintype ι]

omit [DecidableEq k] [DecidableEq a] [DecidableEq h] [Fintype h] in
lemma channelAmplify_compose (R : ι → Matrix h k ℂ) (A : Matrix k a ℂ) (X : Mat (a × r)) :
    channelAmplify (fun i => R i * A) X = channelAmplify R (channelTarget A X) := by
  simp only [channelAmplify, channelMap, channelTarget, channelTail_mul, conjTranspose_mul,
    Matrix.mul_assoc]

omit [DecidableEq k] [DecidableEq a] [DecidableEq h] [Fintype h] in
lemma channelTarget_compose (M : Matrix h k ℂ) (A : Matrix k a ℂ) (X : Mat (a × r)) :
    channelTarget (M * A) X = channelTarget M (channelTarget A X) := by
  simp only [channelTarget, channelTail_mul, conjTranspose_mul, Matrix.mul_assoc]

variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
  {K : Matrix h (Slots m n × a) ℂ} {U V : Mat n}
  {L : Matrix (n × n × a) a ℂ} {C : Matrix h (n × n × a) ℂ}
  {D : Mat (n × n × a)}

/-- `channelReplacement` is given by `channelDecoder o C D j * channelProbe L (pureGate m U V)`.
-/
def channelReplacement (m : ℕ) (L : Matrix (n × n × a) a ℂ)
    (C : Matrix h (n × n × a) ℂ) (D : Mat (n × n × a)) (o : h) (U V : Mat n)
    (j : Option (n × n × a)) : Matrix h a ℂ :=
  channelDecoder o C D j * channelProbe L (pureGate m U V)

omit [Fintype h] in
theorem channelReplacement_action (o : h) (X : Mat (a × r)) :
    channelAmplify (channelReplacement m L C D o U V) X =
      channelAmplify (channelDecoder o C D)
        (channelTarget (channelTail (r := n × a) (pureGate m U V)) (channelTarget L X)) := by
  unfold channelReplacement
  rw [channelAmplify_compose, channelProbe, channelTarget_compose]
  rfl

theorem ChannelEcho.replacement_complete (he : ChannelEcho K U L C)
    (hd : Cᴴ * C + Dᴴ * D = 1) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (o : h) :
    ∑ i, (channelReplacement m L C D o U V i)ᴴ * channelReplacement m L C D o U V i = 1 :=
  channel_compose_complete (channelDecoder_complete o hd) (he.probe_isometry (pureGate_unitary hu
      hv))

/-- `channelRadius` is given by `min 1 ((m : ℝ) * ((m : ℝ) - 1) * δ ^ 2 + ((m : ℝ) * δ) ^ 2 / 2)`.
-/
def channelRadius (m : ℕ) (δ : ℝ) : ℝ :=
  min 1 ((m : ℝ) * ((m : ℝ) - 1) * δ ^ 2 + ((m : ℝ) * δ) ^ 2 / 2)

lemma channelRadius_le (m : ℕ) (δ : ℝ) :
    channelRadius m δ ≤ 3 / 2 * ((m : ℝ) * δ) ^ 2 := by
  refine (min_le_right _ _).trans ?_
  nlinarith [show 0 ≤ (m : ℝ) * δ ^ 2 by positivity]

theorem ChannelEcho.replacement_error (he : ChannelEcho K U L C)
    (hd : Cᴴ * C + Dᴴ * D = 1) (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (o : h) (X : Mat (a × r)) :
    channelTraceNorm (channelTarget (channelOutput K V) X -
      channelAmplify (channelReplacement m L C D o U V) X) / 2 ≤
        channelRadius m ‖V - U‖ * channelTraceNorm X := by
  have hr := he.replacement_complete hd hu hv o
  have hX : 0 ≤ channelTraceNorm X := traceNorm_nonneg _
  rw [channelRadius, min_mul_of_nonneg _ _ hX, one_mul]
  refine le_min (channelAmplify_cap hr (ht.output hv) X) ?_
  apply (channelAmplify_error hr (ht.output hv) X).trans
  exact mul_le_mul_of_nonneg_right (add_le_add (he.approx hm ht hu hv)
    (div_le_div_of_nonneg_right (he.defect_bound hm hu hv) (by norm_num))) hX


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
