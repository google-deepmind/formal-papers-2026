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

public import Papers.quantum_learning_and_measurement.EchoChannelOp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quadratic error for the success operator

Specializing to each unit vector gives the product estimate with an
input-independent first-order operator. The power chord has that same
linear term after applying the fixed encoder and decoder.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n a h : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype h] {m : ℕ} {K : Matrix h (Slots m n × a) ℂ} {U V : Mat n}
  {L : Matrix (n × (n × a)) a ℂ} {C : Matrix h (n × (n × a)) ℂ}

theorem channelProbe_norm {L : Matrix (n × n × a) a ℂ} (hl : Lᴴ * L = 1) (X : Mat n) :
    ‖channelProbe L X‖ ≤ ‖X‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (channel_iso_norm hl)).trans
    (channelTail_norm (n × a) X)

theorem channel_transfer_norm {L : Matrix (n × n × a) a ℂ} (hl : Lᴴ * L = 1)
    {C : Matrix h (n × n × a) ℂ} (hc : ∀ x, ‖act C x‖ ≤ ‖x‖) (X : Mat n) :
    ‖C * channelProbe L X‖ ≤ ‖X‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (channel_norm_le hc)).trans
    (channelProbe_norm hl X)

lemma channelProbe_sub (L : Matrix (n × n × a) a ℂ) (X Y : Mat n) :
    channelProbe L (X - Y) = channelProbe L X - channelProbe L Y := by
  unfold channelProbe
  rw [← Matrix.sub_mul]
  exact congrArg (· * L) (channelTail_sub X Y)

lemma channelProbe_nsmul (L : Matrix (n × n × a) a ℂ) (k : ℕ) (X : Mat n) :
    channelProbe L (k • X) = k • channelProbe L X := by
  rw [channelProbe, Matrix.smul_kronecker, Matrix.smul_mul]
  rfl

theorem ChannelTest.chord (ht : ChannelTest K) (hm : 0 < m) (hu : Uᴴ * U = 1)
    (hv : Vᴴ * V = 1) :
    ‖channelOutput K V - channelOutput K U -
      m • (channelMean K U * channelEmbed (V - U))‖ ≤
        (m : ℝ) * ((m : ℝ) - 1) / 2 * ‖V - U‖ ^ 2 := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  apply channel_norm_of_unit
  · have : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr hm'
    positivity
  intro x hx
  rw [channel_act_sub, channel_act_sub, channelOutput_act, channelOutput_act,
    channel_act_nsmul, channelMean_act]
  exact echo_state_chord hm (ht x hx) hu hv

/-- `channelSuccess` is given by `C * channelProbe L (pureGate m U V)`. -/
def channelSuccess (m : ℕ) (L : Matrix (n × n × a) a ℂ) (C : Matrix h (n × n × a) ℂ)
    (U V : Mat n) : Matrix h a ℂ := C * channelProbe L (pureGate m U V)

theorem ChannelEcho.approx (he : ChannelEcho K U L C) (hm : 0 < m)
    (ht : ChannelTest K) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖channelSuccess m L C U V - channelOutput K V‖ ≤
      (m : ℝ) * ((m : ℝ) - 1) * ‖V - U‖ ^ 2 := by
  have hs := (channel_transfer_norm he.encoder he.contract _).trans (echo_power_chord hm hu hv)
  rw [channelProbe_sub, channelProbe_sub, channelProbe_nsmul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.mul_smul, he.nominal, he.identity (V - U)] at hs
  have h := (norm_sub_le _ _).trans (add_le_add hs (ht.chord hm hu hv))
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h
  exact h.trans_eq (by ring)


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
