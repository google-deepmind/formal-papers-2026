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

public import Papers.quantum_learning_and_measurement.EchoChannelSuccess

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The complementary branch and the operator defect

A single complementary factor D suffices for all alternatives. Its
amplitude vanishes on the encoded nominal query. The norm estimate
therefore follows from the displacement of the powered gate alone.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {k a h : Type} [Fintype k] [DecidableEq k] [Fintype a] [DecidableEq a]
  [Fintype h]

omit [Fintype a] in
lemma channel_defect_gram {C : Matrix h k ℂ} {D : Mat k} {A : Matrix k a ℂ}
    (hd : Cᴴ * C + Dᴴ * D = 1) (ha : Aᴴ * A = 1) :
    1 - (C * A)ᴴ * (C * A) = (D * A)ᴴ * (D * A) := by
  have h : (C * A)ᴴ * (C * A) + (D * A)ᴴ * (D * A) = 1 := by
    rw [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc (Aᴴ * Dᴴ),
      ← Matrix.add_mul, Matrix.mul_assoc Aᴴ Cᴴ, Matrix.mul_assoc Aᴴ Dᴴ, ← Matrix.mul_add, hd,
      Matrix.mul_one, ha]
  rw [← h, add_sub_cancel_left]

variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
  {K : Matrix h (Slots m n × a) ℂ} {U V : Mat n}
  {L : Matrix (n × n × a) a ℂ} {C : Matrix h (n × n × a) ℂ}
  {D : Mat (n × n × a)}

theorem ChannelEcho.completion (he : ChannelEcho K U L C) :
    ∃ D : Mat (n × n × a), Cᴴ * C + Dᴴ * D = 1 := by
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he.defect.nonneg
  rw [star_eq_conjTranspose] at hd
  exact ⟨D,by rw [← hd, add_sub_cancel]⟩

theorem ChannelEcho.complement_zero (he : ChannelEcho K U L C)
    (hd : Cᴴ * C + Dᴴ * D = 1) (hu : Uᴴ * U = 1) :
    D * channelProbe L U = 0 := by
  have hz := channel_defect_gram hd (he.probe_isometry hu)
  rw [he.nominal, he.output U hu, sub_self] at hz
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hz.symm

theorem ChannelEcho.complement_bound (he : ChannelEcho K U L C)
    (hd : Cᴴ * C + Dᴴ * D = 1) (hm : 0 < m) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖D * channelProbe L (pureGate m U V)‖ ≤ (m : ℝ) * ‖V - U‖ := by
  have hp : (1 - Dᴴ * D).PosSemidef := by
    rw [← hd, add_sub_cancel_right]
    exact posSemidef_conjTranspose_mul_self _
  have hb := (channel_transfer_norm he.encoder (echo_contract hp) _).trans
    (echo_power_distance hm hu hv)
  rw [channelProbe_sub, Matrix.mul_sub, he.complement_zero hd hu, sub_zero] at hb
  exact hb

theorem ChannelEcho.defect_bound (he : ChannelEcho K U L C)
    (hm : 0 < m) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖1 - (channelSuccess m L C U V)ᴴ * channelSuccess m L C U V‖ ≤
      ((m : ℝ) * ‖V - U‖) ^ 2 := by
  obtain ⟨D,hd⟩ := he.completion
  rw [channelSuccess, channel_defect_gram hd (he.probe_isometry (pureGate_unitary hu hv)),
    Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (he.complement_bound hd hm hu hv) _

theorem channel_two_errors (hm : 0 < m) (ht : ChannelTest K) (hu : Uᴴ * U = 1) :
    ∃ (L : Matrix (n × n × a) a ℂ) (C : Matrix h (n × n × a) ℂ),
      ChannelEcho K U L C ∧ ∀ V : Mat n, Vᴴ * V = 1 →
        ‖channelSuccess m L C U V - channelOutput K V‖ ≤
          (m : ℝ) * ((m : ℝ) - 1) * ‖V - U‖ ^ 2 ∧
        ‖1 - (channelSuccess m L C U V)ᴴ * channelSuccess m L C U V‖ ≤
          ((m : ℝ) * ‖V - U‖) ^ 2 := by
  obtain ⟨L,C,he⟩ := channel_echo_exists hm ht hu
  exact ⟨L,C,he,fun _ hv => ⟨he.approx hm ht hu hv,he.defect_bound hm hu hv⟩⟩


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
