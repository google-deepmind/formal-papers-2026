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

public import Papers.quantum_learning_and_measurement.EchoCore
public import Papers.quantum_learning_and_measurement.EchoPower
public import Papers.quantum_learning_and_measurement.EchoCompletion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The missing norm of the successful branch

The complementary amplitude of a contraction vanishes on any input
whose norm is preserved. Thus the failure probability is bounded by
the squared distance from the nominal input.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n h : Type} [Fintype n] [DecidableEq n] [Fintype h] {m : ℕ}
  {K : Matrix h (Slots m n) ℂ} {U V B : Mat n} {C : Matrix h (n × n) ℂ}

theorem echo_probe_norm (hb : ‖pureVec B‖ = 1) (X : Mat n) :
    ‖pureKet B X‖ ≤ ‖X‖ := by
  obtain ⟨Y,hy⟩ := complement_factor X
  have ht : (B * Bᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← pureVec_inner, inner_self_eq_norm_sq_to_K, hb,
      RCLike.ofReal_one, one_pow]
  have he : ‖pureKet B X‖ ^ 2 + ‖pureKet B Y‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← map_add,
      pureKet_inner, pureKet_inner, ← Matrix.trace_add, Matrix.mul_assoc,
      Matrix.mul_assoc (B * Bᴴ) Yᴴ, ← Matrix.mul_add, hy, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, ht, Complex.real_smul, mul_one, RCLike.re_to_complex, Complex.ofReal_re]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq he)

theorem Echo.insert_op (he : Echo K U B C) (X : Mat n) :
    ‖echoInsert K U X‖ ≤ ‖X‖ := by
  rw [← he.identity]
  exact (he.contract _).trans (echo_probe_norm he.unit X)

omit [Fintype h] in
lemma echo_act_sub {k : Type} [Fintype k] (R : Matrix h k ℂ) (x y : Ket k) :
    act R (x - y) = act R x - act R y := by
  change WithLp.toLp 2 (R *ᵥ (x.ofLp - y.ofLp)) = _
  rw [Matrix.mulVec_sub, WithLp.toLp_sub]
  rfl

omit [DecidableEq n] in
lemma echo_probe_sub (B X Y : Mat n) :
    pureKet B (X - Y) = pureKet B X - pureKet B Y := by
  rw [pureKet, Matrix.sub_mul]
  rfl

theorem Echo.defect_distance (he : Echo K U B C) (hu : Uᴴ * U = 1)
    (W : Mat n) (hw : Wᴴ * W = 1) :
    1 - ‖act C (pureKet B W)‖ ^ 2 ≤ ‖W - U‖ ^ 2 := by
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he.defect.nonneg
  rw [star_eq_conjTranspose] at hd
  have hcd : Cᴴ * C + Dᴴ * D = 1 := by rw [← hd, add_sub_cancel]
  have hh : (1 - Dᴴ * D).PosSemidef := by
    rw [← hcd, add_sub_cancel_right]
    exact posSemidef_conjTranspose_mul_self _
  have hzero : act D (pureKet B U) = 0 := by
    have h := echo_energy hcd (pureKet B U)
    rw [he.nominal, he.output U hu, he.probe_unit hu, one_pow] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (add_left_cancel (h.trans (add_zero _).symm)))
  have h := echo_energy hcd (pureKet B W)
  rw [he.probe_unit hw, one_pow] at h
  have ht := (echo_contract hh _).trans (echo_probe_norm he.unit (W - U))
  rw [echo_probe_sub, echo_act_sub, hzero, sub_zero] at ht
  rw [← h, add_sub_cancel_left]
  exact pow_le_pow_left₀ (norm_nonneg _) ht _

theorem Echo.failure (he : Echo K U B C) (hm : 0 < m) (hu : Uᴴ * U = 1)
    (hv : Vᴴ * V = 1) :
    1 - ‖act C (pureKet B (pureGate m U V))‖ ^ 2 ≤
      (m : ℝ) ^ 2 * ‖V - U‖ ^ 2 := by
  rw [← mul_pow]
  exact (he.defect_distance hu _ (pureGate_unitary hu hv)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (echo_power_distance hm hu hv) _)


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
