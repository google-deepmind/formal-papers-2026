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

public import Papers.quantum_learning_and_measurement.EchoChannelCore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operator estimates with a reference register

The operator norm bound after tensoring by an identity follows by
summing the squared bounds on the coordinate slices of an arbitrary
vector. This applies to entangled inputs without any dimension factor.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {a h r : Type} [Fintype a] [DecidableEq a] [Fintype h]

lemma channel_norm_of_unit {M : Matrix h a ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ x : Ket a, ‖x‖ = 1 → ‖act M x‖ ≤ b) : ‖M‖ ≤ b := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hb hm

lemma channel_norm_le {M : Matrix h a ℂ} (hm : ∀ x, ‖act M x‖ ≤ ‖x‖) : ‖M‖ ≤ 1 :=
  channel_norm_of_unit zero_le_one fun x hx => (hm x).trans_eq hx

lemma channel_iso_norm {M : Matrix h a ℂ} (hm : Mᴴ * M = 1) : ‖M‖ ≤ 1 :=
  channel_norm_le (Isometric.contracts hm)

lemma channel_eval_le (M : Matrix h a ℂ) (x : Ket a) : ‖act M x‖ ≤ ‖M‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec M x.ofLp

omit [DecidableEq a] [Fintype h] in
lemma channel_act_sub (M N : Matrix h a ℂ) (x : Ket a) :
    act (M - N) x = act M x - act N x := by
  rw [act, Matrix.sub_mulVec, WithLp.toLp_sub]
  rfl

omit [DecidableEq a] [Fintype h] in
lemma channel_act_nsmul (M : Matrix h a ℂ) (k : ℕ) (x : Ket a) :
    act (k • M) x = k • act M x := by
  rw [act, Matrix.smul_mulVec, WithLp.toLp_smul]
  rfl

/-- `channelTail` is given by `M ⊗ₖ (1 : Mat r)`. -/
def channelTail [DecidableEq r] (M : Matrix h a ℂ) :=
  M ⊗ₖ (1 : Mat r)

/-- `channelCoord` is given by `WithLp.toLp 2 (fun i => x (i,j))`. -/
def channelCoord (x : Ket (a × r)) (j : r) : Ket a := WithLp.toLp 2 (fun i => x (i,j))

variable [Fintype r] [DecidableEq r]

omit [DecidableEq a] [DecidableEq r] in
lemma channelCoord_energy (x : Ket (a × r)) :
    ‖x‖ ^ 2 = ∑ j, ‖channelCoord x j‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, channelCoord]

omit [DecidableEq a] [Fintype h] in
lemma channelCoord_act (M : Matrix h a ℂ) (x : Ket (a × r)) (j : r) :
    channelCoord (act (channelTail M) x) j = act M (channelCoord x j) := by
  ext i
  simp [channelCoord, channelTail, act, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.one_apply]

theorem channelTail_eval (M : Matrix h a ℂ) (x : Ket (a × r)) :
    ‖act (channelTail M) x‖ ≤ ‖M‖ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [channelCoord_energy, mul_pow, channelCoord_energy x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [channelCoord_act, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (channel_eval_le M _) _

theorem channelTail_norm (r : Type) [Fintype r] [DecidableEq r] (M : Matrix h a ℂ) :
    ‖channelTail (r := r) M‖ ≤ ‖M‖ := by
  apply channel_norm_of_unit (norm_nonneg _)
  intro x hx
  exact (channelTail_eval M x).trans_eq (by rw [hx, mul_one])

omit [Fintype h] [Fintype a] [DecidableEq a] [Fintype r] in
lemma channelTail_sub (M N : Matrix h a ℂ) :
    channelTail (r := r) (M - N) = channelTail M - channelTail N := by
  ext i j
  simp [channelTail, sub_mul]

omit [Fintype h] [DecidableEq a] in
lemma channelTail_mul {b : Type} (M : Matrix h a ℂ) (N : Matrix a b ℂ) :
    channelTail (r := r) (M * N) = channelTail M * channelTail N := by
  rw [channelTail, channelTail, channelTail, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype a] in
lemma channelTail_iso {M : Matrix h a ℂ} (hm : Mᴴ * M = 1) :
    (channelTail (r := r) M)ᴴ * channelTail (r := r) M = 1 := by
  rw [channelTail, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hm, Matrix.one_mul, one_kronecker_one]


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
