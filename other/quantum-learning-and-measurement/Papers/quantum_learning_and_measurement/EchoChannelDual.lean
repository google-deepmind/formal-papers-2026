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

public import Papers.quantum_learning_and_measurement.EchoChannelKraus
public import Papers.quantum_learning_and_measurement.BlockTraceTests

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The dual of a finite Kraus map

Stacking the Kraus matrices factors the adjoint as a compression of
an identity extension. This gives the trace norm bound on arbitrary
matrix inputs. Positivity or self-adjointness of the input is unnecessary.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

open QuantumLearning.Block.Lower (pair trace_dual trace_dual_bound traceNorm_nonneg)

variable {a h ι : Type} [Fintype a] [DecidableEq a] [Fintype h] [DecidableEq h]

/-- Abbreviation for `QuantumLearning.Block.Lower.traceNorm X`. -/
abbrev channelTraceNorm (X : Mat a) : ℝ := QuantumLearning.Block.Lower.traceNorm X

lemma channel_pair_estimate (M X : Mat a) : pair M X ≤ ‖M‖ * channelTraceNorm X := by
  by_cases hz : M = 0
  · simp [hz, pair]
  have hn : 0 < ‖M‖ := norm_pos_iff.mpr hz
  have h : ‖‖M‖⁻¹ • M‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hh := trace_dual_bound X h
  rw [pair, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at hh
  exact (inv_mul_le_iff₀ hn).mp hh

omit [DecidableEq a] [DecidableEq h] in
lemma channel_pair_push (M : Mat h) (X : Mat a) (A : Matrix h a ℂ) :
    pair M (A * X * Aᴴ) = pair (Aᴴ * M * A) X := by
  rw [pair, pair, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

lemma channel_compression (A : Matrix h a ℂ) {M : Mat h} (hm : ‖M‖ ≤ 1) :
    ‖Aᴴ * M * A‖ ≤ ‖Aᴴ * A‖ := by
  have hp := (Matrix.l2_opNorm_mul Aᴴ M).trans
    (mul_le_of_le_one_right (norm_nonneg _) hm)
  rw [Matrix.l2_opNorm_conjTranspose A] at hp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

variable [Fintype ι]

/-- `channelStack` is given by `Matrix.of fun x j => R x.2 x.1 j`. -/
def channelStack (R : ι → Matrix h a ℂ) : Matrix (h × ι) a ℂ :=
  Matrix.of fun x j => R x.2 x.1 j

omit [DecidableEq h] [DecidableEq a] [Fintype a] in
lemma channelStack_gram (R : ι → Matrix h a ℂ) :
    (channelStack R)ᴴ * channelStack R = ∑ i, (R i)ᴴ * R i := by
  ext i j
  simp only [channelStack, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type_right]

omit [DecidableEq h] [DecidableEq a] [Fintype a] in
lemma channelStack_compress [DecidableEq ι] (R : ι → Matrix h a ℂ) (M : Mat h) :
    (channelStack R)ᴴ * channelTail (r := ι) M * channelStack R = ∑ i, (R i)ᴴ * M * R i := by
  ext i j
  simp [channelStack, channelTail, Matrix.mul_apply, Matrix.sum_apply, Matrix.one_apply,
    Fintype.sum_prod_type_right, Finset.sum_ite_irrel]

omit [DecidableEq a] [DecidableEq h] in
lemma channel_pair_map (R : ι → Matrix h a ℂ) (M : Mat h) (X : Mat a) :
    pair M (channelMap R X) = pair (∑ i, (R i)ᴴ * M * R i) X := by
  have he : pair M (channelMap R X) = ∑ i, pair M (R i * X * (R i)ᴴ) := by
    simp only [channelMap, pair, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [he]
  simp_rw [channel_pair_push]
  simp only [pair, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem channelMap_traceNorm (R : ι → Matrix h a ℂ) (X : Mat a) :
    channelTraceNorm (channelMap R X) ≤
      ‖∑ i, (R i)ᴴ * R i‖ * channelTraceNorm X := by
  classical
  obtain ⟨M,hm,he⟩ := trace_dual (channelMap R X)
  have hc := channel_compression (channelStack R) ((channelTail_norm ι M).trans hm)
  rw [channelStack_compress, channelStack_gram] at hc
  unfold channelTraceNorm
  rw [← he, channel_pair_map]
  exact (channel_pair_estimate _ _).trans (mul_le_mul_of_nonneg_right hc (traceNorm_nonneg _))

theorem channelMap_contract {R : ι → Matrix h a ℂ}
    (hr : ∑ i, (R i)ᴴ * R i = 1) (X : Mat a) :
    channelTraceNorm (channelMap R X) ≤ channelTraceNorm X := by
  have h := channelMap_traceNorm R X
  rw [hr] at h
  exact h.trans (mul_le_of_le_one_left (traceNorm_nonneg _) (echo_op_unitary (by simp)))


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
