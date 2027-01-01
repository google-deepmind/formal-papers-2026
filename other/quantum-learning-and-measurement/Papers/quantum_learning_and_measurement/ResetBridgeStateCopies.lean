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

public import Papers.quantum_learning_and_measurement.ResetBridgeStateTomography

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact discrimination of tensor powers of states
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]


omit [Nonempty n] in
theorem joint_gap {H K : Mat (Fin M → n)} (h : joint V H K)
    (hx : proc V X) (hy : proc V Y) :
    |rp H (copies M Y - copies M X)| + |rp K (copies M Y - copies M X)| =
      2 * advantage H X Y := by
  have hk : rp K (copies M Y) - rp K (copies M X) =
      -(rp H (copies M Y) - rp H (copies M X)) := by
    linarith only [h.rp_sum hx,h.rp_sum hy]
  rw [rp_sub,rp_sub,hk,abs_neg,← two_mul,advantage]

namespace State
open QuantumLearning.Block.Lower

theorem joint_support (M : ℕ) (hx : proc (space n) X) (hy : proc (space n) Y) :
    tAll (space n) M X Y = support (space (Fin M → n)) (copies M Y - copies M X)/2 := by
  have hj := (copies_psd M hy.1).isHermitian.sub (copies_psd M hx.1).isHermitian
  apply le_antisymm
  · obtain ⟨H,K,h,he⟩ := tAll_attained M (proper n) X Y
    obtain ⟨hf,hg,ht⟩ := joint_iff.mp h
    have hk := binary_bound (proper (Fin M → n)) (copies M Y - copies M X) hf hg ht
    rw [joint_gap h hx hy,he] at hk
    linarith only [hk]
  · obtain ⟨H,K,hf,hg,ht,he⟩ := binary_maximum (proper (Fin M → n)) hj
    have h := joint_iff.mpr ⟨hf,hg,ht⟩
    rw [joint_gap h hx hy] at he
    linarith only [he,h.le_tAll (proper n) X Y]

omit [DecidableEq n] [Nonempty n] in
lemma scale_copies (M : ℕ) (X : Mat n) :
    copies M (process X) = process (copies M X) := by
  rw [process,process,← Complex.ofReal_natCast,Complex.coe_smul,
    copies_smul,← Complex.coe_smul]
  simp

theorem many (M : ℕ) (hx : X.PosSemidef) (ht : X.trace = 1)
    (hy : Y.PosSemidef) (hu : Y.trace = 1) :
    tAll (space n) M (process X) (process Y) = traceNorm (copies M Y - copies M X)/2 := by
  have hp := process_valid hx ht
  have hq := process_valid hy hu
  have hj := (copies_psd M hq.1).isHermitian.sub (copies_psd M hp.1).isHermitian
  rw [joint_support M hp hq,support_eq hj,scale_copies,scale_copies,
    process,process,← smul_sub,← Complex.ofReal_natCast,Complex.coe_smul,
    traceNorm_smul _ (by positivity),inv_mul_cancel_left₀ (by positivity)]

end State
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
