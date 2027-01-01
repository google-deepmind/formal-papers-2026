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

public import Papers.quantum_learning_and_measurement.ResetBridgeStateTester

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The single-copy strategy distance for states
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
namespace State
open QuantumLearning.Block.Lower


theorem flat_compression (hj : J.IsHermitian) :
    compressedNorm J (flat n) = (Fintype.card n : ℝ)⁻¹ * traceNorm J := by
  let s := Real.sqrt (Fintype.card n : ℝ)⁻¹
  let L := s • (1 : Mat n)
  have he : s*s = (Fintype.card n : ℝ)⁻¹ := by
    unfold s
    rw [← sq,Real.sq_sqrt (by positivity)]
  have hl : Lᴴ * L = flat n := by
    unfold L flat
    rw [conjTranspose_smul,star_trivial,conjTranspose_one,Matrix.smul_mul,
      Matrix.one_mul,smul_smul,he,← Complex.ofReal_natCast,← Complex.ofReal_inv,
      Complex.coe_smul]
  rw [← hl,← output_invariant L hj]
  unfold L
  rw [conjTranspose_smul,star_trivial,conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,he,
    traceNorm_smul _ (by positivity)]

theorem support_eq (hj : J.IsHermitian) :
    support (space n) J = (Fintype.card n : ℝ)⁻¹ * traceNorm J := by
  obtain ⟨T,ht,he⟩ := (tester_maximum (proper n) hj).1
  rw [← he,tester_eq.mp ht,flat_compression hj]

theorem distance (hx : X.PosSemidef) (ht : X.trace = 1)
    (hy : Y.PosSemidef) (hs : Y.trace = 1) :
    tAll (space n) 1 (process X) (process Y) = traceNorm (Y-X)/2 := by
  have hp := process_valid hx ht
  have hq := process_valid hy hs
  rw [(single_identity (proper n) hp hq).1,support_eq (hq.1.isHermitian.sub hp.1.isHermitian),
    process,process,← smul_sub,← Complex.ofReal_natCast,Complex.coe_smul,
    traceNorm_smul _ (by positivity),inv_mul_cancel_left₀ (by positivity)]

end State
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
