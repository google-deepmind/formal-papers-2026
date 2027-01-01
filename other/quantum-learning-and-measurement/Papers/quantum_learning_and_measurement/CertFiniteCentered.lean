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

public import Papers.quantum_learning_and_measurement.CertFiniteQubit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact qubit radius at the normalized trace
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

theorem trace_center (hd : Fintype.card D = 2) (ha : Aᴴ * A = 1) :
    ((center A)ᴴ * center A).trace = (2:ℂ) * (1 - ↑(‖A.trace/2‖ ^ 2)) := by
  simp only [center,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
    ha,trace_sub,trace_smul,trace_conjTranspose,trace_one,hd,smul_eq_mul]
  rw [Complex.ofReal_pow,← Complex.conj_mul']
  simp only [Complex.star_def,map_div₀,map_ofNat,Nat.cast_ofNat]
  ring

theorem twice (hd : Fintype.card D = 2) (ha : Aᴴ * A = 1) :
    (center A)ᴴ * center A + (center A)ᴴ * center A =
      (2:ℂ) • ((1-((‖A.trace/2‖ ^ 2 : ℝ) : ℂ)) • (1:Mat D)) := by
  have h := anticommutator hd (center_zero hd A)
  rw [← center_normal ha,trace_center hd ha,mul_smul] at h
  exact h

theorem center_radius (hd : Fintype.card D = 2) (ha : Aᴴ * A = 1) :
    ‖center A‖ ^ 2 = 1 - ‖A.trace/2‖^2 := by
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have h0 := (posSemidef_conjTranspose_mul_self (center A)).trace_nonneg
  rw [trace_center hd ha] at h0
  have hi := (Complex.nonneg_iff.mp h0).1
  rw [two_mul,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re] at hi
  have hh := twice hd ha
  rw [← two_smul ℂ] at hh
  have he := smul_right_injective (Mat D) (show (2:ℂ) ≠ 0 by norm_num) hh
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,he,norm_smul,norm_one,
    mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith only [hi])]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
