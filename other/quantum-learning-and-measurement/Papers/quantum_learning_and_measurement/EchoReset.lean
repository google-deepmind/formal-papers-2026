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

public import Papers.quantum_learning_and_measurement.EchoFidelity
public import Papers.quantum_learning_and_measurement.EchoProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The normalized output of the nominal reset channel
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open QuantumLearning.CombFactor
open scoped InnerProductSpace

variable {h : Type} [Fintype h] {T S A : Ket h}

/-- `outerKet` is given by `vecMulVec T.ofLp (star T.ofLp)`. -/
def outerKet (T : Ket h) : Mat h := vecMulVec T.ofLp (star T.ofLp)

/-- `resetState` is given by `outerKet S + (1 - ‖S‖^2) • outerKet A`. -/
def resetState (S A : Ket h) : Mat h :=
  outerKet S + (1 - ‖S‖^2) • outerKet A

omit [Fintype h] in
theorem outer_positive (T : Ket h) : (outerKet T).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem outer_normal (T : Ket h) : (outerKet T).trace = (↑(‖T‖^2) : ℂ) := by
  rw [outerKet,trace_vecMulVec]
  have he := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) T
  rw [EuclideanSpace.inner_eq_star_dotProduct,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at he
  exact he

theorem outer_pair (T S : Ket h) : rp (outerKet T) (outerKet S) = ‖⟪T,S⟫_ℂ‖^2 := by
  rw [rp,outerKet,outerKet,vecMulVec_mul_vecMulVec,trace_vecMulVec,
      dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm (star T.ofLp),
    ← EuclideanSpace.inner_eq_star_dotProduct,← EuclideanSpace.inner_eq_star_dotProduct,
    ← inner_conj_symm T S,Complex.sq_norm]
  simp only [Complex.mul_re,Complex.normSq_apply,Complex.conj_re,Complex.conj_im]
  ring

theorem reset_positive (hs : ‖S‖ ≤ 1) (A : Ket h) : (resetState S A).PosSemidef :=
  (outer_positive S).add ((outer_positive A).smul (by nlinarith [norm_nonneg S] : 0 ≤ 1-‖S‖^2))

theorem reset_normal (S : Ket h) (ha : ‖A‖ = 1) : (resetState S A).trace = 1 := by
  rw [resetState,Matrix.trace_add,Matrix.trace_smul,outer_normal,outer_normal,ha,
    Complex.real_smul]
  push_cast
  ring

theorem reset_pair (T S A : Ket h) : rp (outerKet T) (resetState S A) = resetFidelity T S A := by
  rw [resetState,rp_add,rp_smul,outer_pair,outer_pair,resetFidelity]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
