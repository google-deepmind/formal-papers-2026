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

public import Papers.quantum_learning_and_measurement.WordSpectralOneInput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Any pure input produces a convex combination in the relative eigenbasis
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory Real
variable {d n : Type} [Fintype n] [Fintype d]
  {Q T U V : Mat n} {p : d → ℝ} {x : d → n}


/-- `weigh` is given by `∑ j, ‖M i j‖^2`. -/
def weigh (M : Matrix n d ℂ) (i : n) := ∑ j, ‖M i j‖^2

omit [Fintype n] in
lemma weigh_pos (M : Matrix n d ℂ) (i : n) : 0 ≤ weigh M i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype n] in
lemma trace_weight (M : Matrix n d ℂ) (i : n) :
    (M*Mᴴ) i i = (weigh M i : ℂ) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj',
    weigh,Complex.ofReal_sum,Complex.ofReal_pow]

variable [DecidableEq n] (P : Pair U V) (B : Matrix n d ℂ)

theorem weights_sum (h : ‖pureVec B‖ = 1) :
    ∑ i, weigh (P.basisᴴ * B) i = 1 := by
  have hk : ((P.basisᴴ * B) * (P.basisᴴ * B)ᴴ).trace = 1 := by
    rw [trace_mul_comm,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc P.basis,mul_eq_one_comm.mp P.unit,
      Matrix.one_mul,trace_mul_comm,input_trace B h]
  simp only [trace,diag_apply,trace_weight,← Complex.ofReal_sum,Complex.ofReal_eq_one] at hk
  exact hk

theorem coordinate_inner :
    ⟪pureKet B U,pureKet B (P.turn • V)⟫_ℂ =
       ∑ j, weigh (P.basisᴴ * B) j • P.e j := by
  have ht : Uᴴ * (P.turn • V) = P.basis * diagonal P.e * P.basisᴴ := by
    rw [← P.diag,Matrix.mul_assoc P.basis,Matrix.mul_assoc _ P.basis P.basisᴴ,
      mul_eq_one_comm.mp P.unit,Matrix.mul_one,← Matrix.mul_assoc,
      mul_eq_one_comm.mp P.unit,Matrix.one_mul]
  rw [pureKet_inner,Matrix.mul_assoc,ht,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,show P.basisᴴ * (B * Bᴴ) * P.basis = (P.basisᴴ * B) *
        (P.basisᴴ * B)ᴴ by
      rw [conjTranspose_mul,conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]]
  simp only [trace,diag_apply,Matrix.mul_diagonal,Complex.real_smul,trace_weight]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
