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

public import Papers.quantum_learning_and_measurement.CertFiniteAllInputs

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalized trace subtraction and the exact Bell rejection for arbitrary noise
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

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

/-- `meanTrace` is given by `A.trace / (Fintype.card D : ℂ)`. -/
def meanTrace (A : Mat D) := A.trace / (Fintype.card D : ℂ)
/-- `accepts` is given by `rp (bell 1) (echoAmplified C (bell 1))`. -/
def accepts (C : Mat (D × D)) := rp (bell 1) (echoAmplified C (bell 1))

theorem bell_all (K : κ → Mat D) :
    accepts (∑ j,choiOp (K j)) = ∑ j, ‖meanTrace (K j)‖^2 := by
  rw [accepts,receive_bell,Finset.smul_sum,rp_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (bell 1 * bell (K i)).trace.re = _
  rw [bell_overlap,Complex.ofReal_re,transition,conjTranspose_one,Matrix.one_mul,meanTrace]

theorem bell_target [Nonempty D] :
    accepts (choiOp (1:Mat D)) = 1 := by
  rw [accepts,ideal_apply,rp,bell_idem (ideal_unitary D),bell_trace (ideal_unitary D),
    Complex.one_re]

theorem loss_single [Nonempty D] (A : Mat D) :
    ((A-meanTrace A • 1)ᴴ*(A-meanTrace A • 1)).trace.re =
        (Aᴴ*A).trace.re - Fintype.card D * ‖meanTrace A‖^2 := by
  have h : A.trace = Fintype.card D * meanTrace A := by
    rw [meanTrace,mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  have he : ((A-meanTrace A • 1)ᴴ*(A-meanTrace A • 1)).trace =
      (Aᴴ*A).trace - ↑(Fintype.card D) * (‖meanTrace A‖^2 : ℝ) := by
    simp only [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
      trace_sub,trace_smul,trace_conjTranspose,trace_one,smul_eq_mul]
    rw [h,Complex.ofReal_pow,← Complex.conj_mul']
    simp only [Complex.star_def,map_mul,map_natCast]
    ring
  rw [he,Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
