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

public import Papers.quantum_learning_and_measurement.CertFiniteResidual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A pure-input rejection bound in terms of Kraus residuals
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

omit [DecidableEq D] in
theorem pure_unit (x : D → ℂ) (ht : (vecMulVec x (star x)).trace = 1) :
    ‖(WithLp.toLp 2 x : Ket D)‖ = 1 := by
  have h := outer_normal (WithLp.toLp 2 x : Ket D)
  rw [outerKet,WithLp.ofLp_toLp,ht] at h
  have he := congrArg Complex.re h
  rw [Complex.one_re,Complex.ofReal_re] at he
  nlinarith only [he,norm_nonneg (WithLp.toLp 2 x : Ket D)]

theorem tail_cut (x : D × D → ℂ) (ht : (vecMulVec x (star x)).trace = 1)
    (A : Mat D) (c : ℂ) :
    rp (1-vecMulVec x (star x)) (channelTarget A (vecMulVec x (star x))) ≤
      ((A-c • 1)ᴴ * (A-c • 1)).trace.re := by
  let u := (WithLp.toLp 2 x : Ket (D × D))
  have he : vecMulVec x (star x) = outerKet u := rfl
  rw [channelTarget,← remove_scalar _ (project_outer x ht) c,← tail_scalar,
    ← channelTail_sub,he]
  refine le_trans (project_at_most (outer_positive u)
    ((outer_positive u).mul_mul_conjTranspose_same _)) ?_
  change (channelTarget (A-c • 1) (outerKet u)).trace.re ≤ _
  rw [channelTarget_pure,outer_normal,Complex.ofReal_re]
  have hh := channelTail_eval (A-c • 1) u
  rw [show ‖u‖ = 1 from pure_unit x ht, mul_one] at hh
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hh 2) (operator_sq_trace _)

omit [DecidableEq D] in
theorem rp_sum_right (M : Mat D) (f : κ → Mat D) :
    rp M (∑ j, f j) = ∑ j, rp M (f j) := by
  simp only [rp,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
