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

public import Papers.quantum_learning_and_measurement.StopBridgeOrdered

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
open Phase.MemorySchedule

variable {A B : Matrix b a ℂ} {j : ℕ}

omit [DecidableEq a] [DecidableEq b] in
theorem vanish (hr : B.rank ≤ j) (i : Fin (Fintype.card a))
    (hi : i ∈ Phase.MemorySchedule.slice (Fintype.card a) j) :
    ordered B (frame (ordered B) i) = 0 := by
  have hh := spectrum_supported (ordered B) ((ordered_rank B).trans_le hr)
  have hz := hh i (Finset.mem_filter.mp hi).2
  rw [← frame_value,sq_eq_zero_iff,norm_eq_zero] at hz
  exact hz

omit [DecidableEq a] [DecidableEq b] in
/-- Squared Frobenius error of any rank-bounded matrix approximation. -/
theorem best_rank (A : Matrix b a ℂ) (c : ℂ) (hr : B.rank ≤ j) :
    ‖c‖ ^ 2 * residual A j ≤ (hs (B - c • A) (B - c • A)).re := by
  let F := frame (ordered B)
  refine (mul_le_mul_of_nonneg_left (frame_tail (ordered A) F j) (sq_nonneg ‖c‖)).trans ?_
  rw [Finset.mul_sum,← ordered_total _ F]
  refine le_trans (b:=∑ i ∈ Phase.MemorySchedule.slice (Fintype.card a) j,
    ‖ordered (B-c • A) (F i)‖^2) ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  have he : ordered B (F i) = 0 := vanish hr i hi
  rw [ordered_linear,LinearMap.sub_apply,LinearMap.smul_apply,he,zero_sub,norm_neg,
    norm_smul,mul_pow]

omit [DecidableEq a] in
theorem star_diagonal (x : EuclideanSpace ℂ a) :
    (star x.ofLp ⬝ᵥ x.ofLp).re = ‖x‖^2 := by
  rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
    ← RCLike.re_to_complex,inner_self_eq_norm_sq]

omit [DecidableEq b] in
theorem norm_lower (hA : (Aᴴ * A - (1 / 2 : ℂ) • (1 : Mat a)).PosSemidef)
    (x : EuclideanSpace ℂ a) :
    (1/2 : ℝ) * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
  have h := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x.ofLp)).1
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec,dotProduct_smul,
    smul_eq_mul,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    Complex.sub_re,Complex.re_ofReal_mul,star_diagonal,sub_nonneg] at h
  rw [← star_diagonal,Matrix.toEuclideanLin,Matrix.toLpLin_apply]
  exact h

omit [DecidableEq b] in
theorem ordered_lower (hA : (Aᴴ * A - (1 / 2 : ℂ) • (1 : Mat a)).PosSemidef)
    (x : Space (Fintype.card a)) :
    (1/2 : ℝ) * ‖x‖ ^ 2 ≤ ‖ordered A x‖ ^ 2 := by
  let e := (Fintype.equivFin a).symm
  apply norm_lower (A:=A.submatrix (Equiv.refl b) e)
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have h := hA.submatrix e
  simpa only [Matrix.submatrix_sub,Matrix.submatrix_smul,Pi.sub_apply,Pi.smul_apply,
    Matrix.submatrix_one_equiv] using h

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
